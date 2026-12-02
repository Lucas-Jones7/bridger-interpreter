//! The type checker — YOUR file.  \[student\]  (Milestone M5, growing after)
//!
//! [`check_expr`](Checker::check_expr) is to the typing rules what `eval_expr`
//! is to the evaluation rules: one arm per rule, over the same `Expr`. It is
//! **bidirectional**. With an `expected` type the arm *checks* `e` against it
//! (the mode a lambda needs, where the parameter types come from the expected
//! function type); with `None` it *infers* the type from `e` alone. Either way
//! it returns `e`'s type and records it with [`Checker::record`].
//!
//! Every arm is a milestone-tagged hole. The checker arrives at M5 with the
//! expression language of M1–M4; each later milestone's forms get their typing
//! rules when the milestone lands. To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m5!' src
//! ```
//!
//! Where a rule needs two types to agree, call [`Checker::unify`] rather than
//! comparing with `==`: an unannotated `let`, a lambda parameter, an empty
//! list, or `deref` of a not-yet-known reference gets a
//! [`TyKind::Meta`](crate::ast::TyKind::Meta), and the same `unify` call that
//! compares two known types solves it.
//!
//! A few choices the checker makes cannot be recovered at run time, so it hands
//! them to the evaluator through `Checker::record_conversion`, keyed by an
//! expression's span: the `from` a `?` converts through when the error types
//! differ, and the impl chosen when a method call's receiver leaves it
//! ambiguous (both M8). Record at the same span the evaluator looks up, or the
//! choice is silently lost.

use super::{return_operands, value_spans, Checker, Ctx, TyError, MAX_NESTING};
use crate::ast::{
    Arm, BinOp, Decl, Expr, Generics, Lit, Name, Param, Pattern, QArg, Query, Rel, Rule, Span,
    Stmt, Term as RuleTerm, TraitRef, Ty, TyKind, UnOp,
};
use exhaustive::{Con, Pat, Signature};
use std::collections::HashMap;

impl Checker {
    /// The type of `e` in context `ctx`, checked against `expected` when one
    /// is given. Records the result at `e`'s span.
    pub fn check_expr(
        &mut self,
        e: &Expr,
        ctx: &Ctx,
        expected: Option<&Ty>,
    ) -> Result<Ty, TyError> {
        // `ctx` and `expected` are read by the arms you write; this line only
        // keeps the unused-variable lint quiet until then.
        if self.depth >= MAX_NESTING {
            return Err(TyError::TooDeep {
                limit: MAX_NESTING,
                span: e.span(),
            });
        }
        self.depth += 1;
        let r = self.check_inner(e, ctx, expected);
        self.depth -= 1;
        r
    }

    fn finish(&mut self, ty: Ty, expected: Option<&Ty>, span: Span) -> Result<Ty, TyError> {
        if let Some(want) = expected {
            self.unify(&ty, want, span)?;
        }
        let ty = self.resolve(&ty);
        self.record(span, ty.clone());
        Ok(ty)
    }

    fn instantiate(&mut self, generics: &Generics, params: &[Param], ret: &Ty, span: Span) -> Ty {
        let mut map: HashMap<Name, Ty> = HashMap::new();
        for p in &generics.params {
            let m = self.fresh_meta();
            map.insert(p.name.clone(), m);
        }
        for p in &generics.params {
            if let Some(b) = &p.bound {
                let tr = TraitRef {
                    name: b.name.clone(),
                    args: b.args.iter().map(|a| a.substitute(&map)).collect(),
                    span,
                };
                self.require_trait(tr, map[&p.name].clone(), span);
            }
        }
        let ps = params.iter().map(|p| p.ty.substitute(&map)).collect();
        Ty::func(ps, ret.substitute(&map))
    }

    fn check_inner(&mut self, e: &Expr, ctx: &Ctx, expected: Option<&Ty>) -> Result<Ty, TyError> {
        match e {
            // ---- M5: the checker over M1–M4's expressions ----
            Expr::Lit(lit, span) => {
                let ty = match lit {
                    Lit::Int(_) => Ty::int(),
                    Lit::Bool(_) => Ty::bool(),
                    Lit::Str(_) => Ty::str(),
                    Lit::Unit => Ty::unit(),
                };
                self.finish(ty, expected, *span)
            }
            Expr::Var(x, span) => {
                let ty = if let Some(t) = ctx.lookup(x) {
                    t
                } else if let Some(r) = self.global_type(x) {
                    r?
                } else if let Some(Decl::Fn(g, ps, ret, _)) = self.decl(x).cloned() {
                    self.instantiate(&g, &ps, &ret, *span)
                } else if let Some(Decl::Relation(_)) = self.decl(x) {
                    return Err(TyError::RelationNotAValue {
                        name: x.clone(),
                        span: *span,
                    });
                } else if let Some(t) = self.native_fn_type(x, *span) {
                    t
                } else {
                    return Err(TyError::UnboundVariable {
                        name: x.clone(),
                        span: *span,
                    });
                };
                self.finish(ty, expected, *span)
            }
            Expr::Unary(op, sub, span) => match op {
                UnOp::Neg => {
                    self.check_expr(sub, ctx, Some(&Ty::int()))?;
                    self.finish(Ty::int(), expected, *span)
                }
                UnOp::Not => {
                    self.check_expr(sub, ctx, Some(&Ty::bool()))?;
                    self.finish(Ty::bool(), expected, *span)
                }
                UnOp::Ref => {
                    let want = expected.map(|t| self.resolve(t));
                    let inner = match want.as_ref().map(|t| &t.kind) {
                        Some(TyKind::Ref(t)) => Some((**t).clone()),
                        _ => None,
                    };
                    let t = self.check_expr(sub, ctx, inner.as_ref())?;
                    self.finish(Ty::reference(t), expected, *span)
                }
                UnOp::Deref => {
                    let m = self.fresh_meta();
                    self.check_expr(sub, ctx, Some(&Ty::reference(m.clone())))?;
                    self.finish(m, expected, *span)
                }
            },
            Expr::Binary(op, lhs, rhs, span) => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    self.check_expr(lhs, ctx, Some(&Ty::int()))?;
                    self.check_expr(rhs, ctx, Some(&Ty::int()))?;
                    self.finish(Ty::int(), expected, *span)
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    self.check_expr(lhs, ctx, Some(&Ty::int()))?;
                    self.check_expr(rhs, ctx, Some(&Ty::int()))?;
                    self.finish(Ty::bool(), expected, *span)
                }
                BinOp::And | BinOp::Or => {
                    self.check_expr(lhs, ctx, Some(&Ty::bool()))?;
                    self.check_expr(rhs, ctx, Some(&Ty::bool()))?;
                    self.finish(Ty::bool(), expected, *span)
                }
                BinOp::Eq | BinOp::Ne => {
                    let l = self.check_expr(lhs, ctx, None)?;
                    self.check_expr(rhs, ctx, Some(&l))?;
                    self.require_bound("Eq".to_string(), l, *span);
                    self.finish(Ty::bool(), expected, *span)
                }
                BinOp::Concat => {
                    let l = self.check_expr(lhs, ctx, None)?;
                    let l = self.resolve(&l);
                    let ty = match &l.kind {
                        TyKind::Str => {
                            self.check_expr(rhs, ctx, Some(&Ty::str()))?;
                            l.clone()
                        }
                        TyKind::List(_) => {
                            self.check_expr(rhs, ctx, Some(&l))?;
                            l.clone()
                        }
                        TyKind::Meta(_) => {
                            let m = self.undetermined(lhs.span())?;
                            self.check_expr(rhs, ctx, None)?;
                            m
                        }
                        _ => {
                            self.unify(&l, &Ty::str(), lhs.span())?;
                            Ty::str()
                        }
                    };
                    self.finish(ty, expected, *span)
                }
                BinOp::Cons => {
                    let l = self.check_expr(lhs, ctx, None)?;
                    self.check_expr(rhs, ctx, Some(&Ty::list(l.clone())))?;
                    self.finish(Ty::list(l), expected, *span)
                }
            },
            Expr::Tuple(es, span) => {
                let want = expected.map(|t| self.resolve(t));
                let mut tys = Vec::with_capacity(es.len());
                for (i, x) in es.iter().enumerate() {
                    let exp_i = match want.as_ref().map(|t| &t.kind) {
                        Some(TyKind::Tuple(ts)) if ts.len() == es.len() => Some(ts[i].clone()),
                        _ => None,
                    };
                    tys.push(self.check_expr(x, ctx, exp_i.as_ref())?);
                }
                self.finish(Ty::tuple(tys), expected, *span)
            }
            Expr::List(es, span) => {
                let want = expected.map(|t| self.resolve(t));
                let elem = match want.as_ref().map(|t| &t.kind) {
                    Some(TyKind::List(t)) => (**t).clone(),
                    _ => self.fresh_meta(),
                };
                for x in es {
                    self.check_expr(x, ctx, Some(&elem))?;
                }
                self.finish(Ty::list(elem), expected, *span)
            }
            Expr::Proj(sub, idx, span) => {
                let t = self.check_expr(sub, ctx, None)?;
                let t = self.resolve(&t);
                let ty = match &t.kind {
                    TyKind::Tuple(ts) => match ts.get(*idx as usize) {
                        Some(c) => c.clone(),
                        None => {
                            return Err(TyError::NoSuchComponent {
                                index: *idx,
                                arity: ts.len(),
                                span: *span,
                            })
                        }
                    },
                    TyKind::Meta(_) => self.undetermined(sub.span())?,
                    _ => {
                        return Err(TyError::NotATuple {
                            index: *idx,
                            found: t.clone(),
                            span: *span,
                        })
                    }
                };
                self.finish(ty, expected, *span)
            }
            Expr::Block(stmts, tail, span) => {
                let mut ctx = ctx.clone();
                for s in stmts {
                    let sub = match s {
                        Stmt::Let(name, ann, rhs, let_span) => {
                            let declared = match ann {
                                Some(t) => {
                                    Some(self.annotation(t, &ctx, t.span.unwrap_or(*let_span))?)
                                }
                                None => None,
                            };
                            let t = self.check_expr(rhs, &ctx, declared.as_ref())?;
                            ctx = ctx.extend(name.clone(), declared.unwrap_or(t));
                            rhs.span()
                        }
                        Stmt::Expr(x) => {
                            self.check_expr(x, &ctx, None)?;
                            x.span()
                        }
                    };
                    if self.is_diverging(sub) {
                        self.dead_after(sub, *span);
                    }
                }
                let ty = match tail {
                    Some(t) => {
                        let ty = self.check_expr(t, &ctx, expected)?;
                        if self.is_diverging(t.span()) {
                            self.record_diverging(*span);
                        }
                        ty
                    }
                    None if self.is_diverging(*span) => self.fresh_meta(),
                    None => Ty::unit(),
                };
                self.finish(ty, expected, *span)
            }
            Expr::If(cond, then, els, span) => {
                self.check_expr(cond, ctx, Some(&Ty::bool()))?;
                if self.is_diverging(cond.span()) {
                    self.dead_after(cond.span(), *span);
                }
                match els {
                    Some(els) => {
                        let target = match expected {
                            Some(t) => t.clone(),
                            None => self.check_expr(then, ctx, None)?,
                        };
                        if expected.is_some() {
                            self.check_expr(then, ctx, Some(&target))?;
                        }
                        self.check_expr(els, ctx, Some(&target))?;
                        if self.is_diverging(then.span()) && self.is_diverging(els.span()) {
                            self.record_diverging(*span);
                        }
                        self.finish(target, expected, *span)
                    }
                    None => {
                        let t = self.check_expr(then, ctx, None)?;
                        let t = self.resolve(&t);
                        if !self.is_diverging(then.span()) {
                            match &t.kind {
                                TyKind::Meta(_) => self.unify(&t, &Ty::unit(), then.span())?,
                                TyKind::Unit => {}
                                _ => {
                                    return Err(TyError::IfWithoutElse {
                                        found: t,
                                        span: *span,
                                    })
                                }
                            }
                        }
                        self.finish(Ty::unit(), expected, *span)
                    }
                }
            }
            Expr::While(cond, body, span) => {
                self.check_expr(cond, ctx, Some(&Ty::bool()))?;
                if self.is_diverging(cond.span()) {
                    self.dead_after(cond.span(), *span);
                }
                self.check_expr(body, ctx, Some(&Ty::unit()))?;
                self.finish(Ty::unit(), expected, *span)
            }
            Expr::For(x, iter, body, span) => {
                let m = self.fresh_meta();
                self.check_expr(iter, ctx, Some(&Ty::list(m.clone())))?;
                if self.is_diverging(iter.span()) {
                    self.dead_after(iter.span(), *span);
                }
                let inner = ctx.extend(x.clone(), m);
                self.check_expr(body, &inner, Some(&Ty::unit()))?;
                self.finish(Ty::unit(), expected, *span)
            }
            Expr::Assign(lhs, rhs, span) => {
                let m = self.fresh_meta();
                self.check_expr(lhs, ctx, Some(&Ty::reference(m.clone())))?;
                self.check_expr(rhs, ctx, Some(&m))?;
                self.finish(Ty::unit(), expected, *span)
            }
            Expr::Return(operand, span) => {
                let Some(ret) = ctx.ret() else {
                    return Err(TyError::ReturnOutsideFunction { span: *span });
                };
                self.check_expr(operand, ctx, Some(&ret))?;
                self.record_diverging(*span);
                let m = self.fresh_meta();
                self.finish(m, expected, *span)
            }
            Expr::Lambda(params, body, span) => {
                let want = expected.map(|t| self.resolve(t));
                let (exp_ps, exp_ret) = match want.as_ref().map(|t| &t.kind) {
                    Some(TyKind::Fn(ps, r)) if ps.len() == params.len() => {
                        (Some(ps.clone()), Some((**r).clone()))
                    }
                    _ => (None, None),
                };
                let mut ptys = Vec::with_capacity(params.len());
                for (i, p) in params.iter().enumerate() {
                    let w = exp_ps.as_ref().map(|ps| ps[i].clone());
                    let pty = match (&p.ty, w) {
                        (Some(a), Some(w)) => {
                            let a = self.annotation(a, ctx, p.span)?;
                            self.unify(&a, &w, p.span)?;
                            a
                        }
                        (Some(a), None) => self.annotation(a, ctx, p.span)?,
                        (None, Some(w)) => w,
                        (None, None) => self.fresh_meta(),
                    };
                    ptys.push(pty);
                }
                let ret = match exp_ret {
                    Some(r) => r,
                    None => self.fresh_meta(),
                };
                let mut inner = ctx.enter(Some(ret.clone()), ctx.self_ty());
                for (p, t) in params.iter().zip(&ptys) {
                    inner = inner.extend(p.name.clone(), t.clone());
                }
                let ret_id = match &self.resolve(&ret).kind {
                    TyKind::Meta(id) => Some(*id),
                    _ => None,
                };
                match self.check_expr(body, &inner, Some(&ret)) {
                    Ok(_) => {}
                    Err(TyError::Mismatch {
                        found, span: msp, ..
                    }) if ret_id.is_some_and(|id| self.try_pinned(id)) && {
                        let mut vs = Vec::new();
                        value_spans(body, &mut vs);
                        return_operands(body, &mut vs);
                        vs.contains(&msp)
                    } =>
                    {
                        return Err(TyError::TryInLambda { found, span: msp });
                    }
                    Err(e) => return Err(e),
                }
                self.finish(Ty::func(ptys, ret), expected, *span)
            }
            Expr::Call(f, args, span) => {
                if let Expr::Var(n, _) = &**f {
                    if ctx.lookup(n).is_none() && matches!(self.decl(n), Some(Decl::Relation(_))) {
                        let q = Query {
                            name: n.clone(),
                            args: args.iter().map(|a| QArg::Expr(a.clone())).collect(),
                        };
                        self.check_query(&q, ctx, *span, false)?;
                        return self.finish(Ty::bool(), expected, *span);
                    }
                }
                let (fty, bounds) = self.check_callee(f, ctx)?;
                let name = match &**f {
                    Expr::Var(n, _) => n.clone(),
                    _ => "<expression>".to_string(),
                };
                let (ps, ret): (Vec<Ty>, Ty) = match &fty.kind {
                    TyKind::Fn(ps, r) => {
                        if ps.len() != args.len() {
                            return Err(TyError::ArityMismatch {
                                callee: name,
                                expected: ps.len(),
                                found: args.len(),
                                span: *span,
                            });
                        }
                        for (a, p) in args.iter().zip(ps.iter()) {
                            self.check_expr(a, ctx, Some(p))?;
                        }
                        (ps.to_vec(), (**r).clone())
                    }
                    TyKind::Meta(_) => {
                        let mut tys = Vec::with_capacity(args.len());
                        for a in args {
                            tys.push(self.check_expr(a, ctx, None)?);
                        }
                        let r = self.fresh_meta();
                        self.unify(&fty, &Ty::func(tys.clone(), r.clone()), *span)?;
                        (tys, r)
                    }
                    _ => {
                        return Err(TyError::NotAFunction {
                            found: fty.clone(),
                            span: f.span(),
                        })
                    }
                };
                self.finish_call(bounds, &ps, args, *span);
                self.finish(ret, expected, *span)
            }

            // ---- M6: relations ----
            Expr::Relation(rel, span) => match rel {
                Rel::Add(q) => {
                    self.check_query(q, ctx, *span, true)?;
                    self.finish(Ty::unit(), expected, *span)
                }
                Rel::Clear(name) => {
                    self.relation_columns(name, ctx, *span)?;
                    self.finish(Ty::unit(), expected, *span)
                }
                Rel::Query(q) => {
                    self.check_query(q, ctx, *span, false)?;
                    self.finish(Ty::bool(), expected, *span)
                }
                Rel::Solutions(q) => {
                    let holes = self.check_query(q, ctx, *span, false)?;
                    let elem = match holes.len() {
                        0 => Ty::unit(),
                        1 => holes[0].1.clone(),
                        _ => Ty::tuple(holes.iter().map(|h| h.1.clone()).collect()),
                    };
                    self.finish(Ty::list(elem), expected, *span)
                }
            },
            Expr::ForQuery(q, body, span) => {
                let holes = self.check_query(q, ctx, *span, false)?;
                let mut inner = ctx.clone();
                for (x, t) in holes {
                    inner = inner.extend(x, t);
                }
                self.check_expr(body, &inner, Some(&Ty::unit()))?;
                self.finish(Ty::unit(), expected, *span)
            }

            // ---- M7: algebraic data types ----
            Expr::Ctor(name, args, span) => {
                let Some((tname, g, fields)) = self.ctor_info(name) else {
                    return Err(if self.struct_decl(name).is_some() {
                        TyError::NotAConstructor {
                            name: name.clone(),
                            span: *span,
                        }
                    } else {
                        TyError::UnknownConstructor {
                            name: name.clone(),
                            span: *span,
                        }
                    });
                };
                // the checker reports arity before it checks any argument
                if args.len() != fields.len() {
                    return Err(TyError::ArityMismatch {
                        callee: name.clone(),
                        expected: fields.len(),
                        found: args.len(),
                        span: *span,
                    });
                }
                let (metas, map) = self.fresh_args(&g);
                for tp in &g.params {
                    if let Some(b) = &tp.bound {
                        let tr = TraitRef {
                            name: b.name.clone(),
                            args: b.args.iter().map(|a| a.substitute(&map)).collect(),
                            span: *span,
                        };
                        self.require_trait(tr, map[&tp.name].clone(), *span);
                    }
                }
                let result = Ty::named(tname, metas);
                if let Some(want) = expected {
                    self.unify(&result, want, *span)?; // lets the expected type reach the arguments
                }
                for (a, f) in args.iter().zip(&fields) {
                    self.check_expr(a, ctx, Some(&f.substitute(&map)))?;
                }
                self.finish(result, expected, *span)
            }
            Expr::Match(scrut, arms, span) => {
                let scrut_ty = self.check_expr(scrut, ctx, None)?;
                let target = match expected {
                    Some(t) => t.clone(),
                    None => self.fresh_meta(),
                };
                let mut all_diverge = !arms.is_empty();
                // every arm is typed before exhaustiveness is asked
                for arm in arms {
                    let mut binds: Vec<(Name, Ty, Span)> = Vec::new();
                    self.check_pattern(&arm.pat, &scrut_ty, &mut binds)?;
                    let mut arm_ctx = ctx.clone(); // each arm gets its own copy of the context
                    for (x, t, _) in binds {
                        arm_ctx = arm_ctx.extend(x, t);
                    }
                    if let Some(g) = &arm.guard {
                        self.check_expr(g, &arm_ctx, Some(&Ty::bool()))?;
                    }
                    self.check_expr(&arm.body, &arm_ctx, Some(&target))?;
                    if !self.is_diverging(arm.body.span()) {
                        all_diverge = false;
                    }
                }
                if !self.is_exhaustive(arms, &scrut_ty) {
                    return Err(TyError::NonExhaustiveMatch { span: *span });
                }
                if all_diverge {
                    self.record_diverging(*span);
                }
                self.finish(target, expected, *span)
            }
            Expr::Try(sub, span) => {
                let Some(ret) = ctx.ret() else {
                    return Err(TyError::ReturnOutsideFunction { span: *span });
                };
                let t = self.check_expr(sub, ctx, None)?;
                // `?` on an operand that leaves never applies
                if self.is_diverging(sub.span()) {
                    self.record_diverging(*span);
                    let m = self.fresh_meta();
                    return self.finish(m, expected, *span);
                }
                let t = self.resolve(&t);
                let (carrier, value, err) = match &t.kind {
                    TyKind::Named(n, a) if n == "Option" && a.len() == 1 => {
                        ("Option", a[0].clone(), None)
                    }
                    TyKind::Named(n, a) if n == "Result" && a.len() == 2 => {
                        ("Result", a[0].clone(), Some(a[1].clone()))
                    }
                    TyKind::Meta(_) => {
                        self.undetermined(sub.span())?;
                        return Err(TyError::Ambiguous { span: sub.span() });
                    }
                    _ => {
                        return Err(TyError::TryOnNonCarrier {
                            found: t.clone(),
                            span: *span,
                        })
                    }
                };
                let r = self.resolve(&ret);
                match &r.kind {
                    // a lambda whose result is still unknown: the `?` fixes it to a carrier
                    TyKind::Meta(id) if ctx.in_lambda() => {
                        let id = *id;
                        let u = self.fresh_meta();
                        let want = match &err {
                            Some(e) => Ty::named("Result".to_string(), vec![u, e.clone()]),
                            None => Ty::named("Option".to_string(), vec![u]),
                        };
                        self.unify(&want, &r, *span)?;
                        self.note_try_pinned(id);
                    }
                    TyKind::Named(n, ra) if n == carrier => {
                        if let (Some(e), Some(re)) = (&err, ra.get(1)) {
                            let (e, re) = (self.resolve(e), self.resolve(re));
                            if e != re {
                                let saved = self.metas.clone();
                                if let Err(mismatch) = self.unify(&e, &re, sub.span()) {
                                    self.metas = saved;
                                    // M8: an `impl From<e> for re` converts the error
                                    match self.find_from(&e, &re, *span) {
                                        Some(from) => self.record_conversion(*span, from),
                                        None => return Err(mismatch),
                                    }
                                }
                            }
                        }
                    }
                    _ => {
                        return Err(if ctx.in_lambda() {
                            TyError::TryInLambda {
                                found: r.clone(),
                                span: *span,
                            }
                        } else {
                            TyError::TryInNonCarrierFunction {
                                ret: r.clone(),
                                span: *span,
                            }
                        })
                    }
                }
                self.finish(value, expected, *span)
            }

            // ---- M8: objects ----
            Expr::Struct(name, fields, span) => {
                let Some((g, declared)) = self.struct_decl(name) else {
                    return Err(
                        if self.decl(name).is_some()
                            || matches!(name.as_str(), "Int" | "Bool" | "String")
                        {
                            TyError::NotAStruct {
                                name: name.clone(),
                                span: *span,
                            }
                        } else {
                            TyError::UnknownType {
                                name: name.clone(),
                                span: *span,
                            }
                        },
                    );
                };
                let (ty, map) = self.instantiate_struct(name, &g, expected, *span)?;
                let mut seen: Vec<&Name> = Vec::new();
                for (f, fe) in fields {
                    if seen.contains(&f) {
                        return Err(TyError::DuplicateField {
                            field: f.clone(),
                            span: fe.span(),
                        });
                    }
                    seen.push(f);
                    let Some(fd) = declared.iter().find(|d| d.name == *f) else {
                        return Err(TyError::NoSuchField {
                            field: f.clone(),
                            span: fe.span(),
                        });
                    };
                    self.check_expr(fe, ctx, Some(&fd.ty.substitute(&map)))?;
                }
                for d in &declared {
                    if !fields.iter().any(|(f, _)| *f == d.name) {
                        return Err(TyError::MissingField {
                            field: d.name.clone(),
                            span: *span,
                        });
                    }
                }
                self.finish(ty, expected, *span)
            }
            Expr::Field(sub, f, span) => {
                let t = self.check_expr(sub, ctx, None)?;
                let t = self.resolve(&t);
                let ty = match &t.kind {
                    TyKind::Named(n, args) => match self.struct_decl(n) {
                        Some((g, fields)) => {
                            let Some(fd) = fields.iter().find(|d| d.name == *f) else {
                                return Err(TyError::NoSuchField {
                                    field: f.clone(),
                                    span: *span,
                                });
                            };
                            let map: HashMap<Name, Ty> = g
                                .params
                                .iter()
                                .map(|p| p.name.clone())
                                .zip(args.iter().cloned())
                                .collect();
                            fd.ty.substitute(&map)
                        }
                        None => {
                            return Err(TyError::FieldOfNonStruct {
                                field: f.clone(),
                                found: t.clone(),
                                span: *span,
                            })
                        }
                    },
                    TyKind::Meta(_) => self.undetermined(sub.span())?,
                    _ => {
                        return Err(TyError::FieldOfNonStruct {
                            field: f.clone(),
                            found: t.clone(),
                            span: *span,
                        })
                    }
                };
                self.finish(ty, expected, *span)
            }
            Expr::Method(recv, m, args, span) => {
                // a bare name may stand for a type (`Point.origin()`)
                let bare: Option<&Name> = match &**recv {
                    Expr::Ctor(n, a, _) if a.is_empty() => Some(n),
                    Expr::Var(n, _) if ctx.lookup(n).is_none() => Some(n),
                    _ => None,
                };
                if let Some(n) = bare {
                    if self.is_type_param(&Ty::named(n.clone(), vec![])) {
                        return Err(TyError::TypeParamCall {
                            name: n.clone(),
                            span: *span,
                        });
                    }
                }
                let named = match bare {
                    Some(n) => self.type_receiver(n),
                    None => None,
                };
                let on_type = named.is_some();
                let recv_ty = match named {
                    Some(t) => t,
                    None => {
                        let t = self.check_expr(recv, ctx, None)?;
                        let t = self.resolve(&t);
                        if let TyKind::Meta(_) = t.kind {
                            // only code that never runs gets here without an error
                            self.undetermined(recv.span())?;
                            for a in args {
                                self.check_expr(a, ctx, None)?;
                            }
                            let r = self.fresh_meta();
                            return self.finish(r, expected, *span);
                        }
                        t
                    }
                };
                let Some(found) = self.find_method(&recv_ty, m, args, ctx, *span)? else {
                    // a field called like a method
                    if let (false, TyKind::Named(n, _)) = (on_type, &recv_ty.kind) {
                        if let Some((_, fields)) = self.struct_decl(n) {
                            if fields.iter().any(|d| d.name == *m) {
                                return Err(TyError::FieldNotMethod {
                                    field: m.clone(),
                                    ty: recv_ty.to_string(),
                                    span: *span,
                                });
                            }
                        }
                    }
                    return Err(TyError::NoSuchMethod {
                        method: m.clone(),
                        span: *span,
                    });
                };
                if found.has_self && on_type {
                    return Err(TyError::NoReceiver {
                        method: m.clone(),
                        span: *span,
                    });
                }
                if !found.has_self && !on_type {
                    return Err(TyError::NotAMethod {
                        method: m.clone(),
                        ty: found.ty.clone(),
                        is_param: found.is_param,
                        span: *span,
                    });
                }
                let (ps, ret) = self.method_sig(&found, &recv_ty, m, *span)?;
                if ps.len() != args.len() {
                    return Err(TyError::ArityMismatch {
                        callee: m.clone(),
                        expected: ps.len(),
                        found: args.len(),
                        span: *span,
                    });
                }
                for (a, p) in args.iter().zip(&ps) {
                    self.check_expr(a, ctx, Some(p))?;
                }
                self.finish(ret, expected, *span)
            }
        }
    }

    /// Make `a` and `b` the same type, or fail with a `Mismatch` at `span`.
    /// While every type is known this is a structural comparison; once
    /// inference variables exist it also *solves* them (`Checker::solve`),
    /// with an occurs check so no type contains itself.
    pub fn unify(&mut self, a: &Ty, b: &Ty, span: Span) -> Result<(), TyError> {
        let a = self.resolve(a);
        let b = self.resolve(b);
        match (&a.kind, &b.kind) {
            (TyKind::Meta(x), TyKind::Meta(y)) if x == y => Ok(()),
            (TyKind::Meta(x), _) => self.bind(*x, &b, span),
            (_, TyKind::Meta(y)) => self.bind(*y, &a, span),
            (TyKind::Int, TyKind::Int)
            | (TyKind::Bool, TyKind::Bool)
            | (TyKind::Str, TyKind::Str)
            | (TyKind::Unit, TyKind::Unit) => Ok(()),
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.unify(x, y, span)?;
                }
                Ok(())
            }
            (TyKind::List(x), TyKind::List(y)) | (TyKind::Ref(x), TyKind::Ref(y)) => {
                self.unify(x, y, span)
            }
            (TyKind::Fn(ps, r), TyKind::Fn(qs, s)) if ps.len() == qs.len() => {
                for (x, y) in ps.iter().zip(qs.iter()) {
                    self.unify(x, y, span)?;
                }
                self.unify(r, s, span)
            }
            (TyKind::Named(n, xs), TyKind::Named(m, ys)) if n == m && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.unify(x, y, span)?;
                }
                Ok(())
            }
            _ => Err(TyError::Mismatch {
                expected: b,
                found: a,
                span,
            }),
        }
    }

    fn bind(&mut self, id: u32, ty: &Ty, span: Span) -> Result<(), TyError> {
        if occurs(id, ty) {
            return Err(TyError::InfiniteType { span });
        }
        self.solve(id, ty.clone());
        Ok(())
    }

    fn relation_columns(&self, name: &Name, ctx: &Ctx, span: Span) -> Result<Vec<Ty>, TyError> {
        if ctx.lookup(name).is_some() {
            return Err(TyError::NotARelation {
                name: name.clone(),
                span,
            });
        }
        match self.decl(name) {
            Some(Decl::Relation(tys)) => Ok(tys.clone()),
            Some(_) => Err(TyError::NotARelation {
                name: name.clone(),
                span,
            }),
            None if crate::interp::prelude::native_names().any(|n| n == name) => {
                Err(TyError::NotARelation {
                    name: name.clone(),
                    span,
                })
            }
            None => Err(TyError::UndeclaredRelation {
                name: name.clone(),
                span,
            }),
        }
    }

    fn check_query(
        &mut self,
        q: &Query,
        ctx: &Ctx,
        span: Span,
        add: bool,
    ) -> Result<Vec<(Name, Ty)>, TyError> {
        let cols = self.relation_columns(&q.name, ctx, span)?;
        if q.args.len() != cols.len() {
            return Err(TyError::ArityMismatch {
                callee: q.name.clone(),
                expected: cols.len(),
                found: q.args.len(),
                span,
            });
        }
        if add && q.args.iter().any(|a| matches!(a, QArg::Hole(_))) {
            return Err(TyError::HoleInAdd { span });
        }
        let mut holes: Vec<(Name, Ty)> = Vec::new();
        for (a, col) in q.args.iter().zip(&cols) {
            match a {
                QArg::Expr(e) => {
                    self.check_expr(e, ctx, Some(col))?;
                }
                QArg::Hole(Some(x)) => {
                    match holes.iter().find(|h| &h.0 == x).map(|h| h.1.clone()) {
                        Some(prev) => self.unify(col, &prev, span)?,
                        None => holes.push((x.clone(), col.clone())),
                    }
                }
                QArg::Hole(None) => {}
            }
        }
        Ok(holes)
    }
    /// Type-check one rule (Appendix D, "Relations"): bind each generator's
    /// logic variables at their relation's column types, check the head's
    /// terms against the head relation's columns, and check every filter
    /// against `Bool`. A distinct judgment from `check_expr`, which it calls
    /// for the filters; the driver runs it over each rule once relations
    /// arrive.
    pub fn check_rule(&mut self, rule: &Rule) -> Result<(), TyError> {
        let head = &rule.head;
        let head_cols = match self.decl(&head.name) {
            Some(Decl::Relation(tys)) => tys.clone(),
            _ => {
                return Err(TyError::UndeclaredRelation {
                    name: head.name.clone(),
                    span: head.span,
                })
            }
        };
        let ctx = Ctx::new(None, None); // no `return` target in a rule
        let mut vars: HashMap<Name, Ty> = HashMap::new();
        let mut filters: Vec<&Expr> = Vec::new();

        for conj in &rule.body {
            let gen = match conj {
                Expr::Call(c, args, _) => match &**c {
                    Expr::Var(n, _) => match self.decl(n) {
                        Some(Decl::Relation(tys)) => Some((n.clone(), args, tys.clone())),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            };
            match gen {
                Some((name, args, cols)) => {
                    if args.len() != cols.len() {
                        return Err(TyError::ArityMismatch {
                            callee: name,
                            expected: cols.len(),
                            found: args.len(),
                            span: conj.span(),
                        });
                    }
                    for (a, col) in args.iter().zip(&cols) {
                        match a {
                            Expr::Var(x, sp) => match vars.get(x).cloned() {
                                Some(prev) => self.unify(col, &prev, *sp)?,
                                None => {
                                    vars.insert(x.clone(), col.clone());
                                }
                            },
                            other => {
                                self.check_expr(other, &ctx, Some(col))?;
                            }
                        }
                    }
                }
                None => filters.push(conj),
            }
        }

        if head.terms.len() != head_cols.len() {
            return Err(TyError::ArityMismatch {
                callee: head.name.clone(),
                expected: head_cols.len(),
                found: head.terms.len(),
                span: head.span,
            });
        }
        for (t, col) in head.terms.iter().zip(&head_cols) {
            let ty = match t {
                RuleTerm::Var(x) => match vars.get(x) {
                    Some(t) => t.clone(),
                    None => continue,
                },
                RuleTerm::Lit(Lit::Int(_)) => Ty::int(),
                RuleTerm::Lit(Lit::Bool(_)) => Ty::bool(),
                RuleTerm::Lit(Lit::Str(_)) => Ty::str(),
                RuleTerm::Lit(Lit::Unit) => Ty::unit(),
            };
            self.unify(&ty, col, head.span)?;
        }

        let mut fctx = ctx.clone();
        for (x, t) in &vars {
            fctx = fctx.extend(x.clone(), t.clone());
        }
        for f in filters {
            self.check_expr(f, &fctx, Some(&Ty::bool()))?;
        }
        Ok(())
    }

    /// The type, generics and field types of the constructor `name`.
    fn ctor_info(&self, name: &str) -> Option<(Name, Generics, Vec<Ty>)> {
        for (tname, d) in &self.program().decls {
            if let Decl::Type(g, vs) = d {
                if let Some(v) = vs.iter().find(|v| v.name == name) {
                    return Some((tname.clone(), g.clone(), v.fields.clone()));
                }
            }
        }
        None
    }

    /// One fresh inference variable per type parameter, once per use.
    fn fresh_args(&mut self, g: &Generics) -> (Vec<Ty>, HashMap<Name, Ty>) {
        let mut metas = Vec::new();
        let mut map = HashMap::new();
        for p in &g.params {
            let m = self.fresh_meta();
            map.insert(p.name.clone(), m.clone());
            metas.push(m);
        }
        (metas, map)
    }

    /// Check `p` against `ty`; push each variable it binds. A repeat is
    /// `NonLinearPattern`, and the two sides of `|` must bind alike.
    fn check_pattern(
        &mut self,
        p: &Pattern,
        ty: &Ty,
        binds: &mut Vec<(Name, Ty, Span)>,
    ) -> Result<(), TyError> {
        match p {
            Pattern::Wild(_) => Ok(()),
            Pattern::Var(x, sp) => bind_var(binds, x, ty, *sp),
            Pattern::Lit(l, sp) => {
                let lt = match l {
                    Lit::Int(_) => Ty::int(),
                    Lit::Bool(_) => Ty::bool(),
                    Lit::Str(_) => Ty::str(),
                    Lit::Unit => Ty::unit(),
                };
                // the scrutinee's type is expected; the pattern's is what was found
                self.unify(&lt, ty, *sp)
            }
            Pattern::Ctor(name, ps, sp) => {
                let Some((tname, g, fields)) = self.ctor_info(name) else {
                    return Err(if self.struct_decl(name).is_some() {
                        TyError::NotAConstructor {
                            name: name.clone(),
                            span: *sp,
                        }
                    } else {
                        TyError::UnknownConstructor {
                            name: name.clone(),
                            span: *sp,
                        }
                    });
                };
                if ps.len() != fields.len() {
                    return Err(TyError::ArityMismatch {
                        callee: name.clone(),
                        expected: fields.len(),
                        found: ps.len(),
                        span: *sp,
                    });
                }
                let (metas, map) = self.fresh_args(&g);
                self.unify(&Ty::named(tname, metas), ty, *sp)?;
                for (q, f) in ps.iter().zip(&fields) {
                    self.check_pattern(q, &f.substitute(&map), binds)?;
                }
                Ok(())
            }
            Pattern::Tuple(ps, sp) => {
                let metas: Vec<Ty> = ps.iter().map(|_| self.fresh_meta()).collect();
                self.unify(&Ty::tuple(metas.clone()), ty, *sp)?;
                for (q, m) in ps.iter().zip(&metas) {
                    self.check_pattern(q, m, binds)?;
                }
                Ok(())
            }
            Pattern::List(ps, rest, sp) => {
                let elem = self.fresh_meta();
                self.unify(&Ty::list(elem.clone()), ty, *sp)?;
                for q in ps {
                    self.check_pattern(q, &elem, binds)?;
                }
                if let Some(r) = rest {
                    bind_var(binds, r, &Ty::list(elem), *sp)?;
                }
                Ok(())
            }
            Pattern::Cons(h, t, sp) => {
                let elem = self.fresh_meta();
                self.unify(&Ty::list(elem.clone()), ty, *sp)?;
                self.check_pattern(h, &elem, binds)?;
                self.check_pattern(t, &Ty::list(elem), binds)
            }
            Pattern::Struct(name, fps, sp) => {
                let Some(Decl::Struct(g, fields)) = self.decl(name).cloned() else {
                    return Err(TyError::NotAStruct {
                        name: name.clone(),
                        span: *sp,
                    });
                };
                let (metas, map) = self.fresh_args(&g);
                self.unify(&Ty::named(name.clone(), metas), ty, *sp)?;
                let mut seen: Vec<&Name> = Vec::new();
                for (f, q) in fps {
                    if seen.contains(&f) {
                        return Err(TyError::DuplicateField {
                            field: f.clone(),
                            span: q.span(),
                        });
                    }
                    seen.push(f);
                    // ... the existing NoSuchField lookup and check_pattern call, unchanged
                }
                for (f, q) in fps {
                    let Some(fd) = fields.iter().find(|d| &d.name == f) else {
                        return Err(TyError::NoSuchField {
                            field: f.clone(),
                            span: *sp,
                        });
                    };
                    self.check_pattern(q, &fd.ty.substitute(&map), binds)?;
                }
                Ok(())
            }
            Pattern::Or(a, b, sp) => {
                let (mut lb, mut rb) = (Vec::new(), Vec::new());
                self.check_pattern(a, ty, &mut lb)?;
                self.check_pattern(b, ty, &mut rb)?;
                for (x, t, _) in &lb {
                    match rb.iter().find(|(y, _, _)| y == x) {
                        None => {
                            return Err(TyError::OrPatternBindings {
                                name: x.clone(),
                                span: *sp,
                            })
                        }
                        Some((_, t2, _)) => {
                            if self.unify(t2, t, *sp).is_err() {
                                return Err(TyError::OrPatternBindings {
                                    name: x.clone(),
                                    span: *sp,
                                });
                            }
                        }
                    }
                }
                for (y, _, _) in &rb {
                    if !lb.iter().any(|(x, _, _)| x == y) {
                        return Err(TyError::OrPatternBindings {
                            name: y.clone(),
                            span: *sp,
                        });
                    }
                }
                for (x, t, s) in lb {
                    bind_var(binds, &x, &t, s)?;
                }
                Ok(())
            }
        }
    }

    /// Exhaustiveness (T-Match's last premise): whether the unguarded arms
    /// cover every value of `scrut_ty`. A guarded arm contributes no row,
    /// since its guard may fail. Builds one `Pat` per unguarded arm with
    /// `normalize` and asks `exhaustive::covers`, passing `signature`.
    fn is_exhaustive(&self, arms: &[Arm], scrut_ty: &Ty) -> bool {
        let rows: Vec<Pat> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .map(|a| self.normalize(&a.pat))
            .collect();
        let ty = self.resolve(scrut_ty);
        exhaustive::covers(&rows, &ty, &|t: &Ty| self.signature(t))
    }
    /// A pattern as the usefulness test sees it. A variable is `Pat::Wild`.
    /// A literal is a constructor with no arguments. A tuple pattern is
    /// `Con::Tuple(width)` over its parts. A list is built from `Con::Nil`
    /// and `Con::Cons(head, tail)`: `[p, q]` is `Cons(p, Cons(q, Nil))`, and
    /// `[p, ...rest]` is `Cons(p, Wild)`. A struct pattern is
    /// `Con::Struct(name)` over every declared field in declaration order,
    /// an unmentioned field as `Pat::Wild`.
    fn normalize(&self, p: &Pattern) -> Pat {
        match p {
            Pattern::Wild(_) | Pattern::Var(..) => Pat::Wild,
            Pattern::Lit(l, _) => Pat::Con(
                match l {
                    Lit::Int(i) => Con::Int(*i),
                    Lit::Bool(b) => Con::Bool(*b),
                    Lit::Str(s) => Con::Str(s.clone()),
                    Lit::Unit => Con::Unit,
                },
                vec![],
            ),
            Pattern::Ctor(n, ps, _) => Pat::Con(
                Con::Ctor(n.clone()),
                ps.iter().map(|q| self.normalize(q)).collect(),
            ),
            Pattern::Tuple(ps, _) => Pat::Con(
                Con::Tuple(ps.len()),
                ps.iter().map(|q| self.normalize(q)).collect(),
            ),
            Pattern::List(ps, rest, _) => {
                let mut tail = if rest.is_some() {
                    Pat::Wild
                } else {
                    Pat::Con(Con::Nil, vec![])
                };
                for q in ps.iter().rev() {
                    tail = Pat::Con(Con::Cons, vec![self.normalize(q), tail]);
                }
                tail
            }
            Pattern::Cons(h, t, _) => {
                Pat::Con(Con::Cons, vec![self.normalize(h), self.normalize(t)])
            }
            Pattern::Struct(name, fps, _) => {
                let args = match self.decl(name) {
                    Some(Decl::Struct(_, fields)) => fields
                        .iter()
                        .map(|fd| match fps.iter().find(|(f, _)| *f == fd.name) {
                            Some((_, q)) => self.normalize(q),
                            None => Pat::Wild,
                        })
                        .collect(),
                    _ => fps.iter().map(|(_, q)| self.normalize(q)).collect(),
                };
                Pat::Con(Con::Struct(name.clone()), args)
            }
            Pattern::Or(a, b, _) => {
                Pat::Or(Box::new(self.normalize(a)), Box::new(self.normalize(b)))
            }
        }
    }

    /// The constructors of `ty`, each with its argument types, or `None`
    /// for a type only a wildcard covers: `Int`, `String`, a function, a
    /// reference, a type parameter, an unsolved variable. Resolve `ty`
    /// first. A generic type's constructors take its type arguments: the
    /// signature of `Option<Bool>` is `Some` with `[Bool]`, then `None`.
    fn signature(&self, ty: &Ty) -> Option<Signature> {
        if let TyKind::Meta(_) = ty.kind {
            return None; // never resolve the usefulness test's placeholder variable
        }
        let ty = self.resolve(ty);
        match &ty.kind {
            TyKind::Bool => Some(vec![(Con::Bool(false), vec![]), (Con::Bool(true), vec![])]),
            TyKind::Unit => Some(vec![(Con::Unit, vec![])]),
            TyKind::Tuple(ts) => Some(vec![(Con::Tuple(ts.len()), ts.to_vec())]),
            TyKind::List(t) => Some(vec![
                (Con::Nil, vec![]),
                (Con::Cons, vec![(**t).clone(), ty.clone()]),
            ]),
            TyKind::Named(name, args) => match self.decl(name)? {
                Decl::Type(g, vs) => {
                    let map: HashMap<Name, Ty> = g
                        .params
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(args.iter().cloned())
                        .collect();
                    Some(
                        vs.iter()
                            .map(|v| {
                                (
                                    Con::Ctor(v.name.clone()),
                                    v.fields.iter().map(|f| f.substitute(&map)).collect(),
                                )
                            })
                            .collect(),
                    )
                }
                Decl::Struct(g, fs) => {
                    let map: HashMap<Name, Ty> = g
                        .params
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(args.iter().cloned())
                        .collect();
                    Some(vec![(
                        Con::Struct(name.clone()),
                        fs.iter().map(|f| f.ty.substitute(&map)).collect(),
                    )])
                }
                _ => None,
            },
            _ => None,
        }
    }
}

fn bind_var(
    binds: &mut Vec<(Name, Ty, Span)>,
    x: &Name,
    ty: &Ty,
    span: Span,
) -> Result<(), TyError> {
    if binds.iter().any(|(y, _, _)| y == x) {
        return Err(TyError::NonLinearPattern {
            name: x.clone(),
            span,
        });
    }
    binds.push((x.clone(), ty.clone(), span));
    Ok(())
}

fn occurs(id: u32, ty: &Ty) -> bool {
    match &ty.kind {
        TyKind::Meta(m) => *m == id,
        TyKind::Tuple(ts) | TyKind::Named(_, ts) => ts.iter().any(|t| occurs(id, t)),
        TyKind::List(t) | TyKind::Ref(t) => occurs(id, t),
        TyKind::Fn(ps, r) => ps.iter().any(|t| occurs(id, t)) || occurs(id, r),
        _ => false,
    }
}

/// Provided helpers (Milestone M5): plumbing that no typing rule describes.
/// Paste this module at the end of the file, unchanged.
mod helpers {
    use crate::ast::{Decl, Expr, Name, Span, Ty, TyKind};
    use crate::types::{Checker, Ctx, TyError};
    use std::ops::Range;

    type Res<T> = Result<T, TyError>;
    type Bounds = Range<usize>;

    impl Checker {
        /// A type annotation written inside a body (`let x: T`, `|x: T|`): `Self`
        /// resolved to the enclosing `impl`'s type, and every name it uses checked
        /// to be a declared type or a type parameter in scope (`Self` outside an
        /// `impl` names no type).
        pub fn annotation(&self, ty: &Ty, ctx: &Ctx, span: Span) -> Res<Ty> {
            let ty = match ctx.self_ty() {
                Some(self_ty) => ty.with_self(&self_ty),
                None => ty.clone(),
            };
            self.validate_type(&ty, span)?;
            Ok(ty)
        }

        /// The type of a native prelude function (Appendix C, "Functions").
        /// `print` / `println` / `to_string` carry a `Print` bound and `contains`
        /// an `Eq` bound; until M8 `len` carries `Len` and `min` / `max` /
        /// `minimum` / `maximum` carry `Ord`, which the built-in types satisfy.
        /// `None` for a name that is not a native primitive.
        pub fn native_fn_type(&mut self, name: &str, span: Span) -> Option<Ty> {
            let opt = |t: Ty| Ty::named("Option".to_string(), vec![t]);
            let sig = match name {
                "print" | "println" => {
                    let t = self.fresh_meta();
                    self.require_bound("Print".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::unit())
                }
                "to_string" => {
                    let t = self.fresh_meta();
                    self.require_bound("Print".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::str())
                }
                "abs" => Ty::func(vec![Ty::int()], Ty::int()),
                "even" | "odd" => Ty::func(vec![Ty::int()], Ty::bool()),
                "range" => Ty::func(vec![Ty::int(), Ty::int()], Ty::list(Ty::int())),
                #[cfg(not(feature = "m8"))]
                "len" => {
                    let t = self.fresh_meta();
                    self.require_bound("Len".to_string(), t.clone(), span);
                    Ty::func(vec![t], Ty::int())
                }
                #[cfg(not(feature = "m8"))]
                "min" | "max" => {
                    let t = self.fresh_meta();
                    self.require_bound("Ord".to_string(), t.clone(), span);
                    Ty::func(vec![t.clone(), t.clone()], t)
                }
                #[cfg(not(feature = "m8"))]
                "minimum" | "maximum" => {
                    let t = self.fresh_meta();
                    self.require_bound("Ord".to_string(), t.clone(), span);
                    Ty::func(vec![Ty::list(t.clone())], opt(t))
                }
                "contains" => {
                    let t = self.fresh_meta();
                    self.require_bound("Eq".to_string(), t.clone(), span);
                    Ty::func(vec![Ty::list(t.clone()), t], Ty::bool())
                }
                "head" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![Ty::list(t.clone())], opt(t))
                }
                "tail" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![Ty::list(t.clone())], opt(Ty::list(t)))
                }
                "unwrap_or" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![opt(t.clone()), t.clone()], t)
                }
                "map" => {
                    let (a, b) = (self.fresh_meta(), self.fresh_meta());
                    Ty::func(
                        vec![Ty::list(a.clone()), Ty::func(vec![a], b.clone())],
                        Ty::list(b),
                    )
                }
                "filter" => {
                    let a = self.fresh_meta();
                    let keep = Ty::func(vec![a.clone()], Ty::bool());
                    Ty::func(vec![Ty::list(a.clone()), keep], Ty::list(a))
                }
                "fold" => {
                    let (a, b) = (self.fresh_meta(), self.fresh_meta());
                    Ty::func(
                        vec![
                            Ty::list(a.clone()),
                            b.clone(),
                            Ty::func(vec![b.clone(), a], b.clone()),
                        ],
                        b,
                    )
                }
                "is_some" => {
                    let t = self.fresh_meta();
                    Ty::func(vec![opt(t)], Ty::bool())
                }
                "read_int" => Ty::func(vec![], Ty::int()),
                "read_bool" => Ty::func(vec![], Ty::bool()),
                "read_line" => Ty::func(vec![], Ty::str()),
                "read_int_opt" => Ty::func(vec![], opt(Ty::int())),
                "read_bool_opt" => Ty::func(vec![], opt(Ty::bool())),
                "read_line_opt" => Ty::func(vec![], opt(Ty::str())),
                _ => return None,
            };
            Some(sig)
        }

        /// The type of the top-level global `x`: its annotation, or the type
        /// the driver recorded for its initializer. `None` if `x` is not a
        /// global.
        pub fn global_type(&mut self, x: &Name) -> Option<Res<Ty>> {
            let (annot, init) = match self.decl(x) {
                Some(Decl::Global(annot, init)) => (annot.clone(), init.clone()),
                _ => return None,
            };
            Some(match (annot, self.global_types.get(x)) {
                (Some(ty), _) => Ok(ty),
                (None, Some(ty)) => Ok(ty.clone()),
                (None, None) => self.check_expr(&init, &Ctx::new(None, None), None),
            })
        }

        /// Synthesize the type of a call's callee, resolved, and note what the
        /// call's bookkeeping needs: a named callee is exempt from the
        /// determination rule, and the bounds the callee's type carries come
        /// back as a range to pass to `finish_call`.
        pub fn check_callee(&mut self, f: &Expr, ctx: &Ctx) -> Res<(Ty, Bounds)> {
            let start = self.obligations.len();
            let ty = self.check_expr(f, ctx, None)?;
            if matches!(f, Expr::Var(..)) {
                self.note_callee(f.span());
            }
            Ok((self.resolve(&ty), start..self.obligations.len()))
        }

        /// Call after checking a call's arguments against the parameter types
        /// `param_tys`: a bound the callee placed on a type parameter is
        /// reported at the argument whose parameter mentions it, or at the
        /// whole call if none does.
        pub fn finish_call(
            &mut self,
            bounds: Bounds,
            param_tys: &[Ty],
            args: &[Expr],
            call_span: Span,
        ) {
            for i in bounds {
                let want = &self.obligations[i].1;
                let blamed = param_tys.iter().position(|p| contains_ty(p, want));
                self.obligations[i].2 = match blamed {
                    Some(j) => args[j].span(),
                    None => call_span,
                };
            }
        }

        /// An operand whose type is still unknown where its rule needs it: in
        /// code that never runs nothing is required of it; elsewhere its type
        /// is undetermined.
        pub fn undetermined(&mut self, span: Span) -> Res<Ty> {
            if self.in_dead_code(span) {
                Ok(self.fresh_meta())
            } else {
                Err(TyError::Ambiguous { span })
            }
        }
    }

    /// Whether `needle` occurs in `hay` (structurally, spans aside).
    fn contains_ty(hay: &Ty, needle: &Ty) -> bool {
        if hay == needle {
            return true;
        }
        let any = |ts: &[Ty]| ts.iter().any(|t| contains_ty(t, needle));
        match &hay.kind {
            TyKind::Tuple(ts) | TyKind::Named(_, ts) => any(ts),
            TyKind::List(t) | TyKind::Ref(t) => contains_ty(t, needle),
            TyKind::Fn(ps, r) => any(ps) || contains_ty(r, needle),
            _ => false,
        }
    }
}

/// Provided helpers (Milestone M8): finding the method a call names, and
/// the instantiation a struct literal needs. Paste this module at the end
/// of the file, unchanged.
mod objects {
    use crate::ast::{Decl, Expr, Field, Generics, Method, Name, Sig, Span};
    use crate::ast::{TraitRef, Ty, TyKind};
    use crate::types::{builtin_conforms, head_key, Checker, Ctx, TyError};
    use std::collections::HashMap;

    type Res<T> = Result<T, TyError>;
    type Subst = HashMap<Name, Ty>;
    /// The `from` a `?` converts through, if one applies.
    type Conversion = Option<Method>;

    /// A method a call can run, as [`Checker::find_method`] found it.
    pub struct Found {
        /// whether the method takes `self`
        pub has_self: bool,
        /// the receiver as a `NotAMethod` error names it
        pub ty: String,
        /// whether it was found through a type parameter's bound
        pub is_param: bool,
        how: How,
    }

    enum How {
        /// a method of an `impl`: its generics, the type it extends, and it
        Impl(Box<(Generics, Ty, Method)>),
        /// a trait's signature: a built-in conformance, or a bound
        Sig(Sig),
    }

    impl Checker {
        /// The generics and fields of the struct `name`, if it is one.
        pub fn struct_decl(&self, name: &str) -> Option<(Generics, Vec<Field>)> {
            match self.decl(name) {
                Some(Decl::Struct(g, fields)) => Some((g.clone(), fields.clone())),
                _ => None,
            }
        }

        /// The type a bare name stands for as the receiver of an associated
        /// call: a struct or `type` with fresh variables for its parameters,
        /// or `Int`, `Bool`, `String`. `None` for any other name.
        pub fn type_receiver(&mut self, name: &str) -> Option<Ty> {
            match name {
                "Int" => return Some(Ty::int()),
                "Bool" => return Some(Ty::bool()),
                "String" => return Some(Ty::str()),
                _ => {}
            }
            let generics = match self.decl(name) {
                Some(Decl::Struct(g, _)) | Some(Decl::Type(g, _)) => g.clone(),
                _ => return None,
            };
            let map = self.fresh_for(&generics);
            Some(Ty::named(name.to_string(), args_of(&generics, &map)))
        }

        /// A struct literal's type, with fresh variables for the struct's
        /// parameters, its declared bounds required, and an expected type of
        /// the same head unified in. Also returns the instantiation, to apply
        /// to each field's declared type with `Ty::substitute`.
        pub fn instantiate_struct(
            &mut self,
            name: &str,
            generics: &Generics,
            expected: Option<&Ty>,
            span: Span,
        ) -> Res<(Ty, Subst)> {
            let map = self.fresh_for(generics);
            self.require_bounds(generics, &map, span);
            let ty = Ty::named(name.to_string(), args_of(generics, &map));
            if let Some(want) = expected.map(|t| self.resolve(t)) {
                if same_head(&ty, &want) {
                    self.unify(&ty, &want, span)?;
                }
            }
            Ok((ty, map))
        }

        /// The method `m` that a call on a receiver of type `recv` can run:
        /// an `impl`'s method for the receiver's head, a built-in
        /// conformance's, or the trait method a bounded type parameter
        /// promises. Where several instances of a generic trait provide `m`,
        /// the arguments choose, and the choice is recorded for the
        /// evaluator. `None` when nothing provides `m`.
        pub fn find_method(
            &mut self,
            recv: &Ty,
            m: &str,
            args: &[Expr],
            ctx: &Ctx,
            span: Span,
        ) -> Res<Option<Found>> {
            let mut cands = self.impl_methods(recv, m);
            if cands.len() > 1 {
                cands = self.choose_instance(cands, recv, m, args, ctx, span)?;
            }
            if let Some((generics, impl_ty, method)) = cands.into_iter().next() {
                let ty = head_key(recv).unwrap_or_else(|| "T".to_string());
                return Ok(Some(Found {
                    has_self: method.has_self,
                    ty,
                    is_param: false,
                    how: How::Impl(Box::new((generics, impl_ty, method))),
                }));
            }
            if let Some(sig) = self.builtin_sig(recv, m) {
                return Ok(Some(self.found_sig(sig, recv)));
            }
            if let Some(sig) = self.bound_sig(recv, m) {
                return Ok(Some(self.found_sig(sig, recv)));
            }
            Ok(None)
        }

        /// The parameter types and the result type of a found method, with
        /// `Self` read as `recv` and an `impl`'s parameters solved from
        /// `recv`. An `impl` at another instance than `recv`'s is
        /// `NoSuchMethod`; an `impl`'s own bounds are required at the call.
        pub fn method_sig(
            &mut self,
            found: &Found,
            recv: &Ty,
            m: &str,
            span: Span,
        ) -> Res<(Vec<Ty>, Ty)> {
            let (map, params, ret): (Subst, Vec<Ty>, Ty) = match &found.how {
                How::Sig(sig) => {
                    let ps = sig.params.iter().map(|p| p.ty.clone()).collect();
                    (Subst::new(), ps, sig.ret.clone())
                }
                How::Impl(b) => {
                    let (generics, impl_ty, method) = &**b;
                    let map = self.fresh_for(generics);
                    let impl_ty = impl_ty.substitute(&map).with_self(recv);
                    let saved = self.metas.clone();
                    if self.unify(&impl_ty, recv, span).is_err() {
                        self.metas = saved;
                        return Err(TyError::NoSuchMethod {
                            method: m.to_string(),
                            span,
                        });
                    }
                    self.require_bounds(generics, &map, span);
                    let ps = method.params.iter().map(|p| p.ty.clone()).collect();
                    (map, ps, method.ret.clone())
                }
            };
            let inst = |t: &Ty| t.substitute(&map).with_self(recv);
            Ok((params.iter().map(inst).collect(), inst(&ret)))
        }

        /// The `from` of the `impl From<src> for tgt` that converts a `?`'s
        /// error type `src` into the function's `tgt`, with the impl's own
        /// bounds required. Always `None` before M8, where the two error
        /// types must agree.
        pub fn find_from(&mut self, src: &Ty, tgt: &Ty, span: Span) -> Conversion {
            if !cfg!(feature = "m8") {
                return None;
            }
            let impls = self.program().impls.clone();
            for imp in &impls {
                let Some(tr) = &imp.trait_ else { continue };
                if tr.name != "From" || tr.args.len() != 1 {
                    continue;
                }
                let saved = self.metas.clone();
                let map = self.fresh_for(&imp.generics);
                let covers = self.unify(&imp.ty.substitute(&map), tgt, span).is_ok()
                    && self.unify(&tr.args[0].substitute(&map), src, span).is_ok();
                if !covers {
                    self.metas = saved;
                    continue;
                }
                self.require_bounds(&imp.generics, &map, span);
                return imp.methods.iter().find(|m| m.name == "from").cloned();
            }
            None
        }

        /// Every `impl` method named `m` for the receiver's head.
        fn impl_methods(&self, recv: &Ty, m: &str) -> Vec<(Generics, Ty, Method)> {
            let Some(key) = head_key(recv) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for imp in &self.program().impls {
                if head_key(&imp.ty).as_deref() != Some(key.as_str()) {
                    continue;
                }
                if let Some(meth) = imp.methods.iter().find(|x| x.name == m) {
                    out.push((imp.generics.clone(), imp.ty.clone(), meth.clone()));
                }
            }
            out
        }

        /// Of several instances' methods, the one the arguments fit, recorded
        /// at the call; none fitting keeps the first, for its argument check
        /// to report. A lambda fits any function type of its arity.
        fn choose_instance(
            &mut self,
            candidates: Vec<(Generics, Ty, Method)>,
            recv: &Ty,
            m: &str,
            args: &[Expr],
            ctx: &Ctx,
            span: Span,
        ) -> Res<Vec<(Generics, Ty, Method)>> {
            let mut atys: Vec<Result<Ty, usize>> = Vec::with_capacity(args.len());
            for a in args {
                atys.push(match a {
                    Expr::Lambda(ps, _, _) => Err(ps.len()),
                    _ => Ok(self.check_expr(a, ctx, None)?),
                });
            }
            let mut fits = Vec::new();
            for c in &candidates {
                let saved = self.metas.clone();
                let ok = self.fits(c, recv, &atys, span);
                self.metas = saved;
                if ok {
                    fits.push(c.clone());
                }
            }
            match fits.len() {
                0 => Ok(candidates.into_iter().take(1).collect()),
                1 => {
                    self.record_conversion(span, fits[0].2.clone());
                    Ok(fits)
                }
                _ => Err(TyError::AmbiguousMethod {
                    method: m.to_string(),
                    span,
                }),
            }
        }

        /// Whether a candidate's signature fits the receiver and arguments.
        fn fits(
            &mut self,
            c: &(Generics, Ty, Method),
            recv: &Ty,
            atys: &[Result<Ty, usize>],
            span: Span,
        ) -> bool {
            let map = self.fresh_for(&c.0);
            let inst = |t: &Ty| t.substitute(&map).with_self(recv);
            if self.unify(&inst(&c.1), recv, span).is_err() {
                return false;
            }
            if c.2.params.len() != atys.len() {
                return false;
            }
            for (p, t) in c.2.params.iter().zip(atys) {
                let pty = self.resolve(&inst(&p.ty));
                let ok = match t {
                    Ok(t) => self.unify(&pty, t, span).is_ok(),
                    Err(arity) => match &pty.kind {
                        TyKind::Fn(ps, _) => ps.len() == *arity,
                        TyKind::Meta(_) => true,
                        _ => false,
                    },
                };
                if !ok {
                    return false;
                }
            }
            true
        }

        /// The signature of `m` in a trait the receiver's built-in type
        /// conforms to (`1.cmp(2)`).
        fn builtin_sig(&self, recv: &Ty, m: &str) -> Option<Sig> {
            let key = head_key(recv)?;
            for (name, decl) in &self.program().decls {
                let Decl::Trait(_, sigs) = decl else { continue };
                if !builtin_conforms(name, Some(&key)) {
                    continue;
                }
                if let Some(sig) = sigs.iter().find(|s| s.name == m) {
                    return Some(sig.clone());
                }
            }
            None
        }

        /// The signature of `m` in the bound of a type parameter `recv`,
        /// with the trait's own parameters read as the bound's arguments.
        fn bound_sig(&self, recv: &Ty, m: &str) -> Option<Sig> {
            let TyKind::Named(tvar, _) = &recv.kind else {
                return None;
            };
            let bound: TraitRef = self.bound_of(tvar)?.clone();
            let Some(Decl::Trait(tg, sigs)) = self.decl(&bound.name) else {
                return None;
            };
            let sig = sigs.iter().find(|s| s.name == m)?;
            let names = tg.params.iter().map(|p| p.name.clone());
            let map: Subst = names.zip(bound.args.iter().cloned()).collect();
            let mut sig = sig.clone();
            for p in &mut sig.params {
                p.ty = p.ty.substitute(&map);
            }
            sig.ret = sig.ret.substitute(&map);
            Some(sig)
        }

        fn found_sig(&self, sig: Sig, recv: &Ty) -> Found {
            Found {
                has_self: sig.has_self,
                ty: recv.to_string(),
                is_param: self.is_type_param(recv),
                how: How::Sig(sig),
            }
        }

        /// A fresh variable for each of a declaration's type parameters.
        fn fresh_for(&mut self, generics: &Generics) -> Subst {
            let names = generics.params.iter().map(|p| p.name.clone());
            names.map(|n| (n, self.fresh_meta())).collect()
        }

        /// The bounds a declaration's parameters carry, required of `map`.
        fn require_bounds(&mut self, generics: &Generics, map: &Subst, span: Span) {
            for tp in &generics.params {
                if let Some(bound) = &tp.bound {
                    let tr = TraitRef {
                        name: bound.name.clone(),
                        args: bound.args.iter().map(|a| a.substitute(map)).collect(),
                        span: bound.span,
                    };
                    self.require_trait(tr, map[&tp.name].clone(), span);
                }
            }
        }
    }

    /// Whether two types are applications of one named type.
    fn same_head(a: &Ty, b: &Ty) -> bool {
        match (&a.kind, &b.kind) {
            (TyKind::Named(x, _), TyKind::Named(y, _)) => x == y,
            _ => false,
        }
    }

    /// The type arguments of an instantiation, in declaration order.
    fn args_of(generics: &Generics, map: &Subst) -> Vec<Ty> {
        generics
            .params
            .iter()
            .map(|p| map[&p.name].clone())
            .collect()
    }
}

/// Provided helpers (Milestone M7): the usefulness test behind
/// exhaustiveness checking. Paste this module at the end of the file,
/// unchanged. Until `is_exhaustive` calls `covers`, nothing reaches this
/// module, so `dead_code` is allowed here.
#[allow(dead_code)]
pub mod exhaustive {
    use crate::ast::{Name, Ty};
    use std::collections::HashSet;

    /// A pattern as the usefulness test sees it: a wildcard, a constructor
    /// applied to sub-patterns, or two alternatives. A variable is a
    /// wildcard here, since it matches anything.
    #[derive(Clone, Debug)]
    pub enum Pat {
        Wild,
        Con(Con, Vec<Pat>),
        Or(Box<Pat>, Box<Pat>),
    }

    /// The constructor at the head of a pattern. Literals are constructors
    /// with no arguments; a tuple of width n is one constructor of arity n;
    /// a list is `Nil` or `Cons(head, tail)`; a struct is one constructor
    /// whose arguments are its fields in declaration order.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub enum Con {
        Int(i64),
        Bool(bool),
        Str(String),
        Unit,
        Tuple(usize),
        Nil,
        Cons,
        Ctor(Name),
        Struct(Name),
    }

    /// A type's constructors, each with its argument types.
    pub type Signature = Vec<(Con, Vec<Ty>)>;

    /// The function `covers` asks for a type's signature: `None` for a type
    /// that only a wildcard covers (`Int`, `String`, a function, ...).
    pub type SignatureOf<'a> = dyn Fn(&Ty) -> Option<Signature> + 'a;

    /// One row of the pattern matrix: a pattern per column.
    type Row = Vec<Pat>;

    /// Whether the rows cover every value of `ty`: no value of that type
    /// escapes all of them.
    pub fn covers(rows: &[Pat], ty: &Ty, signature: &SignatureOf<'_>) -> bool {
        let matrix: Vec<Row> = rows.iter().map(|p| vec![p.clone()]).collect();
        !useful(&matrix, &[Pat::Wild], std::slice::from_ref(ty), signature)
    }

    /// Whether some value (of `tys`, one type per column) matches `q` and
    /// no row of `rows`.
    fn useful(rows: &[Row], q: &[Pat], tys: &[Ty], sig: &SignatureOf<'_>) -> bool {
        let Some((head, q_rest)) = q.split_first() else {
            return rows.is_empty();
        };
        let (ty, tys_rest) = (&tys[0], &tys[1..]);
        // Continue with `pats` in place of the first column.
        let go = |rows2: &[Row], pats: Vec<Pat>, arg_tys: Vec<Ty>| {
            let mut q2 = pats;
            q2.extend_from_slice(q_rest);
            let mut tys2 = arg_tys;
            tys2.extend_from_slice(tys_rest);
            useful(rows2, &q2, &tys2, sig)
        };
        match head {
            Pat::Or(a, b) => {
                go(rows, vec![(**a).clone()], vec![ty.clone()])
                    || go(rows, vec![(**b).clone()], vec![ty.clone()])
            }
            Pat::Con(c, args) => {
                let arg_tys = arg_types(sig(ty), c, args.len());
                go(&specialize(rows, c, args.len()), args.clone(), arg_tys)
            }
            Pat::Wild => {
                let heads = head_constructors(rows);
                let complete = sig(ty).filter(|cons| is_complete(cons, &heads));
                match complete {
                    Some(cons) => cons.into_iter().any(|(c, arg_tys)| {
                        let rows2 = specialize(rows, &c, arg_tys.len());
                        go(&rows2, vec![Pat::Wild; arg_tys.len()], arg_tys)
                    }),
                    None => useful(&default_rows(rows), q_rest, tys_rest, sig),
                }
            }
        }
    }

    /// Constructor `c`'s argument types, or `n` placeholders when the type
    /// has no signature (a literal of `Int` or `String`).
    fn arg_types(sig: Option<Signature>, c: &Con, n: usize) -> Vec<Ty> {
        let found = sig.and_then(|s| s.into_iter().find(|(k, _)| k == c));
        match found {
            Some((_, tys)) => tys,
            None => vec![Ty::meta(u32::MAX); n],
        }
    }

    /// Whether every constructor of a (non-empty) signature heads some row.
    fn is_complete(sig: &Signature, heads: &HashSet<Con>) -> bool {
        !sig.is_empty() && sig.iter().all(|(c, _)| heads.contains(c))
    }

    /// Every constructor at the head of some row, alternatives flattened.
    fn head_constructors(rows: &[Row]) -> HashSet<Con> {
        fn heads(p: &Pat, out: &mut HashSet<Con>) {
            match p {
                Pat::Wild => {}
                Pat::Con(c, _) => {
                    out.insert(c.clone());
                }
                Pat::Or(a, b) => {
                    heads(a, out);
                    heads(b, out);
                }
            }
        }
        let mut out = HashSet::new();
        for p in rows.iter().filter_map(|row| row.first()) {
            heads(p, &mut out);
        }
        out
    }

    /// The rows specialized to constructor `c` of arity `n`: a row headed
    /// by `c` gives its arguments then its other columns, a row headed by a
    /// wildcard gives `n` wildcards then its other columns, and a row headed
    /// by another constructor is dropped.
    fn specialize(rows: &[Row], c: &Con, n: usize) -> Vec<Row> {
        let mut out = Vec::new();
        for row in rows {
            let Some((head, rest)) = row.split_first() else {
                continue;
            };
            match head {
                Pat::Con(k, args) if k == c => {
                    out.push([args.as_slice(), rest].concat());
                }
                Pat::Con(..) => {}
                Pat::Wild => {
                    let wilds = vec![Pat::Wild; n];
                    out.push([wilds.as_slice(), rest].concat());
                }
                Pat::Or(a, b) => {
                    for alt in [a, b] {
                        let r = [std::slice::from_ref(&**alt), rest].concat();
                        out.extend(specialize(&[r], c, n));
                    }
                }
            }
        }
        out
    }

    /// The rows headed by a wildcard, without that column.
    fn default_rows(rows: &[Row]) -> Vec<Row> {
        let mut out = Vec::new();
        for row in rows {
            let Some((head, rest)) = row.split_first() else {
                continue;
            };
            match head {
                Pat::Wild => out.push(rest.to_vec()),
                Pat::Con(..) => {}
                Pat::Or(a, b) => {
                    for alt in [a, b] {
                        let r = [std::slice::from_ref(&**alt), rest].concat();
                        out.extend(default_rows(&[r]));
                    }
                }
            }
        }
        out
    }
}
