//! The evaluator — YOUR file.  \[student\]
//!
//! [`eval_expr`](Interpreter::eval_expr) turns one [`Expr`] into a [`Value`], or
//! leaves evaluation early through [`Control`] (a stuck `Raise`, or a `Return`).
//! It is the heart of the interpreter and the one method you grow across the
//! milestones. Every `Expr` variant already has an arm; a variant you have not
//! reached yet is a milestone-tagged hole. To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m3!' src
//! ```
//!
//! To fill one in, replace its `todo_mN!(..)` with the rule's implementation,
//! destructuring the arm's `..` into the fields you need — for example
//! `Expr::Lit(lit, span) => …`. A block is just `Expr::Block`, so statement and
//! block evaluation live inside this one method; factor out a helper if you
//! like — the grader only ever calls `eval_expr`.
//!
//! Two contracts these arms must keep. A Bridger call — a function or method
//! body, and the `from` a `?` runs — is entered through
//! `Interpreter::enter_call` and left through `Interpreter::leave_call`,
//! balanced, so runaway recursion becomes a clean `RuntimeError::StackOverflow`
//! rather than aborting the process; this is the run-time call depth, separate
//! from the static nesting bound the checker enforces. And the `?` and
//! method-dispatch arms (M7, M8) read the type checker's choices from
//! `self.conversions`, keyed by an expression's span: look one up at the same
//! span the checker recorded it at (`Checker::record_conversion`), or a `?`
//! quietly passes its payload through unconverted.

use super::Interpreter;
use super::{Control, Env, Value};
use crate::ast::Expr;
use crate::ast::{Decl, Name, Pattern};
use crate::ast::{Method, Span};
use crate::relations::engine::named_holes;
use std::rc::Rc;

impl Interpreter {
    /// Evaluate `e` in environment `env`.
    pub fn eval_expr(&mut self, e: &Expr, env: &Env) -> Result<Value, Control> {
        // `env` goes unused until M2 (E-Var, E-Block). Delete this line once you
        // read from `env`; it only keeps the unused-variable lint quiet for now.
        let _ = env;
        match e {
            // ---- M1: expressions ----
            Expr::Lit(lit, _span) => {
                let v = match lit {
                    crate::ast::Lit::Int(i) => Value::Int(*i),
                    crate::ast::Lit::Bool(b) => Value::Bool(*b),
                    crate::ast::Lit::Str(s) => Value::Str(s.clone().into()),
                    crate::ast::Lit::Unit => Value::Unit,
                };
                Ok(v)
            }
            Expr::Unary(op, sub, span) => {
                let v = self.eval_expr(sub, env)?;
                match (op, v) {
                    (crate::ast::UnOp::Neg, Value::Int(i)) => Ok(Value::Int(i.wrapping_neg())),
                    (crate::ast::UnOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                    (crate::ast::UnOp::Neg, other) => {
                        Err(crate::interp::error::RuntimeError::TypeError {
                            expected: crate::ast::Ty::int(),
                            found: crate::interp::value::type_of(&other),
                            span: *span,
                        }
                        .into())
                    }
                    (crate::ast::UnOp::Not, other) => {
                        Err(crate::interp::error::RuntimeError::TypeError {
                            expected: crate::ast::Ty::bool(),
                            found: crate::interp::value::type_of(&other),
                            span: *span,
                        }
                        .into())
                    }
                    (crate::ast::UnOp::Ref, v) => {
                        let loc = self.store.alloc(v);
                        Ok(Value::Ref(loc))
                    }
                    (crate::ast::UnOp::Deref, Value::Ref(loc)) => Ok(self.store.read(loc)),
                    (crate::ast::UnOp::Deref, other) => {
                        Err(crate::interp::error::RuntimeError::TypeError {
                            expected: crate::ast::Ty::reference(crate::ast::Ty::meta(0)),
                            found: crate::interp::value::type_of(&other),
                            span: *span,
                        }
                        .into())
                    }
                }
            }
            Expr::Binary(op, lhs, rhs, span) => {
                use crate::ast::BinOp::*;
                use crate::ast::Ty;
                use crate::interp::error::RuntimeError;
                use crate::interp::value::{type_of, List};

                if matches!(op, And) {
                    return match self.eval_expr(lhs, env)? {
                        Value::Bool(false) => Ok(Value::Bool(false)),
                        Value::Bool(true) => match self.eval_expr(rhs, env)? {
                            Value::Bool(b) => Ok(Value::Bool(b)),
                            other => Err(RuntimeError::TypeError {
                                expected: Ty::bool(),
                                found: type_of(&other),
                                span: *span,
                            }
                            .into()),
                        },
                        other => Err(RuntimeError::TypeError {
                            expected: Ty::bool(),
                            found: type_of(&other),
                            span: *span,
                        }
                        .into()),
                    };
                }
                if matches!(op, Or) {
                    return match self.eval_expr(lhs, env)? {
                        Value::Bool(true) => Ok(Value::Bool(true)),
                        Value::Bool(false) => match self.eval_expr(rhs, env)? {
                            Value::Bool(b) => Ok(Value::Bool(b)),
                            other => Err(RuntimeError::TypeError {
                                expected: Ty::bool(),
                                found: type_of(&other),
                                span: *span,
                            }
                            .into()),
                        },
                        other => Err(RuntimeError::TypeError {
                            expected: Ty::bool(),
                            found: type_of(&other),
                            span: *span,
                        }
                        .into()),
                    };
                }

                let l = self.eval_expr(lhs, env)?;
                let r = self.eval_expr(rhs, env)?;

                match op {
                    Eq | Ne => {
                        if let Some(t) = crate::interp::value::uncomparable(&l)
                            .or_else(|| crate::interp::value::uncomparable(&r))
                        {
                            return Err(RuntimeError::NotComparable {
                                found: t,
                                span: *span,
                            }
                            .into());
                        }
                        let same = l == r;
                        Ok(Value::Bool(if matches!(op, Eq) { same } else { !same }))
                    }

                    Add | Sub | Mul | Div | Mod | Lt | Le | Gt | Ge => {
                        let (a, b) = match (&l, &r) {
                            (Value::Int(a), Value::Int(b)) => (*a, *b),
                            (Value::Int(_), _) => {
                                return Err(RuntimeError::TypeError {
                                    expected: Ty::int(),
                                    found: type_of(&r),
                                    span: *span,
                                }
                                .into())
                            }
                            _ => {
                                return Err(RuntimeError::TypeError {
                                    expected: Ty::int(),
                                    found: type_of(&l),
                                    span: *span,
                                }
                                .into())
                            }
                        };
                        match op {
                            Add => Ok(Value::Int(a.wrapping_add(b))),
                            Sub => Ok(Value::Int(a.wrapping_sub(b))),
                            Mul => Ok(Value::Int(a.wrapping_mul(b))),
                            Div if b == 0 => Err(RuntimeError::DivByZero { span: *span }.into()),
                            Div => Ok(Value::Int(a.wrapping_div(b))),
                            Mod if b == 0 => Err(RuntimeError::DivByZero { span: *span }.into()),
                            Mod => Ok(Value::Int(a.wrapping_rem(b))),
                            Lt => Ok(Value::Bool(a < b)),
                            Le => Ok(Value::Bool(a <= b)),
                            Gt => Ok(Value::Bool(a > b)),
                            Ge => Ok(Value::Bool(a >= b)),
                            _ => unreachable!(),
                        }
                    }

                    Concat => match (l, r) {
                        (Value::Str(a), Value::Str(b)) => {
                            Ok(Value::Str(std::rc::Rc::from(format!("{a}{b}"))))
                        }
                        (Value::List(a), Value::List(b)) => Ok(Value::List(a.concat(&b))),
                        (Value::Str(_), bad_r) => Err(RuntimeError::TypeError {
                            expected: Ty::str(),
                            found: type_of(&bad_r),
                            span: *span,
                        }
                        .into()),
                        (Value::List(_), bad_r) => Err(RuntimeError::TypeError {
                            expected: Ty::list(Ty::meta(0)),
                            found: type_of(&bad_r),
                            span: *span,
                        }
                        .into()),
                        (bad_l, _bad_r) => Err(RuntimeError::TypeError {
                            expected: type_of(&bad_l),
                            found: type_of(&bad_l),
                            span: *span,
                        }
                        .into()),
                    },

                    Cons => match r {
                        Value::List(tail) => Ok(Value::List(List::cons(l, tail))),
                        other => Err(RuntimeError::TypeError {
                            expected: Ty::list(type_of(&l)),
                            found: type_of(&other),
                            span: *span,
                        }
                        .into()),
                    },

                    And | Or => unreachable!("handled above"),
                }
            }
            Expr::Tuple(elems, _span) => {
                let mut values = Vec::with_capacity(elems.len());
                for elem in elems {
                    values.push(self.eval_expr(elem, env)?);
                }
                Ok(Value::Tuple(values.into()))
            }
            Expr::List(elems, _span) => {
                let mut values = Vec::with_capacity(elems.len());
                for elem in elems {
                    values.push(self.eval_expr(elem, env)?);
                }
                Ok(Value::List(values.into()))
            }
            Expr::Proj(tuple_expr, idx, span) => match self.eval_expr(tuple_expr, env)? {
                Value::Tuple(items) => match items.get(*idx as usize) {
                    Some(v) => Ok(v.clone()),
                    None => Err(crate::interp::error::RuntimeError::NoSuchField {
                        field: idx.to_string(),
                        span: *span,
                    }
                    .into()),
                },
                _ => Err(crate::interp::error::RuntimeError::NoSuchField {
                    field: idx.to_string(),
                    span: *span,
                }
                .into()),
            },

            // ---- M2: binding ----
            Expr::Var(name, span) => match env.lookup(name) {
                Some(v) => Ok(v),
                None => Err(crate::interp::error::RuntimeError::UnboundVariable {
                    name: name.clone(),
                    span: *span,
                }
                .into()),
            },
            Expr::Block(stmts, tail, _span) => {
                let mut env = env.clone();
                for stmt in stmts {
                    match stmt {
                        crate::ast::Stmt::Let(name, _ty, rhs, _let_span) => {
                            let v = self.eval_expr(rhs, &env)?;
                            env = env.extend(name.clone(), v);
                        }
                        crate::ast::Stmt::Expr(e) => {
                            self.eval_expr(e, &env)?;
                        }
                    }
                }
                match tail {
                    Some(t) => self.eval_expr(t, &env),
                    None => Ok(Value::Unit),
                }
            }

            // ---- M3: state & control ----
            Expr::If(cond, then_branch, else_branch, span) => {
                use crate::ast::Ty;
                use crate::interp::error::RuntimeError;
                use crate::interp::value::type_of;

                match self.eval_expr(cond, env)? {
                    Value::Bool(true) => self.eval_expr(then_branch, env),
                    Value::Bool(false) => match else_branch {
                        Some(e) => self.eval_expr(e, env),
                        None => Ok(Value::Unit),
                    },
                    other => Err(RuntimeError::TypeError {
                        expected: Ty::bool(),
                        found: type_of(&other),
                        span: *span,
                    }
                    .into()),
                }
            }

            Expr::While(cond, body, span) => {
                use crate::ast::Ty;
                use crate::interp::error::RuntimeError;
                use crate::interp::value::type_of;

                loop {
                    match self.eval_expr(cond, env)? {
                        Value::Bool(true) => {
                            self.eval_expr(body, env)?;
                        }
                        Value::Bool(false) => break,
                        other => {
                            return Err(RuntimeError::TypeError {
                                expected: Ty::bool(),
                                found: type_of(&other),
                                span: *span,
                            }
                            .into())
                        }
                    }
                }
                Ok(Value::Unit)
            }

            Expr::For(name, iter_expr, body, span) => {
                use crate::ast::Ty;
                use crate::interp::error::RuntimeError;
                use crate::interp::value::type_of;

                match self.eval_expr(iter_expr, env)? {
                    Value::List(list) => {
                        for item in list.iter() {
                            let loop_env = env.extend(name.clone(), item.clone());
                            self.eval_expr(body, &loop_env)?;
                        }
                        Ok(Value::Unit)
                    }
                    other => Err(RuntimeError::TypeError {
                        expected: Ty::list(Ty::meta(0)),
                        found: type_of(&other),
                        span: *span,
                    }
                    .into()),
                }
            }
            Expr::Assign(lhs, rhs, span) => {
                use crate::ast::Ty;
                use crate::interp::error::RuntimeError;
                use crate::interp::value::type_of;

                match self.eval_expr(lhs, env)? {
                    Value::Ref(loc) => {
                        let v = self.eval_expr(rhs, env)?;
                        self.store.write(loc, v);
                        Ok(Value::Unit)
                    }
                    other => Err(RuntimeError::TypeError {
                        expected: Ty::reference(Ty::meta(0)),
                        found: type_of(&other),
                        span: *span,
                    }
                    .into()),
                }
            }
            Expr::Return(e, _span) => {
                let v = self.eval_expr(e, env)?;
                Err(Control::Return(v))
            }

            // ---- M4: functions ----
            Expr::Lambda(params, body, _span) => {
                let names: Vec<crate::ast::Name> = params.iter().map(|p| p.name.clone()).collect();
                Ok(Value::Closure(std::rc::Rc::new(
                    crate::interp::value::Closure::Bridger {
                        params: names,
                        body: (**body).clone(),
                        env: env.clone(),
                    },
                )))
            }
            Expr::Call(callee, args, span) => {
                use crate::interp::error::RuntimeError;
                use crate::interp::value::{type_of, Closure};

                let closure = match self.eval_expr(callee, env)? {
                    Value::Closure(c) => c,
                    Value::Relation(name) => {
                        let q = crate::ast::Query {
                            name,
                            args: args
                                .iter()
                                .map(|a| crate::ast::QArg::Expr(a.clone()))
                                .collect(),
                        };
                        let sols = self.solutions(&q, *span, env)?;
                        return Ok(Value::Bool(!sols.is_empty()));
                    }
                    other => {
                        return Err(RuntimeError::NotAFunction {
                            found: type_of(&other),
                            span: *span,
                        }
                        .into())
                    }
                };

                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval_expr(a, env)?);
                }

                match &*closure {
                    Closure::Native(id) => {
                        self.eval_prelude(*id, vals, *span).map_err(Control::from)
                    }
                    Closure::Bridger {
                        params,
                        body,
                        env: captured,
                    } => {
                        if params.len() != vals.len() {
                            return Err(RuntimeError::ArityMismatch {
                                expected: params.len(),
                                found: vals.len(),
                                span: *span,
                            }
                            .into());
                        }
                        let mut call_env = captured.clone();
                        for (p, v) in params.iter().zip(vals) {
                            call_env = call_env.extend(p.clone(), v);
                        }

                        self.enter_call(*span)?;
                        let result = self.eval_expr(body, &call_env);
                        self.leave_call();

                        match result {
                            Err(Control::Return(v)) => Ok(v),
                            other => other,
                        }
                    }
                }
            }

            // ---- M6: relations (queries go through `self.solutions`, engine.rs) ----
            Expr::Relation(rel, span) => {
                use crate::ast::{QArg, Rel};
                match rel {
                    Rel::Add(q) => {
                        if self.materializing {
                            return Err(
                                crate::interp::RuntimeError::QueryInFilter { span: *span }.into()
                            );
                        }
                        let arity = self.relation_arity(&q.name, *span, env)?;
                        let mut tuple = Vec::with_capacity(q.args.len());
                        let mut hole = false;
                        for a in &q.args {
                            match a {
                                QArg::Expr(x) => tuple.push(self.eval_expr(x, env)?),
                                QArg::Hole(_) => hole = true,
                            }
                        }
                        if q.args.len() != arity {
                            return Err(crate::interp::RuntimeError::ArityMismatch {
                                expected: arity,
                                found: q.args.len(),
                                span: *span,
                            }
                            .into());
                        }
                        if hole {
                            return Err(
                                crate::interp::RuntimeError::HoleInAdd { span: *span }.into()
                            );
                        }
                        self.db.add(&q.name, tuple);
                        Ok(Value::Unit)
                    }
                    Rel::Clear(name) => {
                        if self.materializing {
                            return Err(
                                crate::interp::RuntimeError::QueryInFilter { span: *span }.into()
                            );
                        }
                        self.relation_arity(name, *span, env)?;
                        self.db.clear(name);
                        Ok(Value::Unit)
                    }
                    Rel::Solutions(q) => {
                        let sols = self.solutions(q, *span, env)?;
                        let holes = named_holes(q);
                        let pick = |s: &crate::relations::Subst, h: &String| {
                            s.get(h).cloned().unwrap_or(Value::Unit)
                        };
                        let items: Vec<Value> = sols
                            .iter()
                            .map(|s| match holes.len() {
                                0 => Value::Unit,
                                1 => pick(s, &holes[0]),
                                _ => Value::Tuple(
                                    holes.iter().map(|h| pick(s, h)).collect::<Vec<_>>().into(),
                                ),
                            })
                            .collect();
                        Ok(Value::List(items.into()))
                    }
                    Rel::Query(q) => {
                        let sols = self.solutions(q, *span, env)?;
                        Ok(Value::Bool(!sols.is_empty()))
                    }
                }
            }
            Expr::ForQuery(q, body, span) => {
                let sols = self.solutions(q, *span, env)?;
                let holes = named_holes(q);
                for s in &sols {
                    let mut loop_env = env.clone();
                    for h in &holes {
                        if let Some(v) = s.get(h) {
                            loop_env = loop_env.extend(h.clone(), v.clone());
                        }
                    }
                    self.eval_expr(body, &loop_env)?;
                }
                Ok(Value::Unit)
            }

            // ---- M7: algebraic data types ----
            Expr::Ctor(name, args, span) => {
                use crate::interp::error::RuntimeError;
                // resolve the name first
                let arity = self.program.decls.values().find_map(|d| match d {
                    Decl::Type(_, vs) => {
                        vs.iter().find(|v| &v.name == name).map(|v| v.fields.len())
                    }
                    _ => None,
                });
                let Some(arity) = arity else {
                    return Err(RuntimeError::UnboundVariable {
                        name: name.clone(),
                        span: *span,
                    }
                    .into());
                };
                // then run the arguments, left to right
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval_expr(a, env)?);
                }
                // and count them last
                if vals.len() != arity {
                    return Err(RuntimeError::ArityMismatch {
                        expected: arity,
                        found: vals.len(),
                        span: *span,
                    }
                    .into());
                }
                Ok(Value::Ctor(name.clone(), vals.into()))
            }
            Expr::Match(scrut, arms, span) => {
                use crate::interp::error::RuntimeError;
                let v = self.eval_expr(scrut, env)?;
                for arm in arms {
                    let mut binds = Vec::new();
                    if !Self::match_pat(&arm.pat, &v, &mut binds) {
                        continue;
                    }
                    let mut arm_env = env.clone();
                    for (x, val) in binds {
                        arm_env = arm_env.extend(x, val);
                    }
                    if let Some(g) = &arm.guard {
                        match self.eval_expr(g, &arm_env)? {
                            Value::Bool(true) => {}
                            Value::Bool(false) => continue,
                            other => {
                                return Err(RuntimeError::TypeError {
                                    expected: crate::ast::Ty::bool(),
                                    found: crate::interp::value::type_of(&other),
                                    span: g.span(),
                                }
                                .into())
                            }
                        }
                    }
                    return self.eval_expr(&arm.body, &arm_env);
                }
                Err(RuntimeError::NonExhaustiveMatch { span: *span }.into())
            }
            Expr::Try(sub, span) => {
                let v = self.eval_expr(sub, env)?;
                match &v {
                    Value::Ctor(n, args) if (n == "Ok" || n == "Some") && args.len() == 1 => {
                        Ok(args[0].clone())
                    }
                    // an `Err` the checker recorded a `from` for is converted on the way out
                    Value::Ctor(n, args) if n == "Err" && args.len() == 1 => {
                        if let Some(from) = self.conversions.get(span).cloned() {
                            let converted =
                                self.run_method(&from, None, vec![args[0].clone()], env, *span)?;
                            return Err(Control::Return(Value::Ctor(
                                "Err".to_string(),
                                Rc::from(vec![converted]),
                            )));
                        }
                        Err(Control::Return(v.clone()))
                    }
                    Value::Ctor(n, _) if n == "Err" || n == "None" => {
                        Err(Control::Return(v.clone()))
                    }
                    other => Err(crate::interp::error::RuntimeError::TypeError {
                        expected: crate::ast::Ty::named("Option".to_string(), vec![]),
                        found: crate::interp::value::type_of(other),
                        span: *span,
                    }
                    .into()),
                }
            }

            // ---- M8: objects ----
            Expr::Struct(name, fields, span) => {
                use crate::interp::error::RuntimeError;
                // 1. a field named twice
                for (i, (f, _)) in fields.iter().enumerate() {
                    if fields[..i].iter().any(|(g, _)| g == f) {
                        return Err(RuntimeError::DuplicateField {
                            field: f.clone(),
                            span: *span,
                        }
                        .into());
                    }
                }
                // 2. the name must be a struct
                let Some(Decl::Struct(_, declared)) = self.program.decls.get(name) else {
                    return Err(RuntimeError::NotAStruct {
                        name: name.clone(),
                        span: *span,
                    }
                    .into());
                };
                let declared: Vec<Name> = declared.iter().map(|d| d.name.clone()).collect();
                // 3. a declared field left out
                if let Some(missing) = declared
                    .iter()
                    .find(|d| !fields.iter().any(|(f, _)| f == *d))
                {
                    return Err(RuntimeError::MissingField {
                        field: missing.clone(),
                        span: *span,
                    }
                    .into());
                }
                // 4. a field that is not declared
                if let Some((f, _)) = fields.iter().find(|(f, _)| !declared.contains(f)) {
                    return Err(RuntimeError::NoSuchField {
                        field: f.clone(),
                        span: *span,
                    }
                    .into());
                }
                // field expressions run in the order the literal writes them ...
                let mut vals: Vec<(Name, Value)> = Vec::with_capacity(fields.len());
                for (f, fe) in fields {
                    vals.push((f.clone(), self.eval_expr(fe, env)?));
                }
                // ... and are stored in declaration order
                let stored: Vec<(Name, Value)> = declared
                    .iter()
                    .filter_map(|d| vals.iter().find(|(f, _)| f == d).cloned())
                    .collect();
                Ok(Value::Struct(name.clone(), Rc::from(stored)))
            }
            Expr::Field(sub, f, span) => match self.eval_expr(sub, env)? {
                Value::Struct(_, fs) => match fs.iter().find(|(k, _)| k == f) {
                    Some((_, v)) => Ok(v.clone()),
                    None => Err(crate::interp::error::RuntimeError::NoSuchField {
                        field: f.clone(),
                        span: *span,
                    }
                    .into()),
                },
                _ => Err(crate::interp::error::RuntimeError::NoSuchField {
                    field: f.clone(),
                    span: *span,
                }
                .into()),
            },
            Expr::Method(recv, m, args, span) => {
                use crate::interp::error::RuntimeError;
                // a bare type name as the receiver stands for the type
                let recv_v = match &**recv {
                    Expr::Ctor(n, a, _) if a.is_empty() && self.is_type_name(n) => {
                        Value::Type(n.clone())
                    }
                    Expr::Var(n, _) if env.lookup(n).is_none() && self.is_type_name(n) => {
                        Value::Type(n.clone())
                    }
                    other => self.eval_expr(other, env)?,
                };
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval_expr(a, env)?);
                }
                // the checker's recorded choice, then the head's method, then a built-in
                let found = self.conversions.get(span).cloned().or_else(|| {
                    let key = self.head_key(&recv_v)?;
                    self.methods.get(&(key, m.clone())).cloned()
                });
                let is_type = matches!(recv_v, Value::Type(_));
                match found {
                    Some(meth) => {
                        if meth.has_self && is_type {
                            return Err(RuntimeError::NoReceiver {
                                method: m.clone(),
                                span: *span,
                            }
                            .into());
                        }
                        if !meth.has_self && !is_type {
                            return Err(RuntimeError::NotAMethod {
                                method: m.clone(),
                                ty: self.head_key(&recv_v).unwrap_or_default(),
                                span: *span,
                            }
                            .into());
                        }
                        if meth.params.len() != vals.len() {
                            return Err(RuntimeError::ArityMismatch {
                                expected: meth.params.len(),
                                found: vals.len(),
                                span: *span,
                            }
                            .into());
                        }
                        let receiver = if meth.has_self { Some(recv_v) } else { None };
                        self.run_method(&meth, receiver, vals, env, *span)
                    }
                    None => {
                        if let Value::Type(n) = &recv_v {
                            // a built-in method (`Int.cmp(..)`) called on the type name
                            let sample = match n.as_str() {
                                "Int" => Some(Value::Int(0)),
                                "Bool" => Some(Value::Bool(false)),
                                "String" => Some(Value::Str("".into())),
                                _ => None,
                            };
                            if sample.is_some_and(|s| {
                                crate::interp::prelude::builtin_method(&s, m).is_some()
                            }) {
                                return Err(RuntimeError::NoReceiver {
                                    method: m.clone(),
                                    span: *span,
                                }
                                .into());
                            }
                            return Err(RuntimeError::NoSuchMethod {
                                method: m.clone(),
                                span: *span,
                            }
                            .into());
                        }
                        match crate::interp::prelude::builtin_method(&recv_v, m) {
                            Some(id) => {
                                let mut all = vec![recv_v];
                                all.extend(vals);
                                self.eval_prelude(id, all, *span).map_err(Control::from)
                            }
                            None => Err(RuntimeError::NoSuchMethod {
                                method: m.clone(),
                                span: *span,
                            }
                            .into()),
                        }
                    }
                }
            }
        }
    }

    fn match_pat(p: &Pattern, v: &Value, out: &mut Vec<(Name, Value)>) -> bool {
        use crate::ast::Lit;
        match p {
            Pattern::Wild(_) => true,
            Pattern::Var(x, _) => {
                out.push((x.clone(), v.clone()));
                true
            }
            Pattern::Lit(l, _) => match (l, v) {
                (Lit::Int(a), Value::Int(b)) => a == b,
                (Lit::Bool(a), Value::Bool(b)) => a == b,
                (Lit::Str(a), Value::Str(b)) => a.as_str() == &**b,
                (Lit::Unit, Value::Unit) => true,
                _ => false,
            },
            Pattern::Ctor(name, ps, _) => match v {
                Value::Ctor(n, args) if n == name && args.len() == ps.len() => ps
                    .iter()
                    .zip(args.iter())
                    .all(|(p, a)| Self::match_pat(p, a, out)),
                _ => false,
            },
            Pattern::Tuple(ps, _) => match v {
                Value::Tuple(items) if items.len() == ps.len() => ps
                    .iter()
                    .zip(items.iter())
                    .all(|(p, a)| Self::match_pat(p, a, out)),
                _ => false,
            },
            Pattern::List(ps, rest, _) => {
                let Value::List(list) = v else { return false };
                let mut cur = list;
                for p in ps {
                    let Some((h, t)) = cur.uncons() else {
                        return false;
                    };
                    if !Self::match_pat(p, h, out) {
                        return false;
                    }
                    cur = t;
                }
                match rest {
                    Some(r) => {
                        // the tail is shared, not rebuilt
                        out.push((r.clone(), Value::List(cur.clone())));
                        true
                    }
                    None => cur.is_empty(),
                }
            }
            Pattern::Cons(h, t, _) => {
                let Value::List(list) = v else { return false };
                let Some((head, tail)) = list.uncons() else {
                    return false;
                };
                Self::match_pat(h, head, out) && Self::match_pat(t, &Value::List(tail.clone()), out)
            }
            Pattern::Struct(name, fields, _) => match v {
                Value::Struct(n, fs) if n == name => {
                    fields
                        .iter()
                        .all(|(f, p)| match fs.iter().find(|(k, _)| k == f) {
                            Some((_, fv)) => Self::match_pat(p, fv, out),
                            None => false,
                        })
                }
                _ => false,
            },
            Pattern::Or(a, b, _) => {
                let mark = out.len();
                if Self::match_pat(a, v, out) {
                    return true;
                }
                out.truncate(mark); // forget the failed left side's bindings
                Self::match_pat(b, v, out)
            }
        }
    }

    /// Whether `n` names a struct, a `type`, or a built-in type.
    fn is_type_name(&self, n: &str) -> bool {
        matches!(n, "Int" | "Bool" | "String")
            || matches!(
                self.program.decls.get(n),
                Some(Decl::Struct(..) | Decl::Type(..))
            )
    }

    /// Run an impl method: the scope starts at the root, with `self` bound when
    /// the method takes one and then each parameter; a `Return` is the call's value.
    fn run_method(
        &mut self,
        meth: &Method,
        recv: Option<Value>,
        args: Vec<Value>,
        env: &Env,
        span: Span,
    ) -> Result<Value, Control> {
        let mut call_env = env.root().clone();
        if let Some(r) = recv {
            call_env = call_env.extend("self".to_string(), r);
        }
        for (p, v) in meth.params.iter().zip(args) {
            call_env = call_env.extend(p.name.clone(), v);
        }
        self.enter_call(span)?;
        let result = self.eval_expr(&meth.body, &call_env);
        self.leave_call();
        match result {
            Err(Control::Return(v)) => Ok(v),
            other => other,
        }
    }
}

mod head {
    use crate::ast::Decl;
    use crate::interp::value::Value;
    use crate::interp::Interpreter;

    impl Interpreter {
        /// The key of `v`'s head in `self.methods`: a struct's name, the
        /// name a `Value::Type` carries, the type that declares a
        /// constructor, or a built-in head ("Int", "Bool", "String", "()",
        /// "[]"). A tuple, reference, closure, or relation has no head.
        pub fn head_key(&self, v: &Value) -> Option<String> {
            let key = match v {
                Value::Struct(n, _) | Value::Type(n) => n.clone(),
                Value::Ctor(c, _) => self.declaring_type(c)?,
                Value::Int(_) => "Int".to_string(),
                Value::Bool(_) => "Bool".to_string(),
                Value::Str(_) => "String".to_string(),
                Value::Unit => "()".to_string(),
                Value::List(_) => "[]".to_string(),
                _ => return None,
            };
            Some(key)
        }

        /// The name of the `type` declaration with a constructor `c`.
        fn declaring_type(&self, c: &str) -> Option<String> {
            let declares = |d: &Decl| match d {
                Decl::Type(_, vs) => vs.iter().any(|x| x.name == c),
                _ => false,
            };
            let (name, _) = self.program.decls.iter().find(|(_, d)| declares(d))?;
            Some(name.clone())
        }
    }
}
