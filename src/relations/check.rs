//! Static checks on rules — YOUR file.  \[student\]  (Milestones M6, M7)
//!
//! A rule body is a list of expressions (see [`Rule`]); the parser has not
//! sorted them into generators and filters, and it could not have. These
//! checks are run by `Interpreter::check` (from M6), after the program is
//! loaded and before `main` runs, and together make the engine in `engine.rs`
//! safe to run: after them, every generator names a relation over variables
//! and literals, every variable a filter or the head uses is bound by a
//! generator, and every filter is pure, so it can be evaluated any number of
//! times in any order.
//!
//! Each check is its own function, called once per rule by the provided
//! driver (`check_rules` in `relations/mod.rs`); [`check_guards`] is a
//! separate M7 check over the whole program. Everything else in this file —
//! how you compute the impure functions, the rule's scope, a witness path — is
//! yours to shape; the driver calls only the four functions below.
//!
//! To list a milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m6!' src
//! ```

use super::RuleError;
use crate::ast::{Decl, Expr, Name, Program, Rule, SrcId, Stmt, Term, TyKind, UnOp};
use helpers::{bound_names, free_vars, subexprs};
use std::collections::{HashMap, HashSet};

fn is_native(name: &str) -> bool {
    crate::interp::prelude::native_names().any(|n| n == name)
}

const IMPURE_NATIVES: &[&str] = &[
    "print",
    "println",
    "to_string",
    "read_int",
    "read_bool",
    "read_line",
    "read_int_opt",
    "read_bool_opt",
    "read_line_opt",
];

fn callback_pos(name: &str) -> Option<usize> {
    match name {
        "map" | "filter" => Some(1),
        "fold" => Some(2),
        _ => None,
    }
}

/// Which conjuncts of `rule` are generators: a call whose callee names a
/// relation declared in `program`. Everything else is a filter. A generator's
/// arguments must be variables or literals (`ArgumentNotATerm`), and its
/// count must match the relation's declared arity (`Arity`); the head must
/// name a declared relation of the right arity too.
pub fn check_generators(program: &Program, rule: &Rule) -> Result<Vec<bool>, RuleError> {
    let head = &rule.head;
    match program.decls.get(&head.name) {
        Some(Decl::Relation(tys)) => {
            if tys.len() != head.terms.len() {
                return Err(RuleError::Arity {
                    name: head.name.clone(),
                    expected: tys.len(),
                    found: head.terms.len(),
                    span: head.span,
                });
            }
        }
        _ => {
            return Err(RuleError::NotARelation {
                name: head.name.clone(),
                span: head.span,
            })
        }
    }
    let mut kinds = Vec::with_capacity(rule.body.len());
    for conj in &rule.body {
        let Expr::Call(callee, args, span) = conj else {
            kinds.push(false);
            continue;
        };
        let Expr::Var(name, _) = &**callee else {
            kinds.push(false);
            continue;
        };
        match program.decls.get(name) {
            Some(Decl::Relation(tys)) => {
                for a in args {
                    if !matches!(a, Expr::Var(..) | Expr::Lit(..)) {
                        return Err(RuleError::ArgumentNotATerm { span: a.span() });
                    }
                }
                if args.len() != tys.len() {
                    return Err(RuleError::Arity {
                        name: name.clone(),
                        expected: tys.len(),
                        found: args.len(),
                        span: *span,
                    });
                }
                kinds.push(true);
            }
            Some(_) => kinds.push(false),
            None if is_native(name) => kinds.push(false),
            None => {
                return Err(RuleError::NotARelation {
                    name: name.clone(),
                    span: *span,
                })
            }
        }
    }
    Ok(kinds)
}

fn generator_vars(rule: &Rule, generators: &[bool]) -> HashSet<Name> {
    let mut bound = HashSet::new();
    for (conj, &g) in rule.body.iter().zip(generators) {
        if let (true, Expr::Call(_, args, _)) = (g, conj) {
            for a in args {
                if let Expr::Var(x, _) = a {
                    bound.insert(x.clone());
                }
            }
        }
    }
    bound
}

/// Range restriction: every variable in the head, and every variable a
/// filter reads, is bound by some generator of the same rule — or names a
/// top-level definition (a global constant or a function), which every
/// definition may refer to. A generator-bound variable shadows a top-level
/// name; a variable bound by neither is `Unbound`. `generators` is
/// `check_generators`'s answer for this rule.
pub fn check_range_restriction(
    program: &Program,
    rule: &Rule,
    generators: &[bool],
) -> Result<(), RuleError> {
    let bound = generator_vars(rule, generators);
    let known = |x: &Name| bound.contains(x) || program.decls.contains_key(x) || is_native(x);
    for t in &rule.head.terms {
        if let Term::Var(x) = t {
            if !known(x) {
                return Err(RuleError::Unbound {
                    var: x.clone(),
                    span: rule.head.span,
                });
            }
        }
    }
    for (conj, &g) in rule.body.iter().zip(generators) {
        if g {
            continue;
        }
        for x in free_vars(conj) {
            if !known(&x) {
                return Err(RuleError::Unbound {
                    var: x,
                    span: conj.span(),
                });
            }
        }
    }
    Ok(())
}

struct Purity<'a> {
    program: &'a Program,
    /// impure function -> the chain of calls from its body to the effect
    impure: HashMap<Name, Vec<Name>>,
}

impl Purity<'_> {
    /// The first effect `e` reaches: the chain of names to it, empty when the
    /// effect is a form of `e` itself. `None` means pure.
    fn scan(&self, e: &Expr, locals: &HashSet<Name>) -> Option<Vec<Name>> {
        match e {
            Expr::Unary(UnOp::Ref | UnOp::Deref, ..)
            | Expr::Assign(..)
            | Expr::While(..)
            | Expr::For(..)
            | Expr::ForQuery(..)
            | Expr::Relation(..) => return Some(vec![]),
            Expr::Lambda(params, body, _) => {
                let mut l = locals.clone();
                l.extend(params.iter().map(|p| p.name.clone()));
                return self.scan(body, &l);
            }
            Expr::Block(stmts, tail, _) => {
                let mut l = locals.clone();
                for s in stmts {
                    match s {
                        Stmt::Let(x, _, rhs, _) => {
                            if let Some(w) = self.scan(rhs, &l) {
                                return Some(w);
                            }
                            l.insert(x.clone());
                        }
                        Stmt::Expr(e1) => {
                            if let Some(w) = self.scan(e1, &l) {
                                return Some(w);
                            }
                        }
                    }
                }
                return tail.as_ref().and_then(|t| self.scan(t, &l));
            }
            Expr::Match(scrut, arms, _) => {
                if let Some(w) = self.scan(scrut, locals) {
                    return Some(w);
                }
                for arm in arms {
                    let mut l = locals.clone();
                    l.extend(arm.pat.binders());
                    if let Some(g) = &arm.guard {
                        if let Some(w) = self.scan(g, &l) {
                            return Some(w);
                        }
                    }
                    if let Some(w) = self.scan(&arm.body, &l) {
                        return Some(w);
                    }
                }
                return None;
            }
            Expr::Call(callee, args, _) => {
                match &**callee {
                    Expr::Var(name, _) => {
                        if let Some(w) = self.call_witness(name, args, locals) {
                            return Some(w);
                        }
                    }
                    // an applied expression cannot be followed
                    _ => return Some(vec![]),
                }
                return args.iter().find_map(|a| self.scan(a, locals));
            }
            _ => {}
        }
        subexprs(e).into_iter().find_map(|c| self.scan(c, locals))
    }

    fn call_witness(
        &self,
        name: &Name,
        args: &[Expr],
        locals: &HashSet<Name>,
    ) -> Option<Vec<Name>> {
        if locals.contains(name) {
            return Some(vec![name.clone()]);
        }
        match self.program.decls.get(name) {
            Some(Decl::Fn(..)) => {
                if let Some(eff) = self.impure.get(name) {
                    let mut w = vec![name.clone()];
                    w.extend(eff.iter().cloned());
                    return Some(w);
                }
            }
            // a relation read, or a global closure we cannot analyse
            Some(_) => return Some(vec![name.clone()]),
            None => {
                if IMPURE_NATIVES.contains(&name.as_str()) || !is_native(name) {
                    return Some(vec![name.clone()]);
                }
            }
        }
        if let Some(Expr::Var(f, _)) = callback_pos(name).and_then(|i| args.get(i)) {
            return self.callback_witness(f, locals);
        }
        None
    }

    fn callback_witness(&self, f: &Name, locals: &HashSet<Name>) -> Option<Vec<Name>> {
        if locals.contains(f) {
            return Some(vec![f.clone()]);
        }
        match self.program.decls.get(f) {
            Some(Decl::Fn(..)) => self.impure.get(f).map(|eff| {
                let mut w = vec![f.clone()];
                w.extend(eff.iter().cloned());
                w
            }),
            Some(_) => Some(vec![f.clone()]),
            None if IMPURE_NATIVES.contains(&f.as_str()) => Some(vec![f.clone()]),
            None => None,
        }
    }
}

fn impure_functions(program: &Program) -> HashMap<Name, Vec<Name>> {
    let mut p = Purity {
        program,
        impure: HashMap::new(),
    };
    let mut names: Vec<&Name> = program
        .decls
        .iter()
        .filter(|(_, d)| matches!(d, Decl::Fn(..)))
        .map(|(n, _)| n)
        .collect();
    names.sort();
    loop {
        let mut changed = false;
        for n in &names {
            if p.impure.contains_key(*n) {
                continue;
            }
            if let Some(Decl::Fn(_, params, _, body)) = program.decls.get(*n) {
                let locals: HashSet<Name> = params.iter().map(|q| q.name.clone()).collect();
                if let Some(w) = p.scan(body, &locals) {
                    p.impure.insert((*n).clone(), w);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    p.impure
}

fn vars_in(e: &Expr, out: &mut Vec<Name>) {
    if let Expr::Var(x, _) = e {
        out.push(x.clone());
    }
    for c in subexprs(e) {
        vars_in(c, out);
    }
}

fn callees(program: &Program, e: &Expr, skip: &HashSet<Name>) -> Vec<Name> {
    let mut vs = Vec::new();
    vars_in(e, &mut vs);
    let bound = bound_names(e);
    vs.into_iter()
        .filter(|x| !bound.contains(x) && !skip.contains(x))
        .filter(|x| matches!(program.decls.get(x), Some(Decl::Fn(..))))
        .collect()
}

fn param_set(params: &[crate::ast::Param]) -> HashSet<Name> {
    params.iter().map(|p| p.name.clone()).collect()
}

/// Every function reachable from `start` through the call graph.
fn reachable(program: &Program, start: Vec<Name>) -> Vec<Name> {
    let mut seen: Vec<Name> = Vec::new();
    let mut queue = std::collections::VecDeque::from(start);
    while let Some(f) = queue.pop_front() {
        if seen.contains(&f) {
            continue;
        }
        seen.push(f.clone());
        if let Some(Decl::Fn(_, params, _, body)) = program.decls.get(&f) {
            queue.extend(callees(program, body, &param_set(params)));
        }
    }
    seen
}

fn is_recursive(program: &Program, f: &Name) -> bool {
    let Some(Decl::Fn(_, params, _, body)) = program.decls.get(f) else {
        return false;
    };
    reachable(program, callees(program, body, &param_set(params))).contains(f)
}

fn in_prelude(program: &Program, f: &Name) -> bool {
    program.spans.get(f).is_some_and(|s| s.src == SrcId(0))
}

/// A filter must be pure (reference, "Purity and effects"): a deterministic
/// function of the variables the generators bound. The never-pure forms are
/// `ref` / `deref` / `:=`, `add` / `clear`, every query (`solutions q`, a
/// bare `q`, `for q`), `while` / `for`, and the impure builtins (`print`,
/// `read_*`); a call is pure only if it names a function known pure or a pure
/// native, so a call through a parameter, a local, a global, or a computed
/// closure is impure — a locally bound name is a local wherever it appears,
/// whatever function shares its name; a method call reaches one head's
/// method when the declarations settle the receiver (`self`, a parameter, a
/// literal, a type or struct name, a generator variable, or a field chain
/// from one) and every impl's method otherwise, and a method with no impl
/// behind it is a built-in conformance, pure; the function handed to
/// `map`/`filter`/`fold` must be a named function, a pure native, or a
/// lambda, for the same reason; `e?` is pure when every
/// `impl From`'s `from` is (it is a `match` and a `return`, and `return` is
/// control, not an effect). A
/// function is pure when its body is, and the set of pure functions is the
/// **greatest** fixpoint: assume every function pure, strike out each whose
/// body contains a never-pure form or calls a struck-out function, repeat
/// until nothing changes. (Equivalently: the impure set is the least fixpoint
/// of "reaches an effect".) Two further conditions make a filter total, which
/// the fixpoint engine needs: the pure call graph is **acyclic** (no self- or
/// mutual recursion among filter-reachable functions), and no such function
/// takes a function-typed parameter. A rejected filter reports the chain of
/// calls from the filter to the effect it reaches (`Impure { witness }`).
/// `generators` is `check_generators`'s answer for this rule.
pub fn check_pure(program: &Program, rule: &Rule, generators: &[bool]) -> Result<(), RuleError> {
    let rule_vars = generator_vars(rule, generators);
    let purity = Purity {
        program,
        impure: impure_functions(program),
    };
    for (conj, &g) in rule.body.iter().zip(generators) {
        if g {
            continue;
        }
        let span = conj.span();
        let reach = reachable(program, callees(program, conj, &rule_vars));
        // 1. HigherOrder
        for f in reach.iter().filter(|f| !in_prelude(program, f)) {
            if let Some(Decl::Fn(_, params, _, _)) = program.decls.get(f) {
                if params.iter().any(|p| matches!(p.ty.kind, TyKind::Fn(..))) {
                    return Err(RuleError::HigherOrder {
                        name: f.clone(),
                        span,
                    });
                }
            }
        }
        // 2. Impure
        if let Some(witness) = purity.scan(conj, &rule_vars) {
            return Err(RuleError::Impure { span, witness });
        }
        // 3. Recursive
        for f in reach.iter().filter(|f| !in_prelude(program, f)) {
            if is_recursive(program, f) {
                return Err(RuleError::Recursive {
                    name: f.clone(),
                    span,
                });
            }
        }
    }
    Ok(())
}

fn check_one_guard(
    program: &Program,
    purity: &Purity,
    g: &Expr,
    locals: &HashSet<Name>,
) -> Result<(), RuleError> {
    let span = g.span();
    // a function with a function-typed parameter cannot be followed
    let reach = reachable(program, callees(program, g, locals));
    for f in reach.iter().filter(|f| !in_prelude(program, f)) {
        if let Some(Decl::Fn(_, params, _, _)) = program.decls.get(f) {
            if params.iter().any(|p| matches!(p.ty.kind, TyKind::Fn(..))) {
                return Err(RuleError::HigherOrder {
                    name: f.clone(),
                    span,
                });
            }
        }
    }
    match purity.scan(g, locals) {
        Some(witness) => Err(RuleError::ImpureGuard { span, witness }),
        None => Ok(()),
    }
}

/// Walk `e` in source order, checking every match guard it contains.
fn walk_guards(
    program: &Program,
    purity: &Purity,
    e: &Expr,
    locals: &HashSet<Name>,
) -> Result<(), RuleError> {
    match e {
        Expr::Match(scrut, arms, _) => {
            walk_guards(program, purity, scrut, locals)?;
            for arm in arms {
                let mut l = locals.clone();
                l.extend(arm.pat.binders());
                if let Some(g) = &arm.guard {
                    check_one_guard(program, purity, g, &l)?;
                    walk_guards(program, purity, g, &l)?;
                }
                walk_guards(program, purity, &arm.body, &l)?;
            }
            Ok(())
        }
        Expr::Block(stmts, tail, _) => {
            let mut l = locals.clone();
            for s in stmts {
                match s {
                    Stmt::Let(x, _, rhs, _) => {
                        walk_guards(program, purity, rhs, &l)?;
                        l.insert(x.clone());
                    }
                    Stmt::Expr(e1) => walk_guards(program, purity, e1, &l)?,
                }
            }
            match tail {
                Some(t) => walk_guards(program, purity, t, &l),
                None => Ok(()),
            }
        }
        Expr::Lambda(params, body, _) => {
            let mut l = locals.clone();
            l.extend(params.iter().map(|p| p.name.clone()));
            walk_guards(program, purity, body, &l)
        }
        Expr::For(x, iter, body, _) => {
            walk_guards(program, purity, iter, locals)?;
            let mut l = locals.clone();
            l.insert(x.clone());
            walk_guards(program, purity, body, &l)
        }
        Expr::ForQuery(q, body, _) => {
            for a in helpers::query_exprs(q) {
                walk_guards(program, purity, a, locals)?;
            }
            let mut l = locals.clone();
            for a in &q.args {
                if let crate::ast::QArg::Hole(Some(x)) = a {
                    l.insert(x.clone());
                }
            }
            walk_guards(program, purity, body, &l)
        }
        _ => {
            for c in subexprs(e) {
                walk_guards(program, purity, c, locals)?;
            }
            Ok(())
        }
    }
}
/// Every `match` guard in the program must be pure (M7): a guard is a test
/// the matcher runs while choosing an arm, and an effect there would make the
/// choice depend on how many arms were tried. The same purity judgment as a
/// rule filter's, including that no function it reaches takes a function-typed
/// parameter (the analysis cannot follow one); recursion is allowed, since a
/// guard runs once per arm and need not be total. Reports
/// `ImpureGuard { witness }`.
pub fn check_guards(program: &Program) -> Result<(), RuleError> {
    let purity = Purity {
        program,
        impure: impure_functions(program),
    };
    // every body in the program, in source order (a HashMap's order is not the file's)
    let mut items: Vec<(crate::ast::Span, &Expr, HashSet<Name>)> = Vec::new();
    for (name, decl) in &program.decls {
        let Some(span) = program.spans.get(name).copied() else {
            continue;
        };
        if span.src == SrcId(0) {
            continue; // the prelude is trusted
        }
        match decl {
            Decl::Fn(_, params, _, body) => items.push((span, body, param_set(params))),
            Decl::Global(_, init) => items.push((span, init, HashSet::new())),
            _ => {}
        }
    }
    for imp in &program.impls {
        if imp.span.src == SrcId(0) {
            continue;
        }
        for m in &imp.methods {
            let mut locals = param_set(&m.params);
            locals.insert("self".to_string());
            items.push((m.span, &m.body, locals));
        }
    }
    for rule in &program.rules {
        if rule.span.src == SrcId(0) {
            continue;
        }
        for conj in &rule.body {
            items.push((rule.span, conj, HashSet::new()));
        }
    }
    items.sort_by_key(|(s, _, _)| (s.src.0, s.start));
    for (_, body, locals) in items {
        walk_guards(program, &purity, body, &locals)?;
    }
    Ok(())
}

/// Provided helpers (Milestone M6): walks over expressions that no rule
/// describes. Paste this module at the end of the file, unchanged.
pub mod helpers {
    use crate::ast::{Expr, Name, QArg, Query, Rel, Stmt};
    use std::collections::HashSet;

    /// The immediate subexpressions of `e`, in source order. A query
    /// contributes its bound arguments, never its holes.
    pub fn subexprs(e: &Expr) -> Vec<&Expr> {
        let mut cs: Vec<&Expr> = Vec::new();
        match e {
            Expr::Lit(..) | Expr::Var(..) => {}
            Expr::Unary(_, e1, _)
            | Expr::Field(e1, _, _)
            | Expr::Proj(e1, _, _)
            | Expr::Return(e1, _)
            | Expr::Try(e1, _)
            | Expr::Lambda(_, e1, _) => cs.push(e1),
            Expr::Binary(_, l, r, _) | Expr::Assign(l, r, _) => {
                cs.push(l);
                cs.push(r);
            }
            Expr::If(c, t, els, _) => {
                cs.push(c);
                cs.push(t);
                if let Some(e1) = els {
                    cs.push(e1);
                }
            }
            Expr::While(c, b, _) | Expr::For(_, c, b, _) => {
                cs.push(c);
                cs.push(b);
            }
            Expr::Call(f, args, _) | Expr::Method(f, _, args, _) => {
                cs.push(f);
                cs.extend(args.iter());
            }
            Expr::Tuple(es, _) | Expr::List(es, _) | Expr::Ctor(_, es, _) => {
                cs.extend(es.iter());
            }
            Expr::Struct(_, fields, _) => cs.extend(fields.iter().map(|(_, e)| e)),
            Expr::Match(scrut, arms, _) => {
                cs.push(scrut);
                for a in arms {
                    if let Some(g) = &a.guard {
                        cs.push(g);
                    }
                    cs.push(&a.body);
                }
            }
            Expr::Block(stmts, tail, _) => {
                for s in stmts {
                    match s {
                        Stmt::Let(_, _, e1, _) | Stmt::Expr(e1) => cs.push(e1),
                    }
                }
                if let Some(t) = tail {
                    cs.push(t);
                }
            }
            Expr::ForQuery(q, b, _) => {
                cs.extend(query_exprs(q));
                cs.push(b);
            }
            Expr::Relation(rel, _) => match rel {
                Rel::Add(q) | Rel::Solutions(q) | Rel::Query(q) => {
                    cs.extend(query_exprs(q));
                }
                Rel::Clear(_) => {}
            },
        }
        cs
    }

    /// The bound arguments of a query: every argument that is not a hole.
    pub fn query_exprs(q: &Query) -> impl Iterator<Item = &Expr> {
        q.args.iter().filter_map(|a| match a {
            QArg::Expr(e) => Some(e),
            QArg::Hole(_) => None,
        })
    }

    /// The names `e` reads and does not bind itself, each once, in order of
    /// first appearance: every variable in value position, minus those bound
    /// within `e` (a `let` over the rest of its block, a lambda's parameters,
    /// a `for` variable, a relational `for`'s named holes, a pattern's
    /// names). A direct call's callee, `f` in `f(x)`, is not counted; its
    /// arguments are.
    pub fn free_vars(e: &Expr) -> Vec<Name> {
        let mut out = Vec::new();
        free_vars_into(e, &HashSet::new(), &mut out);
        out
    }

    fn free_vars_into(e: &Expr, bound: &HashSet<Name>, out: &mut Vec<Name>) {
        match e {
            Expr::Var(x, _) => {
                if !bound.contains(x) && !out.contains(x) {
                    out.push(x.clone());
                }
            }
            Expr::Call(callee, args, _) => {
                if !matches!(&**callee, Expr::Var(..)) {
                    free_vars_into(callee, bound, out);
                }
                for a in args {
                    free_vars_into(a, bound, out);
                }
            }
            Expr::Lambda(params, body, _) => {
                let mut inner = bound.clone();
                inner.extend(params.iter().map(|p| p.name.clone()));
                free_vars_into(body, &inner, out);
            }
            Expr::Block(stmts, tail, _) => {
                let mut inner = bound.clone();
                for s in stmts {
                    match s {
                        Stmt::Let(x, _, rhs, _) => {
                            free_vars_into(rhs, &inner, out);
                            inner.insert(x.clone());
                        }
                        Stmt::Expr(e1) => free_vars_into(e1, &inner, out),
                    }
                }
                if let Some(t) = tail {
                    free_vars_into(t, &inner, out);
                }
            }
            Expr::For(x, iter, body, _) => {
                free_vars_into(iter, bound, out);
                let mut inner = bound.clone();
                inner.insert(x.clone());
                free_vars_into(body, &inner, out);
            }
            Expr::Match(scrut, arms, _) => {
                free_vars_into(scrut, bound, out);
                for arm in arms {
                    let mut inner = bound.clone();
                    inner.extend(arm.pat.binders());
                    if let Some(g) = &arm.guard {
                        free_vars_into(g, &inner, out);
                    }
                    free_vars_into(&arm.body, &inner, out);
                }
            }
            Expr::ForQuery(q, body, _) => {
                let mut inner = bound.clone();
                for a in &q.args {
                    match a {
                        QArg::Expr(e1) => free_vars_into(e1, bound, out),
                        QArg::Hole(Some(x)) => {
                            inner.insert(x.clone());
                        }
                        QArg::Hole(None) => {}
                    }
                }
                free_vars_into(body, &inner, out);
            }
            _ => {
                for c in subexprs(e) {
                    free_vars_into(c, bound, out);
                }
            }
        }
    }

    /// Every name bound anywhere within `e`: `let` names, lambda
    /// parameters, `for` variables, a relational `for`'s named holes, and
    /// the names a `match` arm's pattern binds.
    pub fn bound_names(e: &Expr) -> HashSet<Name> {
        let mut out = HashSet::new();
        bound_names_into(e, &mut out);
        out
    }

    fn bound_names_into(e: &Expr, out: &mut HashSet<Name>) {
        match e {
            Expr::Block(stmts, _, _) => {
                for s in stmts {
                    if let Stmt::Let(x, ..) = s {
                        out.insert(x.clone());
                    }
                }
            }
            Expr::Lambda(params, _, _) => {
                out.extend(params.iter().map(|p| p.name.clone()));
            }
            Expr::Match(_, arms, _) => {
                for arm in arms {
                    out.extend(arm.pat.binders());
                }
            }
            Expr::For(x, ..) => {
                out.insert(x.clone());
            }
            Expr::ForQuery(q, ..) => {
                for a in &q.args {
                    if let QArg::Hole(Some(x)) = a {
                        out.insert(x.clone());
                    }
                }
            }
            _ => {}
        }
        for c in subexprs(e) {
            bound_names_into(c, out);
        }
    }
}
