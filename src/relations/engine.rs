//! The relations engine — YOUR file.  \[student\]  (Milestone M6)
//!
//! Answers a query by computing the **least fixpoint** of the program's rules
//! over the base facts and the dynamic facts in `self.db`, then matching the
//! query against the result. This is the evaluation the reference's
//! `E-Query` / `E-Solutions` / `E-ForQuery` rules describe; the `Relation`
//! and `ForQuery` arms of `eval_expr` — and the `Call` arm, for a relation
//! applied in call syntax — call [`Interpreter::solutions`] and read off the
//! substitutions.
//!
//! The pieces you build it from: [`Subst::unify`] to match a generator
//! against a fact, `self.eval_expr` (in an environment built from
//! the current substitution) to evaluate a filter, [`RelationDb`] for the
//! dynamic facts, and `self.program().rules` for the rules and the bodiless
//! base facts. The simplest correct shape is the **naive** loop: fire every
//! rule against all the facts derived so far, add what is new, stop when a
//! round adds nothing; `RelationDb::add` reports whether a tuple was new. A
//! semi-naive refinement — each round joining so that at least one generator
//! reads only the facts the previous round added — derives the same facts and
//! is not required; the naive loop passes the same tests.
//!
//! To list this milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m6!' src
//! ```
//!
//! [`RelationDb`]: super::RelationDb

#![allow(clippy::mutable_key_type)]

use super::{Subst, Term, Tuple};
use crate::ast::{Decl, Expr, Lit, Name, Program, QArg, Query, Rule, Span, Term as RuleTerm, Ty};
use crate::interp::value::compare;
use crate::interp::{type_of, Control, Env, Interpreter, RuntimeError, Value};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

fn lit_value(l: &Lit) -> Value {
    match l {
        Lit::Int(i) => Value::Int(*i),
        Lit::Bool(b) => Value::Bool(*b),
        Lit::Str(s) => Value::Str(Rc::from(s.as_str())),
        Lit::Unit => Value::Unit,
    }
}

/// The named holes of a query, in order of first appearance.
pub(crate) fn named_holes(q: &Query) -> Vec<Name> {
    let mut holes: Vec<Name> = Vec::new();
    for a in &q.args {
        if let QArg::Hole(Some(x)) = a {
            if !holes.contains(x) {
                holes.push(x.clone());
            }
        }
    }
    holes
}

/// A conjunct is a generator when it is a call whose callee names a relation.
fn generator_of<'a>(program: &Program, e: &'a Expr) -> Option<(&'a Name, &'a [Expr])> {
    if let Expr::Call(callee, args, _) = e {
        if let Expr::Var(name, _) = &**callee {
            if matches!(program.decls.get(name), Some(Decl::Relation(_))) {
                return Some((name, args));
            }
        }
    }
    None
}

impl Interpreter {
    /// `name` must resolve, through `env`, to a declared relation.
    pub(crate) fn relation_arity(
        &self,
        name: &Name,
        span: Span,
        env: &Env,
    ) -> Result<usize, Control> {
        match (env.lookup(name), self.program.decls.get(name)) {
            (Some(Value::Relation(_)), Some(Decl::Relation(tys))) => Ok(tys.len()),
            _ => Err(RuntimeError::NotARelation {
                name: name.clone(),
                span,
            }
            .into()),
        }
    }

    pub fn solutions(&mut self, q: &Query, span: Span, env: &Env) -> Result<Vec<Subst>, Control> {
        if self.materializing {
            return Err(RuntimeError::QueryInFilter { span }.into());
        }
        let arity = self.relation_arity(&q.name, span, env)?;

        // Arguments run once, left to right. Each anonymous hole gets its own
        // variable name, `?0`, `?1`, ..., which no identifier can spell.
        let mut terms: Vec<Term> = Vec::with_capacity(q.args.len());
        for (i, a) in q.args.iter().enumerate() {
            match a {
                QArg::Expr(e) => terms.push(Term::Val(self.eval_expr(e, env)?)),
                QArg::Hole(Some(x)) => terms.push(Term::Var(x.clone())),
                QArg::Hole(None) => terms.push(Term::Var(format!("?{i}"))),
            }
        }
        if terms.len() != arity {
            return Err(RuntimeError::ArityMismatch {
                expected: arity,
                found: terms.len(),
                span,
            }
            .into());
        }
        let holes = named_holes(q);

        // The closure of the current facts, computed once and remembered.
        if self.db.derived().is_none() {
            self.materializing = true;
            let r = self.fixpoint(env); // no `?` before the reset
            self.materializing = false;
            let closure = r?;
            self.db.set_derived(closure);
        }
        let rows: &[Tuple] = self
            .db
            .derived()
            .and_then(|d| d.get(&q.name))
            .map(|v| v.as_slice())
            .unwrap_or(&[]);

        // Match, cut to the named holes, dedupe, sort.
        let base = Subst::new();
        let mut seen: HashSet<Vec<Value>> = HashSet::new();
        let mut keys: Vec<Vec<Value>> = Vec::new();
        for fact in rows {
            if let Some(s) = base.unify(&terms, fact) {
                let key: Vec<Value> = holes.iter().filter_map(|h| s.get(h).cloned()).collect();
                if seen.insert(key.clone()) {
                    keys.push(key);
                }
            }
        }
        keys.sort_by(|a, b| {
            for (x, y) in a.iter().zip(b) {
                let o = compare(x, y);
                if o != Ordering::Equal {
                    return o;
                }
            }
            Ordering::Equal
        });
        Ok(keys
            .into_iter()
            .map(|key| {
                let mut s = Subst::new();
                for (h, v) in holes.iter().zip(key) {
                    s.bind(h.clone(), v);
                }
                s
            })
            .collect())
    }

    /// Least fixpoint of the rules over the base facts and the dynamic facts,
    /// semi-naive: each round, one generator reads only last round's new facts.
    fn fixpoint(&mut self, env: &Env) -> Result<HashMap<Name, Vec<Tuple>>, Control> {
        let rules: Vec<Rule> = self.program.rules.clone();
        let root = env.root();
        let mut facts: HashMap<Name, Vec<Tuple>> = HashMap::new();
        let mut seen: HashSet<(Name, Tuple)> = HashSet::new();

        let names: Vec<String> = self.db.relations().map(String::from).collect();
        for n in &names {
            for t in self.db.facts(n) {
                if seen.insert((n.clone(), t.clone())) {
                    facts.entry(n.clone()).or_default().push(t.clone());
                }
            }
        }
        for rule in rules.iter().filter(|r| r.body.is_empty()) {
            let mut tuple: Tuple = Vec::new();
            let mut ground = true;
            for t in &rule.head.terms {
                match t {
                    RuleTerm::Lit(l) => tuple.push(lit_value(l)),
                    RuleTerm::Var(_) => {
                        ground = false;
                        break;
                    }
                }
            }
            if ground && seen.insert((rule.head.name.clone(), tuple.clone())) {
                facts.entry(rule.head.name.clone()).or_default().push(tuple);
            }
        }

        let mut delta = facts.clone();
        let mut first = true;
        loop {
            let mut next: HashMap<Name, Vec<Tuple>> = HashMap::new();
            for rule in rules.iter().filter(|r| !r.body.is_empty()) {
                let gens = rule
                    .body
                    .iter()
                    .filter(|c| generator_of(&self.program, c).is_some())
                    .count();
                let mut derived: Vec<Tuple> = Vec::new();
                if gens == 0 {
                    if first {
                        derived.extend(self.fire(rule, None, &facts, &delta, &root)?);
                    }
                } else {
                    for k in 0..gens {
                        derived.extend(self.fire(rule, Some(k), &facts, &delta, &root)?);
                    }
                }
                for t in derived {
                    if seen.insert((rule.head.name.clone(), t.clone())) {
                        facts
                            .entry(rule.head.name.clone())
                            .or_default()
                            .push(t.clone());
                        next.entry(rule.head.name.clone()).or_default().push(t);
                    }
                }
            }
            first = false;
            if next.is_empty() {
                break;
            }
            delta = next;
        }
        Ok(facts)
    }

    /// Fire one rule: join the generators left to right (the `delta_at`-th
    /// reads only `delta`), then apply the filters, then build head tuples.
    fn fire(
        &mut self,
        rule: &Rule,
        delta_at: Option<usize>,
        facts: &HashMap<Name, Vec<Tuple>>,
        delta: &HashMap<Name, Vec<Tuple>>,
        root: &Env,
    ) -> Result<Vec<Tuple>, Control> {
        let mut substs = vec![Subst::new()];
        let mut filters: Vec<&Expr> = Vec::new();
        let mut k = 0;
        for conj in &rule.body {
            match generator_of(&self.program, conj) {
                Some((rel, args)) => {
                    let pattern: Option<Vec<Term>> = args
                        .iter()
                        .map(|a| match a {
                            Expr::Var(x, _) => Some(Term::Var(x.clone())),
                            Expr::Lit(l, _) => Some(Term::Val(lit_value(l))),
                            _ => None,
                        })
                        .collect();
                    let Some(pattern) = pattern else {
                        return Ok(Vec::new());
                    };
                    let source = if delta_at == Some(k) { delta } else { facts };
                    let rows: &[Tuple] = source.get(rel).map(|v| v.as_slice()).unwrap_or(&[]);
                    let mut next = Vec::new();
                    for s in &substs {
                        for row in rows {
                            if let Some(s2) = s.unify(&pattern, row) {
                                next.push(s2);
                            }
                        }
                    }
                    substs = next;
                    k += 1;
                }
                None => filters.push(conj),
            }
        }
        for f in filters {
            let mut kept = Vec::new();
            for s in substs {
                let mut fenv = root.clone();
                for (x, v) in s.iter() {
                    fenv = fenv.extend(x.clone(), v.clone());
                }
                match self.eval_expr(f, &fenv) {
                    Ok(Value::Bool(true)) => kept.push(s),
                    Ok(Value::Bool(false)) => {}
                    Ok(other) => {
                        return Err(RuntimeError::TypeError {
                            expected: Ty::bool(),
                            found: type_of(&other),
                            span: f.span(),
                        }
                        .into())
                    }
                    Err(Control::Return(_)) => {
                        return Err(RuntimeError::ReturnOutsideFunction { span: f.span() }.into())
                    }
                    Err(e) => return Err(e),
                }
            }
            substs = kept;
        }
        let mut out = Vec::new();
        'subst: for s in &substs {
            let mut tuple: Tuple = Vec::new();
            for t in &rule.head.terms {
                match t {
                    RuleTerm::Lit(l) => tuple.push(lit_value(l)),
                    RuleTerm::Var(x) => match s.get(x) {
                        Some(v) => tuple.push(v.clone()),
                        None => continue 'subst,
                    },
                }
            }
            out.push(tuple);
        }
        Ok(out)
    }
}
