//! Matching terms against facts — YOUR file.  \[student\]  (Milestone M6)
//!
//! The one operation the relations engine repeats: does this atom's argument
//! list match this fact, given what the variables are already bound to? It is
//! unification with one side ground, so there is no occurs check to fear —
//! the same algorithm shape as the type checker's [`Checker::unify`], over a
//! different signature: values and named variables instead of types and
//! inference variables.
//!
//! To list this milestone's holes:
//!
//! ```text
//! grep -rn 'todo_m6!' src
//! ```
//!
//! [`Checker::unify`]: crate::types::Checker::unify

use super::{Subst, Term};
use crate::interp::Value;

impl Subst {
    pub fn unify(&self, pattern: &[Term], fact: &[Value]) -> Option<Subst> {
        if pattern.len() != fact.len() {
            return None;
        }
        let mut s = self.clone();
        for (t, v) in pattern.iter().zip(fact) {
            match t {
                Term::Val(c) => {
                    if c != v {
                        return None;
                    }
                }
                Term::Var(x) => match s.get(x) {
                    Some(prev) => {
                        if prev != v {
                            return None;
                        }
                    }
                    None => s.bind(x.clone(), v.clone()),
                },
            }
        }
        Some(s)
    }
}
