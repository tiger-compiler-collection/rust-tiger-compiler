// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Lexical scopes for the separate type and variable/function namespaces.

use tiger_ast::ast::Symbol;
use tiger_opt::ir::{Lib, Rt, Sys};

use crate::translate::{Access, Callee};
use crate::types::TypeId;

#[derive(Debug, Clone)]
pub(crate) enum ValueEntry {
    Variable {
        ty: TypeId,
        assignable: bool,
        access: Access,
    },
    Function {
        params: Vec<TypeId>,
        result: TypeId,
        callee: Callee,
    },
}

/// The number of buckets, as in Appel's Program 5.2.
const SIZE: usize = 109;

/// Appel's imperative symbol table (section 5.1): a hash table with external
/// chaining, and an auxiliary stack of insertions for restoring scopes.
pub(crate) struct ScopedEnv<T> {
    /// Each bucket lists its bindings newest first, so a binding hides any
    /// earlier one of the same name until it is popped.
    buckets: [Option<Box<Binding<T>>>; SIZE],
    /// The bucket of every insertion, newest last. `None` marks the start of
    /// a scope.
    stack: Vec<Option<usize>>,
}

struct Binding<T> {
    name: Symbol,
    value: T,
    next: Option<Box<Binding<T>>>,
}

impl<T> ScopedEnv<T> {
    pub fn new() -> Self {
        Self {
            buckets: [const { None }; SIZE],
            stack: vec![],
        }
    }

    pub fn begin_scope(&mut self) {
        self.stack.push(None);
    }

    /// Pop the insertions back to the latest mark. Each one is still at the
    /// head of its bucket, since later insertions were popped first.
    pub fn end_scope(&mut self) {
        while let Some(bucket) =
            self.stack.pop().expect("cannot remove the base scope")
        {
            let binding = self.buckets[bucket].take().unwrap();
            self.buckets[bucket] = binding.next;
        }
    }

    pub fn insert(&mut self, name: Symbol, value: T) {
        let bucket = hash(&name);
        let next = self.buckets[bucket].take();
        self.buckets[bucket] = Some(Box::new(Binding { name, value, next }));
        self.stack.push(Some(bucket));
    }

    pub fn get(&self, name: &str) -> Option<&T> {
        let head = self.buckets[hash(name)].as_deref();
        std::iter::successors(head, |binding| binding.next.as_deref())
            .find(|binding| binding.name == name)
            .map(|binding| &binding.value)
    }
}

/// The hash function of Appel's Program 5.2.
fn hash(name: &str) -> usize {
    let h = name
        .bytes()
        .fold(0u32, |h, c| h.wrapping_mul(65599).wrapping_add(c.into()));
    h as usize % SIZE
}

pub(crate) fn base_types() -> ScopedEnv<TypeId> {
    let mut env = ScopedEnv::new();
    env.insert("int".into(), TypeId::INT);
    env.insert("string".into(), TypeId::STRING);
    env
}

pub(crate) fn base_values() -> ScopedEnv<ValueEntry> {
    use TypeId as T;
    let mut env = ScopedEnv::new();
    for (name, params, result, rt) in [
        ("print", vec![T::STRING], T::UNIT, Rt::Sys(Sys::Print)),
        ("flush", vec![], T::UNIT, Rt::Sys(Sys::Flush)),
        ("getchar", vec![], T::STRING, Rt::Sys(Sys::Getchar)),
        ("ord", vec![T::STRING], T::INT, Rt::Lib(Lib::Ord)),
        ("chr", vec![T::INT], T::STRING, Rt::Lib(Lib::Chr)),
        ("size", vec![T::STRING], T::INT, Rt::Lib(Lib::Size)),
        (
            "substring",
            vec![T::STRING, T::INT, T::INT],
            T::STRING,
            Rt::Lib(Lib::Substring),
        ),
        (
            "concat",
            vec![T::STRING, T::STRING],
            T::STRING,
            Rt::Lib(Lib::Concat),
        ),
        ("not", vec![T::INT], T::INT, Rt::Lib(Lib::Not)),
        ("exit", vec![T::INT], T::UNIT, Rt::Sys(Sys::Exit)),
    ] {
        let callee = Callee::Rt(rt);
        let entry = ValueEntry::Function {
            params,
            result,
            callee,
        };
        env.insert(name.into(), entry);
    }
    env
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leaving_a_scope_restores_shadowed_bindings() {
        let mut env = ScopedEnv::new();
        env.insert("x".into(), 1);
        env.begin_scope();
        env.insert("x".into(), 2);
        env.insert("y".into(), 3);
        assert_eq!(env.get("x"), Some(&2));
        env.end_scope();
        assert_eq!(env.get("x"), Some(&1));
        assert_eq!(env.get("y"), None);
    }

    #[test]
    fn shared_buckets_and_redeclarations_are_undone_in_order() {
        // More names than buckets, so some of them must share a chain.
        let names = (0..3 * SIZE).map(|i| format!("v{i}")).collect::<Vec<_>>();
        let mut env = ScopedEnv::new();
        for (i, name) in names.iter().enumerate() {
            env.insert(name.clone(), i);
        }
        env.begin_scope();
        for name in &names {
            env.insert(name.clone(), 0);
            env.insert(name.clone(), usize::MAX);
        }
        assert!(names.iter().all(|name| env.get(name) == Some(&usize::MAX)));
        env.end_scope();
        for (i, name) in names.iter().enumerate() {
            assert_eq!(env.get(name), Some(&i));
        }
    }

    #[test]
    #[should_panic(expected = "base scope")]
    fn the_base_scope_cannot_end() {
        ScopedEnv::<()>::new().end_scope();
    }
}
