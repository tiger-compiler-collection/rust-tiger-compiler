// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! Semantic types and their identities within one checked program.

use std::ops::Range;

use tiger_ast::ast::Symbol;

/// An index into the [`TypeStore`] returned by the same check operation.
/// Records and arrays are compared by this identity, not by their shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeId(usize);

impl TypeId {
    pub const INT: Self = Self(0);
    pub const STRING: Self = Self(1);
    pub const NIL: Self = Self(2);
    pub const UNIT: Self = Self(3);
    pub const BREAK: Self = Self(4);
    pub const ERROR: Self = Self(5);
}

#[derive(Debug, Clone)]
pub enum Type {
    Int,
    String,
    Nil,
    Unit,
    /// Bottom: `break` does not produce a value.
    Break,
    /// Top: incompatible branches join to this type.
    Error,
    Record(Vec<(Symbol, TypeId)>),
    Array(TypeId),
    Name {
        name: Symbol,
        target: Option<TypeId>,
    },
}

/// Owns recursive type definitions without shared mutable references.
#[derive(Debug)]
pub struct TypeStore {
    types: Vec<Type>,
    /// The headers allocated by the latest [`Self::new_names`].
    group: Range<usize>,
}

impl Default for TypeStore {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeStore {
    pub fn new() -> Self {
        Self {
            types: vec![
                Type::Int,
                Type::String,
                Type::Nil,
                Type::Unit,
                Type::Break,
                Type::Error,
            ],
            group: 0..0,
        }
    }

    /// `id` must belong to this store (or be a built-in constant).
    pub fn get(&self, id: TypeId) -> &Type {
        &self.types[id.0]
    }

    pub(crate) fn insert(&mut self, ty: Type) -> TypeId {
        let id = TypeId(self.types.len());
        self.types.push(ty);
        id
    }

    /// Allocate an empty header for each name of one declaration group.
    pub(crate) fn new_names(
        &mut self,
        names: impl IntoIterator<Item = Symbol>,
    ) -> Vec<TypeId> {
        let start = self.types.len();
        let headers = names
            .into_iter()
            .map(|name| Type::Name { name, target: None });
        self.types.extend(headers);
        self.group = start..self.types.len();
        self.group.clone().map(TypeId).collect()
    }

    pub(crate) fn define_name(&mut self, id: TypeId, target: TypeId) {
        let Type::Name { target: slot, .. } = &mut self.types[id.0] else {
            unreachable!("only type name headers can be filled");
        };
        *slot = Some(target);
    }

    /// Resolve aliases. An incomplete header or alias cycle yields ERROR.
    /// The checker reports cycles before checking any expression using them.
    pub fn actual(&self, mut id: TypeId) -> TypeId {
        for _ in 0..self.types.len() {
            match self.get(id) {
                Type::Name {
                    target: Some(next), ..
                } => id = *next,
                Type::Name { target: None, .. } => return TypeId::ERROR,
                _ => return id,
            }
        }
        TypeId::ERROR
    }

    pub fn same(&self, left: TypeId, right: TypeId) -> bool {
        self.actual(left) == self.actual(right)
    }

    /// The SML reference's `leTy`: BREAK is bottom, ERROR is top, and nil
    /// can be used where a record is expected. The direction is significant.
    pub fn is_assignable(&self, actual: TypeId, expected: TypeId) -> bool {
        let actual = self.actual(actual);
        let expected = self.actual(expected);
        actual == expected
            || actual == TypeId::BREAK
            || expected == TypeId::ERROR
            || (actual == TypeId::NIL
                && matches!(self.get(expected), Type::Record(_)))
    }

    /// Preserve the original alias when one input is above the other.
    pub fn join(&self, left: TypeId, right: TypeId) -> TypeId {
        if self.is_assignable(left, right) {
            right
        } else if self.is_assignable(right, left) {
            left
        } else {
            TypeId::ERROR
        }
    }

    fn next_alias(&self, id: TypeId) -> Option<TypeId> {
        match self.get(id) {
            Type::Name {
                target: Some(next), ..
            } if matches!(self.get(*next), Type::Name { .. }) => Some(*next),
            _ => None,
        }
    }

    /// A member of the pure alias cycle that `start`, a header of the latest
    /// group, leads into. Only that group can form a new cycle, so a path
    /// into an earlier group stops. After n alias links inside a group of n
    /// headers, one must have repeated.
    pub(crate) fn alias_cycle(&self, start: TypeId) -> Option<TypeId> {
        std::iter::successors(Some(start), |&id| self.next_alias(id))
            .take_while(|id| self.group.contains(&id.0))
            .nth(self.group.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nominal_types_are_distinct_and_aliases_keep_identity() {
        let mut types = TypeStore::new();
        let first = types.insert(Type::Record(vec![]));
        let second = types.insert(Type::Record(vec![]));
        let alias = types.insert(Type::Name {
            name: "alias".into(),
            target: Some(first),
        });
        assert!(!types.same(first, second));
        assert!(types.same(first, alias));
        assert_eq!(types.join(TypeId::NIL, alias), alias);
        assert!(types.is_assignable(TypeId::NIL, first));
        assert!(!types.is_assignable(first, TypeId::NIL));
        let a = types.insert(Type::Array(TypeId::INT));
        let b = types.insert(Type::Array(TypeId::INT));
        assert!(!types.same(a, b));
        assert!(!types.is_assignable(TypeId::NIL, a));
    }

    #[test]
    fn lattice_has_break_at_bottom_and_error_at_top() {
        let types = TypeStore::new();
        for ty in [
            TypeId::INT,
            TypeId::STRING,
            TypeId::NIL,
            TypeId::UNIT,
            TypeId::BREAK,
            TypeId::ERROR,
        ] {
            assert!(types.is_assignable(TypeId::BREAK, ty));
            assert!(types.is_assignable(ty, TypeId::ERROR));
            assert_eq!(types.join(TypeId::BREAK, ty), ty);
        }
        assert_eq!(types.join(TypeId::INT, TypeId::STRING), TypeId::ERROR);
        assert!(!types.is_assignable(TypeId::ERROR, TypeId::INT));
    }

    #[test]
    fn cycles_and_unfilled_headers_resolve_without_recursing_forever() {
        let mut types = TypeStore::new();
        let headers = types.new_names(["a".into(), "b".into()]);
        let (a, b) = (headers[0], headers[1]);
        assert_eq!(types.actual(a), TypeId::ERROR);
        types.define_name(b, a);
        types.define_name(a, b);
        assert_eq!(types.alias_cycle(a), Some(a));
        assert_eq!(types.actual(a), TypeId::ERROR);
        let record = types.insert(Type::Record(vec![("next".into(), a)]));
        types.define_name(a, record);
        assert_eq!(types.alias_cycle(a), None);
        assert_eq!(types.actual(b), record);
    }
}
