//! Structured semantic diagnostics, separate from source presentation.

use std::fmt;

use tiger_ast::ast::{Opcode, Pos, Symbol};

use crate::types::TypeId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Warning,
    Error,
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Warning => "warning",
            Self::Error => "error",
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DuplicateKind {
    Type,
    Function,
    Parameter,
    Field,
}

impl fmt::Display for DuplicateKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Type => "type",
            Self::Function => "function",
            Self::Parameter => "parameter",
            Self::Field => "field",
        })
    }
}

/// Type IDs in a diagnostic refer to the accompanying check report's store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticKind {
    TypeMismatch {
        expected: TypeId,
        actual: TypeId,
    },
    InvalidOperands {
        operator: Opcode,
        left: TypeId,
        right: TypeId,
    },
    BranchTypeMismatch {
        then_type: TypeId,
        else_type: TypeId,
    },
    UndefinedType(Symbol),
    UndefinedVariableType(Symbol),
    UndefinedVariable(Symbol),
    UndefinedFunction(Symbol),
    UndefinedRecord(Symbol),
    UndefinedArray(Symbol),
    NotVariable(Symbol),
    NotFunction(Symbol),
    NotRecordType(TypeId),
    NotArrayType(TypeId),
    ExpectedRecord(TypeId),
    ExpectedArray(TypeId),
    MissingField(Symbol),
    UnexpectedField {
        expected: Symbol,
        actual: Symbol,
    },
    RecordFieldCount {
        expected: usize,
        actual: usize,
    },
    ArgumentsMismatch {
        function: Symbol,
        expected: Vec<TypeId>,
        actual: Vec<TypeId>,
    },
    Duplicate {
        kind: DuplicateKind,
        name: Symbol,
    },
    IllegalTypeCycle(Symbol),
    CannotAssignLoopVariable(Symbol),
    BreakOutsideLoop,
    AmbiguousNil,
    ProcedureBodyMismatch(TypeId),
    FunctionBodyMismatch {
        expected: TypeId,
        actual: TypeId,
    },
    DroppedValue(TypeId),
    UnitVariable(Symbol),
}

impl fmt::Display for DiagnosticKind {
    /// Preserve the SML reference's messages; callers can use the structured
    /// payload to provide richer diagnostics without changing the checker.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use DiagnosticKind::*;
        match self {
            TypeMismatch { .. } | InvalidOperands { .. } => {
                f.write_str("type mismatch")
            }
            BranchTypeMismatch { .. } => {
                f.write_str("then and else branch type mismatch")
            }
            UndefinedType(name) => write!(f, "undefined type {name}"),
            UndefinedVariableType(_) => f.write_str("undefined type"),
            UndefinedVariable(_) => f.write_str("undefined variable"),
            UndefinedFunction(_) => f.write_str("undefined function"),
            UndefinedRecord(_) => f.write_str("undefined record"),
            UndefinedArray(_) => f.write_str("undefined array type"),
            NotVariable(_) => f.write_str("not a variable"),
            NotFunction(_) => f.write_str("not a function"),
            NotRecordType(_) => f.write_str("not a record type"),
            NotArrayType(_) => f.write_str("not an array type"),
            ExpectedRecord(_) => f.write_str("expect record type"),
            ExpectedArray(_) => f.write_str("expect array type"),
            MissingField(_) => f.write_str("field variable not found"),
            UnexpectedField { expected, actual } => {
                write!(f, "expect field {expected}, got {actual}")
            }
            RecordFieldCount { .. } => {
                f.write_str("number of record fields mismatch")
            }
            ArgumentsMismatch { .. } => {
                f.write_str("Arguments type or length mismatch")
            }
            Duplicate { kind, name } => write!(f, "duplicate {kind} {name}"),
            IllegalTypeCycle(name) => {
                write!(f, "illegal type cycle through {name}")
            }
            CannotAssignLoopVariable(name) => {
                write!(f, "cannot assign to loop variable {name}")
            }
            BreakOutsideLoop => {
                f.write_str("break expression out of while or for loop")
            }
            AmbiguousNil => f.write_str("ambiguous NIL type"),
            ProcedureBodyMismatch(_) => {
                f.write_str("procedure body must be unit")
            }
            FunctionBodyMismatch { .. } => {
                f.write_str("function body does not match result type")
            }
            DroppedValue(_) => f.write_str("dropping non unit type expression"),
            UnitVariable(_) => f.write_str("declared a unit type variable"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub pos: Pos,
    pub kind: DiagnosticKind,
}

impl DiagnosticKind {
    pub(crate) fn at(self, pos: Pos) -> Diagnostic {
        Diagnostic { pos, kind: self }
    }
}

impl Diagnostic {
    pub fn severity(&self) -> Severity {
        match self.kind {
            DiagnosticKind::DroppedValue(_)
            | DiagnosticKind::UnitVariable(_) => Severity::Warning,
            _ => Severity::Error,
        }
    }

    /// Render one-based line and byte column, including CRLF input. No lexer
    /// state or SML's internal position offset is needed.
    pub fn render(&self, source: &str) -> String {
        let (line, column) = line_column(source, self.pos);
        format!("{line}.{column}:{}:{}", self.severity(), self.kind)
    }
}

/// The one-based line and byte column of byte `pos` of `source`, as
/// [`Diagnostic::render`] gives them; CRLF input counts its lines alike.
pub fn line_column(source: &str, pos: Pos) -> (usize, usize) {
    let prefix = &source.as_bytes()[..pos.min(source.len())];
    let line = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
    let column = prefix
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(prefix.len() + 1, |newline| prefix.len() - newline);
    (line, column)
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{} at byte {}", self.severity(), self.kind, self.pos)
    }
}

impl std::error::Error for Diagnostic {}
