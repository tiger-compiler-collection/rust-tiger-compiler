// SPDX-License-Identifier: LicenseRef-MITNC-1.0

//! The escapes of Tiger string literals. A literal is a string of ASCII
//! bytes, not UTF-8 text.

use std::fmt;
use std::iter::Peekable;
use std::str::CharIndices;

use EscapeErrorKind::*;

/// The characters of a literal's content, with their byte offsets.
type Chars<'input> = Peekable<CharIndices<'input>>;

/// The largest character code: Tiger is ASCII, and the manual gives `\ddd`
/// as "the character with ASCII code `ddd`".
pub const MAX_CODE: u32 = 127;

/// A character of a `\f···f\` run. The manual asks for at least space, tab,
/// newline and formfeed.
fn is_formatting(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\u{0c}')
}

/// The bytes that the content of a string literal, the text between its
/// quotes, denotes. The escapes are those of the manual (A.3):
///
/// | sequence  | meaning                                                  |
/// |-----------|----------------------------------------------------------|
/// | `\n`      | end-of-line                                              |
/// | `\t`      | tab                                                      |
/// | `\^c`     | the control character `c`                                |
/// | `\ddd`    | the character with ASCII code `ddd` (three digits)       |
/// | `\"`      | a double quote                                           |
/// | `\\`      | a backslash                                              |
/// | `\f···f\` | dropped, where `f···f` is a run of formatting characters |
///
/// All other uses of `\` are illegal, and so are a bare newline and a
/// character that is not ASCII. The newline is checked here, not in the
/// lexer, which cannot tell it from one in a `\f···f\` run.
pub fn apply_string_escapes(raw: &str) -> Result<Vec<u8>, EscapeError> {
    let mut out = Vec::with_capacity(raw.len());
    let mut chars = raw.char_indices().peekable();

    while let Some((offset, c)) = chars.next() {
        // an error is at the character that opened it: for an escape, its
        // backslash
        let at = |kind| EscapeError { offset, kind };

        match c {
            '\n' | '\r' => return Err(at(NewlineInLiteral)),
            '\\' => {
                if let Some(byte) = escape(&mut chars).map_err(at)? {
                    out.push(byte);
                }
            }
            c if c.is_ascii() => out.push(c as u8),
            c => return Err(at(NonAsciiCharacter(c))),
        }
    }

    Ok(out)
}

/// One escape, after its backslash: the byte it denotes, or `None` for
/// `\f···f\`.
fn escape(chars: &mut Chars<'_>) -> Result<Option<u8>, EscapeErrorKind> {
    let (_, escape) = chars.next().ok_or(IncompleteEscape)?;

    let byte = match escape {
        'n' => b'\n',
        't' => b'\t',
        '"' => b'"',
        '\\' => b'\\',
        '^' => control_escape(chars)?,
        first @ '0'..='9' => decimal_escape(first, chars)?,
        c if is_formatting(c) => {
            formatting_escape(chars)?;
            return Ok(None);
        }
        c => return Err(UnknownEscape(c)),
    };

    Ok(Some(byte))
}

/// The control character that the `c` of a `\^c` names: `@A-Z[\]^_` map
/// onto `0x00..=0x1f`.
fn control_escape(chars: &mut Chars<'_>) -> Result<u8, EscapeErrorKind> {
    match chars.next().ok_or(IncompleteEscape)? {
        (_, c @ '@'..='_') => Ok(c as u8 - b'@'),
        (_, c) => Err(InvalidControlEscape(c)),
    }
}

/// Reads the rest of a `\ddd`, whose `first` digit is already consumed:
/// exactly three decimal digits, naming one character code.
fn decimal_escape(
    first: char,
    chars: &mut Chars<'_>,
) -> Result<u8, EscapeErrorKind> {
    let mut code = first.to_digit(10).expect("ascii digit");

    for _ in 0..2 {
        match chars.peek() {
            Some(&(_, c)) if c.is_ascii_digit() => {
                code = code * 10 + c.to_digit(10).expect("ascii digit");
                chars.next();
            }
            _ => return Err(ShortDecimalEscape),
        }
    }

    if code > MAX_CODE {
        return Err(CodeOutOfRange(code));
    }

    Ok(code as u8)
}

/// Reads the rest of a `\f···f\`, whose opening backslash and first
/// formatting character are already consumed.
fn formatting_escape(chars: &mut Chars<'_>) -> Result<(), EscapeErrorKind> {
    while let Some(&(_, c)) = chars.peek() {
        if !is_formatting(c) {
            break;
        }
        chars.next();
    }

    match chars.next() {
        Some((_, '\\')) => Ok(()),
        _ => Err(UnterminatedFormattingEscape),
    }
}

/// A byte string as a Tiger literal, with an escape for each byte that is
/// not printable: the inverse of [`apply_string_escapes`], for diagnostics.
///
/// ```
/// use tiger_ast::string_escapes::Literal;
///
/// assert_eq!(Literal(b"a\tb").to_string(), r#""a\tb""#);
/// ```
pub struct Literal<'a>(pub &'a [u8]);

impl fmt::Display for Literal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("\"")?;

        for &byte in self.0 {
            match byte {
                b'\n' => f.write_str("\\n")?,
                b'\t' => f.write_str("\\t")?,
                b'"' => f.write_str("\\\"")?,
                b'\\' => f.write_str("\\\\")?,
                0x20..=0x7e => write!(f, "{}", char::from(byte))?,
                // the control codes, and the bytes above `MAX_CODE`, which
                // no literal holds
                byte => write!(f, "\\{byte:03}")?,
            }
        }

        f.write_str("\"")
    }
}

/// An error in the content of a literal, at the byte `offset` from the
/// first character after the opening quote.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EscapeError {
    pub offset: usize,
    pub kind: EscapeErrorKind,
}

/// Each message is one clause, for a caller to put in a diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EscapeErrorKind {
    /// A newline that is not part of a `\f···f\` escape. Write `\n` for a
    /// newline in the value, or `\` ... `\` to span lines in the source.
    NewlineInLiteral,
    /// A character that is not ASCII, so not a Tiger character.
    NonAsciiCharacter(char),
    /// A `\` with nothing after it.
    IncompleteEscape,
    /// A `\` followed by a character that starts no escape at all.
    UnknownEscape(char),
    /// A `\^` followed by something outside `@A-Z[\]^_`.
    InvalidControlEscape(char),
    /// A `\d` with fewer than three digits behind it. `\65` is not `\065`.
    ShortDecimalEscape,
    /// A `\ddd` naming a code above [`MAX_CODE`], which is not ASCII.
    CodeOutOfRange(u32),
    /// A `\f···f\` run that never reaches its closing backslash.
    UnterminatedFormattingEscape,
}

impl fmt::Display for EscapeErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NewlineInLiteral => write!(f, "newline in a string literal"),
            NonAsciiCharacter(c) => write!(f, "non-ASCII character {c:?}"),
            IncompleteEscape => write!(f, "literal ends mid-escape"),
            UnknownEscape(c) => write!(f, "unknown escape `\\{c}`"),
            InvalidControlEscape(c) => write!(f, "bad control escape `\\^{c}`"),
            ShortDecimalEscape => write!(f, "`\\ddd` takes three digits"),
            CodeOutOfRange(n) => write!(f, "`\\{n:03}` is not ASCII"),
            UnterminatedFormattingEscape => write!(f, "unclosed `\\` ... `\\`"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn escapes(raw: &str) -> Result<Vec<u8>, EscapeErrorKind> {
        apply_string_escapes(raw).map_err(|e| e.kind)
    }

    #[test]
    fn keeps_unescaped_content_verbatim() {
        // Anything but a newline is allowed unescaped, printable or not.
        assert_eq!(escapes("hello, world"), Ok(b"hello, world".to_vec()));
        assert_eq!(
            escapes("'tabs\there', /* not a comment */"),
            Ok(b"'tabs\there', /* not a comment */".to_vec())
        );
        assert_eq!(escapes(""), Ok(Vec::new()));
    }

    #[test]
    fn decodes_simple_escapes() {
        assert_eq!(escapes(r"a\nb"), Ok(b"a\nb".to_vec()));
        assert_eq!(escapes(r"a\tb"), Ok(b"a\tb".to_vec()));
        assert_eq!(escapes(r#"say \"hi\""#), Ok(b"say \"hi\"".to_vec()));
        assert_eq!(escapes(r"back\\slash"), Ok(b"back\\slash".to_vec()));
    }

    #[test]
    fn decodes_control_escapes() {
        assert_eq!(escapes(r"\^@"), Ok(vec![0x00]));
        assert_eq!(escapes(r"\^A"), Ok(vec![0x01]));
        assert_eq!(escapes(r"\^I"), Ok(vec![0x09]));
        assert_eq!(escapes(r"\^_"), Ok(vec![0x1f]));
        assert_eq!(escapes(r"\^a"), Err(InvalidControlEscape('a')));
        assert_eq!(escapes(r"\^"), Err(IncompleteEscape));
    }

    #[test]
    fn decodes_decimal_escapes() {
        assert_eq!(escapes(r"\065"), Ok(b"A".to_vec()));
        assert_eq!(escapes(r"\000"), Ok(vec![0x00]));
        assert_eq!(escapes(r"\127"), Ok(vec![0x7f]));
        assert_eq!(escapes(r"\0654"), Ok(b"A4".to_vec()));
        // Three digits exactly: `\65` is not `\065`.
        assert_eq!(escapes(r"\65"), Err(ShortDecimalEscape));
        assert_eq!(escapes(r"\9"), Err(ShortDecimalEscape));
    }

    #[test]
    fn a_character_code_stops_at_ascii() {
        // Tiger has no character above 127, so no escape names one
        assert_eq!(escapes(r"\128"), Err(CodeOutOfRange(128)));
        assert_eq!(escapes(r"\233"), Err(CodeOutOfRange(233)));
        assert_eq!(escapes(r"\255"), Err(CodeOutOfRange(255)));
        assert_eq!(escapes(r"\999"), Err(CodeOutOfRange(999)));
    }

    #[test]
    fn drops_formatting_escapes() {
        assert_eq!(escapes("a\\\n  \\b"), Ok(b"ab".to_vec()));
        assert_eq!(escapes("a\\ \t\r\n\u{0c}\\b"), Ok(b"ab".to_vec()));
        assert_eq!(escapes("a\\  b"), Err(UnterminatedFormattingEscape));
        assert_eq!(escapes("a\\ "), Err(UnterminatedFormattingEscape));
    }

    #[test]
    fn rejects_bare_newlines() {
        assert_eq!(escapes("one\ntwo"), Err(NewlineInLiteral));
        assert_eq!(escapes("one\r\ntwo"), Err(NewlineInLiteral));
        // A newline is fine inside a formatting run, but not after it closes.
        assert_eq!(escapes("a\\\n\\\nb"), Err(NewlineInLiteral));
    }

    #[test]
    fn rejects_characters_that_are_not_ascii() {
        // There is no encoding to read them with, and `size`, `ord` and `chr`
        // would disagree about how long the string is.
        assert_eq!(escapes("héllo"), Err(NonAsciiCharacter('é')));
        assert_eq!(escapes("☃"), Err(NonAsciiCharacter('☃')));
    }

    #[test]
    fn rejects_unknown_escapes() {
        assert_eq!(escapes(r"\q"), Err(UnknownEscape('q')));
        assert_eq!(escapes(r"\x41"), Err(UnknownEscape('x')));
        assert_eq!(escapes(r"trailing\"), Err(IncompleteEscape));
    }

    #[test]
    fn reports_where_the_error_is() {
        // The offset is of the backslash that opened the escape, counted in
        // bytes from the start of the content.
        assert_eq!(
            apply_string_escapes(r"ok\q"),
            Err(EscapeError {
                offset: 2,
                kind: UnknownEscape('q')
            })
        );
        assert_eq!(
            apply_string_escapes("ok\nno"),
            Err(EscapeError {
                offset: 2,
                kind: NewlineInLiteral
            })
        );
        // Byte offsets, so a rejected multi-byte character is located by
        // where it starts.
        assert_eq!(
            apply_string_escapes("héllo"),
            Err(EscapeError {
                offset: 1,
                kind: NonAsciiCharacter('é')
            })
        );
    }

    #[test]
    fn spells_bytes_back_as_source() {
        let literal = |bytes: &[u8]| Literal(bytes).to_string();

        assert_eq!(literal(b"plain"), r#""plain""#);
        assert_eq!(literal(b"tab\there"), r#""tab\there""#);
        assert_eq!(literal(b"q: \" bs: \\"), r#""q: \" bs: \\""#);
        assert_eq!(literal(&[b'a', 0x00, 0x1f]), r#""a\000\031""#);
        assert_eq!(literal(b""), r#""""#);
    }

    #[test]
    fn spelling_bytes_back_as_source_round_trips() {
        let bytes: Vec<u8> = (0..=MAX_CODE as u8).collect();
        let source = Literal(&bytes).to_string();
        let content = &source[1..source.len() - 1];

        assert_eq!(apply_string_escapes(content), Ok(bytes));
    }
}
