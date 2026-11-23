//! One file for SPIM, from LLVM's MIPS assembly: the compiled program and
//! the runtime (`runtime.s`), with the runtime's system layer (`sys.s`,
//! SPIM's own assembly, as it is). SPIM loads one file and has no linker;
//! this does what a linker would, in assembly.
//!
//! SPIM's assembler does not take what LLVM writes as it is:
//!
//! - it has no `%hi(x)` and `%lo(x)`: the data of all the parts go to a
//!   fixed address (`DATA`), laid out here, so each data symbol's address
//!   is known, and `%hi`/`%lo` become numbers;
//! - it reserves `$1` (`$at`) for its own pseudo-instructions, which LLVM
//!   uses as an ordinary register: LLVM's code gets `$26` (`$k0`) instead,
//!   which LLVM never uses and SPIM only uses in its exception handler;
//! - the parts' local symbols (`$BB0_1`, `$str.0`, ...) clash: each part's
//!   get the part's tag (`$p_BB0_1`);
//! - an alias (`a = b`) becomes a second label at `b`;
//! - a trap (`teq $2, $zero, 7`, after a division) loses its code, which
//!   SPIM does not take; the compiled code checks its divisors before, so
//!   these traps do not fire;
//! - the directives for ELF and for debuggers go, and the data becomes
//!   `.byte`, `.word` and `.space`, after `.align 0`, which stops SPIM
//!   from aligning words itself.
//!
//! `%hi`/`%lo` of a function, and PIC, are errors: the code is static,
//! and the programs and the runtime take no function's address in code.
//! SPIM runs the file with `-delayed_branches`: LLVM fills the delay slots.

use std::collections::HashMap;

use crate::Error;

/// Where the data of the file start: SPIM's first address for user data.
pub const DATA: u32 = 0x1001_0000;

/// A part of the file: the LLVM assembly of one module, and the tag of its
/// local symbols, distinct for each part.
#[derive(Clone, Copy, Debug)]
pub struct Part<'a> {
    pub tag: &'a str,
    pub asm: &'a str,
}

/// The file for SPIM, and the sizes of its code and its data.
#[derive(Clone, Debug)]
pub struct Joined {
    /// The text of the file.
    pub file: String,
    /// The instructions of the file: SPIM assembles each into one word.
    pub instructions: u32,
    /// The end of the file's data, an address.
    pub data_end: u32,
}

/// SPIM's lowest address of data: the data segment's size counts from it.
const DATA_BOTTOM: u64 = 0x1000_0000;

/// The data segment's size, in bytes, when a program starts, unless the
/// program's data take more; and the most that `-ldata` may give, which
/// keeps the segment below the stack.
const DATA_START: u64 = 128 << 10;
const DATA_MOST: u64 = 0x6000_0000;

/// The text segment's size, in bytes, unless `-stext` says otherwise.
const TEXT_SIZE: u64 = 64 << 10;

/// The instructions of SPIM's start-up code, before the file's.
const START: u64 = 9;

/// The bytes by which the runtime's heap grows, at least
/// (`tiger-lib/src/sys/spim.rs`).
const CHUNK: u64 = 16 << 10;

impl Joined {
    /// The sizes, in bytes, of SPIM's text segment and of its data segment
    /// that the file needs, with a heap cap of `cap` bytes; at least SPIM's
    /// own, and rounded up to 64 KiB. `None` if the data segment would
    /// reach the stack.
    ///
    /// - The text: a word for each instruction, and SPIM's start-up code.
    /// - The data: the file's, or the segment's size at the start if that
    ///   is larger; the runtime's arena, twice the cap and a word to align
    ///   it; and the runtime's heap of temporary vectors, which is as large
    ///   as one call of the runtime needs at once, and a chunk. That is at
    ///   most three times the cap: `concat(a, b)` copies both strings, and
    ///   then grows the copy of `a` to at most `2|a| + |b|` bytes.
    pub fn segments(&self, cap: u32) -> Option<(u64, u64)> {
        let up = |n: u64| n.next_multiple_of(64 << 10);
        let text = (self.instructions as u64 + START) * 4;
        let data = (self.data_end as u64 - DATA_BOTTOM).max(DATA_START);
        let arena = 2 * cap as u64 + 4;
        let heap = 3 * cap as u64 + CHUNK + 64;
        let data = up(data + arena + heap);
        (data <= DATA_MOST).then_some((up(text).max(TEXT_SIZE), data))
    }

    /// The command that runs the file `file` on SPIM, with the segments
    /// from [`Joined::segments`]: `-delayed_branches`, since LLVM fills the
    /// delay slots itself, and `-quiet`, so that SPIM writes nothing of its
    /// own to standard output.
    pub fn command(&self, cap: u32, file: &str) -> Option<String> {
        let (text, data) = self.segments(cap)?;
        Some(format!(
            "spim -quiet -delayed_branches -stext {text} -ldata {data} \
             -file {file}"
        ))
    }
}

/// The file for SPIM with `parts`, then `sys` as it is.
pub fn join(parts: &[Part], sys: &str) -> Result<Joined, Error> {
    let mut f = File::default();
    for p in parts {
        f.part(p)?;
    }
    let (data, data_end) = f.layout()?;
    let code = f.text.iter().filter(|l| instruction(l)).count();
    let sys_code = sys.lines().filter(|l| instruction(uncomment(l))).count();
    let mut out = String::from("\t.text\n");
    for line in &f.text {
        if let Some(label) = line.strip_suffix(':') {
            for a in f.aliases.get(label).into_iter().flatten() {
                out.push_str(a);
                out.push_str(":\n");
            }
            out.push_str(line);
        } else if line.starts_with('.') {
            out.push('\t');
            out.push_str(line);
        } else {
            out.push('\t');
            out.push_str(&f.resolve(line)?);
        }
        out.push('\n');
    }
    out.push('\n');
    out.push_str(sys);
    out.push('\n');
    out.push_str(&data);
    Ok(Joined {
        file: out,
        instructions: (code + sys_code) as u32,
        data_end,
    })
}

/// Whether `line`, without its comment, is an instruction: not empty, a
/// label or a directive.
fn instruction(line: &str) -> bool {
    let line = line.trim();
    !line.is_empty() && !line.starts_with('.') && !line.ends_with(':')
}

fn fail<T>(why: String) -> Result<T, Error> {
    Err(Error::Spim(why))
}

/// An item of data.
enum Item {
    Label(String),
    Global(String),
    Bytes(Vec<u8>),
    Zeros(u32),
    /// A word that holds the address of a symbol, plus a number.
    Word(String, i64),
    Align(u32),
}

#[derive(Clone, Copy, PartialEq)]
enum Section {
    Text,
    Data,
    /// A section that SPIM does not load, such as debugging information.
    Skip,
}

#[derive(Default)]
struct File {
    text: Vec<String>,
    data: Vec<Item>,
    /// For each symbol, the aliases of it.
    aliases: HashMap<String, Vec<String>>,
    /// The address of each data symbol, once laid out.
    addrs: HashMap<String, u32>,
}

/// The directives that SPIM does not need.
const DROPPED: [&str; 17] = [
    ".type",
    ".size",
    ".ent",
    ".end",
    ".frame",
    ".mask",
    ".fmask",
    ".set",
    ".file",
    ".ident",
    ".module",
    ".nan",
    ".abicalls",
    ".option",
    ".addrsig",
    ".addrsig_sym",
    ".insn",
];

impl File {
    fn part(&mut self, p: &Part) -> Result<(), Error> {
        if p.asm.contains("$26") || p.asm.contains("$k0") {
            return fail(format!("part {} uses $26 ($k0) already", p.tag));
        }
        let mut sect = Section::Text;
        for raw in p.asm.lines() {
            let line = uncomment(raw).trim();
            if line.is_empty() {
                continue;
            }
            let line = tag_locals(line, p.tag);
            let (head, rest) = match line.split_once(char::is_whitespace) {
                Some((h, r)) => (h, r.trim()),
                None => (line.as_str(), ""),
            };
            match head {
                ".text" => sect = Section::Text,
                ".data" | ".bss" | ".rdata" => sect = Section::Data,
                ".section" => sect = section(rest),
                _ if sect == Section::Skip => {}
                _ => self.line(sect, &line, head, rest)?,
            }
        }
        Ok(())
    }

    fn line(
        &mut self,
        sect: Section,
        line: &str,
        head: &str,
        rest: &str,
    ) -> Result<(), Error> {
        if let Some((a, b)) = alias(line) {
            self.aliases.entry(b).or_default().push(a);
            return Ok(());
        }
        if let Some(label) = line.strip_suffix(':') {
            match sect {
                Section::Text => self.text.push(line.to_owned()),
                _ => self.data.push(Item::Label(label.to_owned())),
            }
            return Ok(());
        }
        if head.starts_with(".cfi_") || DROPPED.contains(&head) {
            return Ok(());
        }
        if head == ".globl" || head == ".global" {
            match sect {
                Section::Text => self.text.push(format!(".globl {rest}")),
                _ => self.data.push(Item::Global(rest.to_owned())),
            }
            return Ok(());
        }
        if sect == Section::Text {
            if matches!(head, ".p2align" | ".align" | ".balign") {
                // instructions are words already, and nothing here
                // computes the addresses of code
                return Ok(());
            }
            if head.starts_with('.') {
                return fail(format!("a directive in code: {line}"));
            }
            self.text.push(no_trap_code(&rename_at(line)));
            return Ok(());
        }
        self.datum(head, rest, line)
    }

    fn datum(
        &mut self,
        head: &str,
        rest: &str,
        line: &str,
    ) -> Result<(), Error> {
        let args = || rest.split(',').map(str::trim);
        match head {
            ".p2align" => {
                let n: u32 = number(args().next().unwrap_or(""))? as u32;
                self.data.push(Item::Align(1 << n));
            }
            ".balign" => {
                let n = number(args().next().unwrap_or(""))? as u32;
                self.data.push(Item::Align(n));
            }
            ".byte" => {
                let b: Result<Vec<u8>, Error> =
                    args().map(|a| number(a).map(|n| n as u8)).collect();
                self.data.push(Item::Bytes(b?));
            }
            ".2byte" | ".short" | ".half" => {
                for a in args() {
                    let n = number(a)? as u16;
                    self.data.push(Item::Bytes(n.to_le_bytes().to_vec()));
                }
            }
            ".4byte" | ".word" | ".long" => {
                for a in args() {
                    match number(a) {
                        Ok(n) => {
                            let n = n as u32;
                            self.data
                                .push(Item::Bytes(n.to_le_bytes().to_vec()));
                        }
                        Err(_) => {
                            let (sym, off) = symbol(a)?;
                            self.data.push(Item::Word(sym, off));
                        }
                    }
                }
            }
            ".8byte" | ".quad" => {
                for a in args() {
                    let n = number(a)? as u64;
                    self.data.push(Item::Bytes(n.to_le_bytes().to_vec()));
                }
            }
            ".ascii" | ".asciz" | ".string" => {
                let mut b = unescape(rest)?;
                if head != ".ascii" {
                    b.push(0);
                }
                self.data.push(Item::Bytes(b));
            }
            ".space" | ".zero" | ".skip" => {
                let mut a = args();
                let n = number(a.next().unwrap_or(""))? as u32;
                match a.next() {
                    Some(fill) if number(fill)? != 0 => {
                        let b = vec![number(fill)? as u8; n as usize];
                        self.data.push(Item::Bytes(b));
                    }
                    _ => self.data.push(Item::Zeros(n)),
                }
            }
            _ => return fail(format!("a directive in data: {line}")),
        }
        Ok(())
    }

    /// Lay out the data from `DATA`: the address of each data symbol; the
    /// data as SPIM's assembly, and where they end.
    fn layout(&mut self) -> Result<(String, u32), Error> {
        let mut at = DATA;
        let mut out = format!("\t.data 0x{DATA:08x}\n\t.align 0\n");
        for item in &self.data {
            match item {
                Item::Label(l) => {
                    self.addrs.insert(l.clone(), at);
                    for a in self.aliases.get(l).into_iter().flatten() {
                        self.addrs.insert(a.clone(), at);
                    }
                }
                Item::Align(n) => at = at.next_multiple_of(*n),
                Item::Bytes(b) => at += b.len() as u32,
                Item::Zeros(n) => at += n,
                Item::Word(..) => at += 4,
                Item::Global(_) => {}
            }
        }
        let mut at = DATA;
        for item in &self.data {
            match item {
                Item::Label(l) => {
                    for a in self.aliases.get(l).into_iter().flatten() {
                        out.push_str(&format!("{a}:\n"));
                    }
                    out.push_str(&format!("{l}:\n"));
                }
                Item::Global(g) => out.push_str(&format!("\t.globl {g}\n")),
                Item::Align(n) => {
                    let pad = at.next_multiple_of(*n) - at;
                    if pad > 0 {
                        out.push_str(&format!("\t.space {pad}\n"));
                    }
                    at += pad;
                }
                Item::Bytes(b) => {
                    for chunk in b.chunks(16) {
                        let bytes: Vec<String> =
                            chunk.iter().map(u8::to_string).collect();
                        out.push_str(&format!(
                            "\t.byte {}\n",
                            bytes.join(", ")
                        ));
                    }
                    at += b.len() as u32;
                }
                Item::Zeros(n) => {
                    if *n > 0 {
                        out.push_str(&format!("\t.space {n}\n"));
                    }
                    at += n;
                }
                Item::Word(sym, off) => {
                    if !at.is_multiple_of(4) {
                        return fail(format!("a word of {sym} out of line"));
                    }
                    match self.addrs.get(sym) {
                        Some(&a) => {
                            let w = (a as i64 + off) as u32;
                            out.push_str(&format!("\t.word {w}\n"));
                        }
                        // a function: SPIM knows its address
                        None if *off == 0 => {
                            out.push_str(&format!("\t.word {sym}\n"));
                        }
                        None => out.push_str(&format!("\t.word {sym}+{off}\n")),
                    }
                    at += 4;
                }
            }
        }
        Ok((out, at))
    }

    /// `line` with each `%hi(x+k)` and `%lo(x+k)` of a data symbol made a
    /// number.
    fn resolve(&self, line: &str) -> Result<String, Error> {
        let mut out = String::new();
        let mut rest = line;
        while let Some(i) = rest.find('%') {
            out.push_str(&rest[..i]);
            let tail = &rest[i + 1..];
            let (op, tail) = tail
                .split_once('(')
                .ok_or_else(|| Error::Spim(format!("no operand in {line}")))?;
            let (arg, tail) = tail
                .split_once(')')
                .ok_or_else(|| Error::Spim(format!("no `)` in {line}")))?;
            let (sym, off) = symbol(arg)?;
            let Some(&a) = self.addrs.get(&sym) else {
                return fail(format!("%{op} of {sym}, which is not data"));
            };
            let a = (a as i64 + off) as u32;
            let v = match op {
                "hi" => ((a.wrapping_add(0x8000) >> 16) & 0xffff) as i64,
                "lo" => (a & 0xffff) as u16 as i16 as i64,
                _ => return fail(format!("%{op} in {line}")),
            };
            out.push_str(&v.to_string());
            rest = tail;
        }
        out.push_str(rest);
        Ok(out)
    }
}

/// The section a `.section` directive names.
fn section(rest: &str) -> Section {
    let name = rest
        .split(',')
        .next()
        .unwrap_or("")
        .trim()
        .trim_matches('"');
    let data = [".rodata", ".data", ".bss", ".sdata", ".sbss", ".rdata"];
    if name.starts_with(".text") {
        Section::Text
    } else if data.iter().any(|d| name.starts_with(d)) {
        Section::Data
    } else {
        Section::Skip
    }
}

/// `line` without its comment (`#`, outside a string).
fn uncomment(line: &str) -> &str {
    let mut quoted = false;
    let mut escaped = false;
    for (i, c) in line.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            '#' if !quoted => return &line[..i],
            _ => {}
        }
    }
    line
}

/// Whether `name` (after `$`) is a register.
fn register(name: &str) -> bool {
    let digits =
        |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    matches!(
        name,
        "zero" | "at" | "gp" | "sp" | "fp" | "ra" | "hi" | "lo"
    ) || digits(name)
        || ["v", "a", "t", "s", "k", "f", "fcc"]
            .iter()
            .any(|p| name.strip_prefix(p).is_some_and(digits))
}

/// `line` with each local symbol `$x` made `$<tag>_x`.
fn tag_locals(line: &str, tag: &str) -> String {
    let mut out = String::with_capacity(line.len() + 8);
    let b = line.as_bytes();
    let mut i = 0;
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'.';
    while i < b.len() {
        if b[i] == b'$' {
            let mut j = i + 1;
            while j < b.len() && (ident(b[j]) || b[j] == b'$') {
                j += 1;
            }
            let name = &line[i + 1..j];
            if register(name) {
                out.push_str(&line[i..j]);
            } else {
                out.push('$');
                out.push_str(tag);
                out.push('_');
                out.push_str(name);
            }
            i = j;
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    out
}

/// `$at` and `$1`, as operands, made `$26`.
fn rename_at(line: &str) -> String {
    let b = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    while i < b.len() {
        let end = |j: usize| j >= b.len() || !b[j].is_ascii_alphanumeric();
        if line[i..].starts_with("$at") && end(i + 3) {
            out.push_str("$26");
            i += 3;
        } else if line[i..].starts_with("$1") && end(i + 2) {
            out.push_str("$26");
            i += 2;
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    out
}

/// A conditional trap without its code: `teq $2, $zero, 7` becomes
/// `teq $2, $zero`.
fn no_trap_code(line: &str) -> String {
    let traps = ["teq", "tne", "tge", "tgeu", "tlt", "tltu"];
    let Some((op, args)) = line.split_once(char::is_whitespace) else {
        return line.to_owned();
    };
    let args: Vec<&str> = args.split(',').map(str::trim).collect();
    if traps.contains(&op) && args.len() == 3 && number(args[2]).is_ok() {
        format!("{op}\t{}, {}", args[0], args[1])
    } else {
        line.to_owned()
    }
}

/// An alias: `a = b`.
fn alias(line: &str) -> Option<(String, String)> {
    let (a, b) = line.split_once('=')?;
    let (a, b) = (a.trim(), b.trim());
    let ok = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"_.$".contains(&c))
    };
    (ok(a) && ok(b)).then(|| (a.to_owned(), b.to_owned()))
}

/// A number: decimal, `0x` hexadecimal, maybe negative.
fn number(s: &str) -> Result<i64, Error> {
    let s = s.trim();
    let (neg, digits) = match s.strip_prefix('-') {
        Some(d) => (true, d),
        None => (false, s),
    };
    let n = match digits.strip_prefix("0x") {
        Some(h) => i64::from_str_radix(h, 16),
        None => digits.parse::<i64>(),
    };
    match n {
        Ok(n) => Ok(if neg { -n } else { n }),
        Err(_) => fail(format!("not a number: {s}")),
    }
}

/// A symbol, plus a number: `x`, `x+4`, `x-4`.
fn symbol(s: &str) -> Result<(String, i64), Error> {
    let s = s.trim();
    let at = s[1..].find(['+', '-']).map(|i| i + 1);
    let (sym, off) = match at {
        Some(i) => (s[..i].trim(), number(&s[i..].replace('+', ""))?),
        None => (s, 0),
    };
    if sym.is_empty() || sym.starts_with(|c: char| c.is_ascii_digit()) {
        return fail(format!("not a symbol: {s}"));
    }
    Ok((sym.to_owned(), off))
}

/// The bytes of a quoted string, with its escapes: `\n`, `\t`, `\"`,
/// `\\`, octal `\ooo` and hexadecimal `\xhh`.
fn unescape(quoted: &str) -> Result<Vec<u8>, Error> {
    let q = quoted.trim();
    let Some(s) = q.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
        return fail(format!("not a string: {q}"));
    };
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] != b'\\' {
            out.push(b[i]);
            i += 1;
            continue;
        }
        let Some(&c) = b.get(i + 1) else {
            return fail(format!("a lone `\\` in {q}"));
        };
        i += 2;
        match c {
            b'0'..=b'7' => {
                let mut v = (c - b'0') as u32;
                for _ in 0..2 {
                    match b.get(i) {
                        Some(&d @ b'0'..=b'7') => {
                            v = v * 8 + (d - b'0') as u32;
                            i += 1;
                        }
                        _ => break,
                    }
                }
                out.push(v as u8);
            }
            b'x' => {
                let mut v = 0u32;
                while let Some(d) =
                    b.get(i).and_then(|&d| (d as char).to_digit(16))
                {
                    v = v * 16 + d;
                    i += 1;
                }
                out.push(v as u8);
            }
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'r' => out.push(b'\r'),
            b'b' => out.push(8),
            b'f' => out.push(12),
            b'v' => out.push(11),
            b'a' => out.push(7),
            _ => out.push(c),
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_symbols_get_the_tag_and_registers_do_not() {
        let l = "lw $3, %lo($anon.x.0)($2) # $BB0_1";
        assert_eq!(
            tag_locals(l, "r"),
            "lw $3, %lo($r_anon.x.0)($2) # $r_BB0_1"
        );
        assert_eq!(tag_locals("addu $sp, $fp, $t9", "r"), "addu $sp, $fp, $t9");
        assert_eq!(tag_locals("bnez $1, $BB2_3", "p"), "bnez $1, $p_BB2_3");
    }

    #[test]
    fn at_becomes_k0() {
        assert_eq!(rename_at("sltu $1, $2, $10"), "sltu $26, $2, $10");
        assert_eq!(rename_at("lw $11, 4($1)"), "lw $11, 4($26)");
        assert_eq!(rename_at("move $at, $19"), "move $26, $19");
    }

    #[test]
    fn a_trap_loses_its_code() {
        assert_eq!(no_trap_code("teq\t$2, $zero, 7"), "teq\t$2, $zero");
        assert_eq!(no_trap_code("teq\t$2, $zero"), "teq\t$2, $zero");
        assert_eq!(no_trap_code("addu\t$2, $3, $4"), "addu\t$2, $3, $4");
    }

    #[test]
    fn strings_keep_their_bytes() {
        let b = unescape(r#""a\t\"b\"\n\303\251\x41\\""#).unwrap();
        assert_eq!(b, b"a\t\"b\"\n\xc3\xa9A\\");
        assert_eq!(uncomment(r##".ascii "#1" # c"##), r##".ascii "#1" "##);
    }

    #[test]
    fn hi_and_lo_are_the_address_of_the_data() {
        // y + 4 = 0x1001_8004, past a 0x8000 boundary
        let asm = "\t.text\nf:\n\tlui $2, %hi(y+4)\n\taddiu $2, $2, %lo(y+4)\n\
                   \t.section .rodata.x,\"a\",@progbits\nx:\n\t.space 32768\n\
                   y:\n\t.4byte x\n\t.4byte g\n\t.asciz \"a\"\n\
                   z = y\n";
        let out = join(&[Part { tag: "p", asm }], "").unwrap().file;
        // 0x1001_8004 = (0x1002 << 16) - 0x7ffc
        assert!(out.contains("lui $2, 4098"), "{out}");
        assert!(out.contains("addiu $2, $2, -32764"), "{out}");
        assert!(out.contains(&format!("\t.word {}\n", 0x1001_0000)), "{out}");
        assert!(out.contains("\t.word g\n"), "{out}");
        assert!(out.contains("z:\ny:\n"), "{out}");
        assert!(out.contains("\t.byte 97, 0\n"), "{out}");
    }

    #[test]
    fn the_segments_hold_the_code_the_data_and_the_heap() {
        let asm = "\t.text\n\t.globl f\nf:\n\tjr $ra\n\tnop\n\
                   \t.data\nx:\n\t.space 100000\n";
        let sys = "\t.text\n# c\ng:\n\tli $v0, 10 # exit\n\tsyscall\n";
        let j = join(&[Part { tag: "p", asm }], sys).unwrap();
        assert_eq!((j.instructions, j.data_end), (4, 0x1001_0000 + 100_000));
        // the data from 0x1000_0000, then 5 times the cap and a chunk
        let data = 0x1_0000 + 100_000 + 5 * 65_536 + 4 + (16 << 10) + 64;
        let data = (data as u64).next_multiple_of(64 << 10);
        assert_eq!(j.segments(65_536), Some((64 << 10, data)));
        assert_eq!(j.segments(0x7fff_ffff), None);
        let command = format!(
            "spim -quiet -delayed_branches -stext 65536 -ldata {data} \
             -file f.s"
        );
        assert_eq!(j.command(65_536, "f.s"), Some(command));
        // SPIM's own segment, with no data and no heap
        let j = join(
            &[Part {
                tag: "p",
                asm: "\t.text\nf:\n",
            }],
            "",
        )
        .unwrap();
        assert_eq!(j.segments(0), Some((64 << 10, 192 << 10)));
        // code past SPIM's own text segment of 16 Ki words
        let asm = format!("\t.text\nf:\n{}", "\tnop\n".repeat(16_384));
        let j = join(
            &[Part {
                tag: "p",
                asm: &asm,
            }],
            "",
        )
        .unwrap();
        assert_eq!(j.segments(0).map(|s| s.0), Some(128 << 10));
    }

    #[test]
    fn the_address_of_a_function_in_code_is_an_error() {
        let asm = "\t.text\nf:\n\tlui $2, %hi(f)\n";
        assert!(matches!(
            join(&[Part { tag: "p", asm }], ""),
            Err(Error::Spim(_))
        ));
    }
}
