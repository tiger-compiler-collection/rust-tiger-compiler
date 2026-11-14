//! The exports of the ABI layer in one process, called as compiled code
//! calls them.  Each test starts a runtime on its own thread, with input
//! and output in memory, and reads the objects that the exports make as
//! the layout says, independently of the layer: a string is its length,
//! then its characters; an array is its length, then its elements; every
//! object is word-aligned.  How a program ends is in `tests/stop.rs`.
use std::ptr;
use std::slice;

use tiger_lib::abi::*;
use tiger_lib::io::Io;

/// A string object laid out as the emitter lays out a literal.
struct Lit(Vec<i64>);

impl Lit {
    fn new(s: &[u8]) -> Lit {
        let mut words = vec![0; 1 + s.len().div_ceil(8)];
        words[0] = s.len() as i64;
        // SAFETY: the words after the first have room for the characters.
        let chars = unsafe {
            slice::from_raw_parts_mut(words[1..].as_mut_ptr().cast(), s.len())
        };
        chars.copy_from_slice(s);
        Lit(words)
    }

    fn ptr(&self) -> *const u8 {
        self.0.as_ptr().cast()
    }
}

/// The characters of the string at `p`.
fn text(p: *const u8) -> Vec<u8> {
    assert!(!p.is_null());
    assert_eq!(p as usize % 8, 0, "a string at {p:?}");
    // SAFETY: `p` is a string that the runtime made.
    unsafe {
        let n = p.cast::<i64>().read();
        slice::from_raw_parts(p.add(8), n as usize).to_vec()
    }
}

/// The first `n` words at `p`.
fn words(p: *const u8, n: usize) -> Vec<i64> {
    assert!(!p.is_null());
    assert_eq!(p as usize % 8, 0, "a block at {p:?}");
    // SAFETY: `p` is a block of at least `n` words.
    unsafe { slice::from_raw_parts(p.cast::<i64>(), n).to_vec() }
}

/// Run `f` on a runtime of this thread, with a cap of 4 MiB and the input
/// `input`, and return the output.
fn on_runtime(input: &[u8], f: impl FnOnce()) -> Vec<u8> {
    start(4 << 20, Io::memory(input.to_vec())).unwrap();
    f();
    finish().output()
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }

    /// A short string over bytes that tell signed and unsigned order apart.
    fn string(&mut self) -> Vec<u8> {
        let alphabet = [0x00, b'a', b'b', 0x7f, 0x80, 0xff];
        (0..self.below(12))
            .map(|_| alphabet[self.below(6) as usize])
            .collect()
    }
}

#[test]
fn new_strings_have_their_length_first() {
    on_runtime(b"xy", || unsafe {
        assert_eq!(text(tiger_lib_chr(65)), b"A");
        assert_eq!(text(tiger_lib_chr(0)), b"\0");
        assert_eq!(text(tiger_lib_chr(255)), b"\xff");
        let (ab, cd) = (Lit::new(b"ab"), Lit::new(b"cd"));
        assert_eq!(text(tiger_lib_concat(ab.ptr(), cd.ptr())), b"abcd");
        let hello = Lit::new(b"hello, world");
        assert_eq!(text(tiger_lib_substring(hello.ptr(), 1, 3)), b"ell");
        assert_eq!(text(tiger_lib_substring(hello.ptr(), 12, 0)), b"");
        let all = tiger_lib_substring(hello.ptr(), 0, 12);
        assert_eq!(text(all), b"hello, world");
        assert_eq!(text(tiger_lib_getchar()), b"x");
        assert_eq!(text(tiger_lib_getchar()), b"y");
        assert_eq!(text(tiger_lib_getchar()), b"");
        assert_eq!(text(tiger_lib_getchar()), b"");
        // strings made from strings that the runtime made
        let a = tiger_lib_chr(97);
        let aa = tiger_lib_concat(a, a);
        assert_eq!(text(tiger_lib_concat(aa, a)), b"aaa");
        assert_eq!(text(tiger_lib_substring(aa, 1, 1)), b"a");
        // each call makes a new string
        assert_ne!(tiger_lib_chr(65), tiger_lib_chr(65));
    });
}

#[test]
fn nil_reads_as_the_empty_string() {
    let null = ptr::null();
    on_runtime(b"", || unsafe {
        let a = Lit::new(b"a");
        let empty = Lit::new(b"");
        assert_eq!(text(tiger_lib_concat(null, a.ptr())), b"a");
        assert_eq!(text(tiger_lib_concat(a.ptr(), null)), b"a");
        assert_eq!(text(tiger_lib_concat(null, null)), b"");
        assert_eq!(text(tiger_lib_substring(null, 0, 0)), b"");
        assert_eq!(tiger_lib_size(null), 0);
        assert_eq!(tiger_lib_ord(null), -1);
        assert_eq!(tiger_lib_string_eq(null, empty.ptr()), 1);
        assert_eq!(tiger_lib_string_eq(null, a.ptr()), 0);
        assert_eq!(tiger_lib_string_cmp(null, empty.ptr()), 0);
        assert_eq!(tiger_lib_string_cmp(null, a.ptr()), -1);
        assert_eq!(tiger_lib_string_cmp(a.ptr(), null), 1);
        tiger_lib_print(null);
    });
}

/// The string functions on literals and on the strings that the runtime
/// makes, against Rust's slices.
#[test]
fn string_functions_read_strings_in_place() {
    let mut r = Rng(0xab1_0000_5eed_0002);
    on_runtime(b"", || unsafe {
        for _ in 0..5_000 {
            let (a, b) = (r.string(), r.string());
            let (la, lb) = (Lit::new(&a), Lit::new(&b));
            // a copy in the arena, made by the runtime
            let na = tiger_lib_concat(la.ptr(), ptr::null()).cast_const();
            let order = a.cmp(&b) as i64;
            for pa in [la.ptr(), na] {
                assert_eq!(tiger_lib_size(pa), a.len() as i64);
                let first = a.first().map_or(-1, |&c| c as i64);
                assert_eq!(tiger_lib_ord(pa), first);
                assert_eq!(tiger_lib_string_eq(pa, lb.ptr()), (a == b) as i64);
                assert_eq!(tiger_lib_string_eq(pa, pa), 1);
                assert_eq!(tiger_lib_string_cmp(pa, lb.ptr()), order);
                let ab = [a.clone(), b.clone()].concat();
                assert_eq!(text(tiger_lib_concat(pa, lb.ptr())), ab);
                let i = r.below(a.len() as u64 + 1) as usize;
                let n = r.below((a.len() - i) as u64 + 1) as usize;
                let sub = tiger_lib_substring(pa, i as i64, n as i64);
                assert_eq!(text(sub), &a[i..i + n]);
            }
        }
        assert_eq!(tiger_lib_not(0), 1);
        assert_eq!(tiger_lib_not(1), 0);
        assert_eq!(tiger_lib_not(i64::MIN), 0);
    });
}

#[test]
fn records_and_arrays_are_laid_out_as_the_abi_says() {
    on_runtime(b"", || unsafe {
        let r = tiger_lib_alloc_record(3).cast::<i64>();
        for k in 0..3 {
            r.add(k).write(10 + k as i64);
        }
        assert_eq!(words(r.cast(), 3), [10, 11, 12]);
        // an empty record has an address of its own
        let (e1, e2) = (tiger_lib_alloc_record(0), tiger_lib_alloc_record(0));
        assert!(!e1.is_null() && !e2.is_null() && e1 != e2);
        let a = tiger_lib_init_array(3, -7);
        assert_eq!(words(a, 4), [3, -7, -7, -7]);
        assert_eq!(words(tiger_lib_init_array(0, 5), 1), [0]);
        let p = tiger_lib_chr(65);
        let ps = tiger_lib_init_array_ptr(2, p);
        assert_eq!(words(ps, 3), [2, p as i64, p as i64]);
        let nils = tiger_lib_init_array_ptr(1, ptr::null_mut());
        assert_eq!(words(nils, 2), [1, 0]);
        // the record is intact after the others
        assert_eq!(words(r.cast(), 3), [10, 11, 12]);
    });
}

/// A run of random allocations: every object is aligned, no two overlap,
/// and each keeps its contents while the others are made.
#[test]
fn objects_never_overlap() {
    let mut r = Rng(0xab1_0000_5eed_0003);
    let source = Lit::new(b"abcdefghijklmnopqrstuvwxyz");
    on_runtime(b"", || unsafe {
        // (address, bytes, the words or characters it holds)
        let mut made: Vec<(usize, usize, Vec<u8>)> = vec![];
        for _ in 0..2_000 {
            let (p, bytes) = match r.below(3) {
                0 => {
                    let n = r.below(27) as i64;
                    let p = tiger_lib_substring(source.ptr(), 0, n);
                    (p, 8 + n as usize)
                }
                1 => {
                    let n = r.below(5) as i64;
                    let p = tiger_lib_alloc_record(n);
                    for k in 0..n as usize {
                        p.cast::<u64>().add(k).write(r.below(u64::MAX));
                    }
                    (p, 8 * n.max(1) as usize)
                }
                _ => {
                    let n = r.below(5) as i64;
                    let p = tiger_lib_init_array(n, r.below(1000) as i64);
                    (p, 8 * (n as usize + 1))
                }
            };
            assert_eq!(p as usize % 8, 0);
            let held = slice::from_raw_parts(p, bytes).to_vec();
            made.push((p as usize, bytes, held));
        }
        for (p, bytes, held) in &made {
            assert_eq!(slice::from_raw_parts(*p as *const u8, *bytes), held);
        }
        made.sort();
        for w in made.windows(2) {
            assert!(w[0].0 + w[0].1 <= w[1].0, "{:?}", (w[0].0, w[1].0));
        }
    });
}

#[test]
fn output_and_input_go_through_io() {
    let out = on_runtime(b"q", || unsafe {
        tiger_lib_print(Lit::new(b"hi ").ptr());
        tiger_lib_flush();
        let c = tiger_lib_getchar();
        tiger_lib_print(c);
        tiger_lib_print(tiger_lib_chr(10));
    });
    assert_eq!(out, b"hi q\n");
}

#[test]
fn start_checks_its_cap_and_its_thread() {
    let io = || Io::memory(vec![]);
    assert_eq!(start(-1, io()), Err(StartError::Cap(-1)));
    let huge = start(i64::MAX, io());
    assert_eq!(huge, Err(StartError::Reserve(i64::MAX)));
    start(8, io()).unwrap();
    assert_eq!(start(8, io()), Err(StartError::Running));
    // the runtime that runs is the first one, with its room
    assert!(!tiger_lib_alloc_record(1).is_null());
    finish();
    // and a new one starts once it finishes
    let out = on_runtime(b"", || unsafe {
        tiger_lib_print(Lit::new(b"again").ptr());
    });
    assert_eq!(out, b"again");
}

/// The fault codes are the positions in the declaration of `Fault`, as
/// the emitter's `fault_code` gives them, and each fault has a message of
/// its own.
#[test]
fn faults_have_their_codes_and_messages() {
    use tiger_opt::sem::Fault::*;
    let declared = [
        DivByZero,
        Overflow,
        Nil,
        Bounds,
        ChrRange,
        SubstringRange,
        NegativeSize,
    ];
    assert_eq!(FAULTS, declared);
    let mut msgs: Vec<&str> =
        FAULTS.iter().map(|&f| fault_message(f)).collect();
    msgs.push(OUT_OF_MEMORY);
    msgs.sort();
    msgs.dedup();
    assert_eq!(msgs.len(), FAULTS.len() + 1);
}
