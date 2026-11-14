//! Executable checks of the runtime library against the manual (A.4),
//! read independently of `tiger-opt`'s specification: the string functions
//! against Rust's slices (whose order is the lexicographic order of
//! unsigned bytes, a proper prefix first), the room each new object takes,
//! and standard output and input kept in memory.
use tiger_lib::alloc::{alloc_record, init_array, init_array_ptr};
use tiger_lib::contract::Stop;
use tiger_lib::io::{exit, flush, getchar, print, Io};
use tiger_lib::string::{
    chr, concat, not, ord, size, string_cmp, string_eq, substring,
};
use tiger_opt::sem::{Fault, Width};

const WIDTHS: [Width; 2] = [Width::W32, Width::W64];

fn word(w: Width) -> u64 {
    match w {
        Width::W32 => 4,
        Width::W64 => 8,
    }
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
        (0..self.below(5))
            .map(|_| alphabet[self.below(6) as usize])
            .collect()
    }
}

#[test]
fn string_functions_match_the_manual() {
    let mut r = Rng(0x5711_0000_5eed_0001);
    for _ in 0..20_000 {
        let (a, b) = (r.string(), r.string());
        let w = WIDTHS[r.below(2) as usize];
        assert_eq!(ord(&a), a.first().map_or(-1, |&c| c as i64));
        assert_eq!(size(&a, w), a.len() as i64);
        assert_eq!(string_eq(&a, &b), (a == b) as i64);
        let order = match a.cmp(&b) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        };
        assert_eq!(string_cmp(&a, &b), order, "{a:?} {b:?}");
        let room = 1000;
        let ab = [a.clone(), b.clone()].concat();
        let left = room - word(w) - ab.len() as u64;
        assert_eq!(concat(&a, &b, room, w), Ok((ab, left)));
        // substring: in the string, or a fault, never an overflow
        let ends = [-2, -1, 0, 1, 2, 3, 4, 5, i64::MAX, i64::MIN];
        let i = ends[r.below(10) as usize];
        let n = ends[r.below(10) as usize];
        let want = match (usize::try_from(i), usize::try_from(n)) {
            (Ok(i), Ok(n)) => i
                .checked_add(n)
                .and_then(|e| a.get(i..e))
                .map(|s| (s.to_vec(), room - word(w) - n as u64)),
            _ => None,
        };
        let got = substring(&a, i, n, room, w);
        match want {
            Some(ok) => assert_eq!(got, Ok(ok), "{a:?} {i} {n}"),
            None => assert_eq!(
                got,
                Err(Stop::Fault(Fault::SubstringRange)),
                "{a:?} {i} {n}"
            ),
        }
    }
    for i in -1..=256 {
        let got = chr(i, 100, Width::W64);
        if (0..=255).contains(&i) {
            assert_eq!(got, Ok((vec![i as u8], 100 - 9)));
        } else {
            assert_eq!(got, Err(Stop::Fault(Fault::ChrRange)));
        }
    }
    assert_eq!((not(0), not(1), not(-7)), (1, 0, 0));
}

#[test]
fn a_new_string_takes_its_length_word_and_its_characters() {
    for w in WIDTHS {
        let s = word(w);
        // exactly enough room, and one byte too few
        assert_eq!(concat(b"ab", b"c", s + 3, w), Ok((b"abc".to_vec(), 0)));
        let got = concat(b"ab", b"c", s + 2, w);
        assert_eq!(got, Err(Stop::OutOfMemory));
        assert_eq!(chr(65, s + 1, w), Ok((b"A".to_vec(), 0)));
        assert_eq!(chr(65, s, w), Err(Stop::OutOfMemory));
        // the range check comes before the room
        let got = substring(b"abc", 2, 5, 0, w);
        assert_eq!(got, Err(Stop::Fault(Fault::SubstringRange)));
        assert_eq!(substring(b"abc", 3, 0, s, w), Ok((vec![], 0)));
    }
}

#[test]
fn records_and_arrays_take_their_words() {
    for w in WIDTHS {
        let s = word(w);
        // a record: a word per field, and one for an empty record
        assert_eq!(alloc_record(3, 100, w), Ok(100 - 3 * s));
        assert_eq!(alloc_record(0, 100, w), Ok(100 - s));
        assert_eq!(alloc_record(0, s - 1, w), Err(Stop::OutOfMemory));
        // an array: its length word and a word per element
        assert_eq!(init_array(3, 100, w), Ok(100 - 4 * s));
        assert_eq!(init_array(0, s, w), Ok(0));
        assert_eq!(init_array_ptr(2, 3 * s, w), Ok(0));
        assert_eq!(init_array_ptr(2, 3 * s - 1, w), Err(Stop::OutOfMemory));
        // a negative length is a fault, whatever the room
        let neg = Err(Stop::Fault(Fault::NegativeSize));
        assert_eq!(init_array(-1, 0, w), neg);
        assert_eq!(init_array_ptr(i64::MIN, u64::MAX, w), neg);
        // a huge length runs out of memory; it does not overflow
        let got = init_array(i64::MAX, u64::MAX, w);
        assert_eq!(got, Err(Stop::OutOfMemory));
        let got = alloc_record(i64::MAX, u64::MAX, w);
        assert_eq!(got, Err(Stop::OutOfMemory));
    }
}

#[test]
fn input_and_output_go_through_io() {
    let mut io = Io::memory(b"ab".to_vec());
    print(&mut io, b"name? ");
    flush(&mut io);
    let w = Width::W64;
    assert_eq!(getchar(&mut io, 100, w), Ok((b"a".to_vec(), 100 - 9)));
    // no room for the string: the character is read all the same
    assert_eq!(getchar(&mut io, 8, w), Err(Stop::OutOfMemory));
    // at the end of the input, the empty string, every time
    assert_eq!(getchar(&mut io, 100, w), Ok((vec![], 100 - 8)));
    assert_eq!(getchar(&mut io, 100, w), Ok((vec![], 100 - 8)));
    print(&mut io, b"bye\n");
    assert_eq!(io.output(), b"name? bye\n");
    assert_eq!(exit(3), Stop::Exit(3));
}
