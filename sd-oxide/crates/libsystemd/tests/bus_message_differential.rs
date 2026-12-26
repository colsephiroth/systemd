// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the parser and reader of D-Bus messages
//! (`bus_message`). Each message goes through systemd v263's
//! `bus_message_from_malloc()` and its reading functions
//! (`tools/oracle/bus-oracle.c`, command `parse`) and through the Rust,
//! here in the test, and both print the same line: the error, or the
//! header as parsed and everything five passes over the body give. Every
//! difference fails.
//!
//! The messages: generated ones of random signatures in both byte
//! orders, with header fields of every kind including unknown ones; the
//! same with one to three mutations (bytes flipped and replaced, lengths
//! set to boundary values, truncation, extension, the byte order flag
//! turned); and the 20 files of upstream's fuzz corpus
//! `test/fuzz/fuzz-bus-message/`, as they are and mutated.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory with
//! tests; without it the test is skipped), `SD_ORACLE_CASES`,
//! `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, BusOracle, Rng};
use sd_libsystemd::bus_message::{parse, Basic, Message};
use sd_libsystemd::bus_message_builder::{AppendArgs, AppendVal, Arg, Builder};
use sd_verified::bus_signature;
use std::fmt::Write as _;
use std::path::PathBuf;

// ---- our side of the line ----

fn opt_hex(out: &mut String, label: &str, s: Option<&[u8]>) {
    match s {
        Some(s) => write!(out, " {label}={}", hex(s)).unwrap(),
        None => write!(out, " {label}=-").unwrap(),
    }
}

fn code<T>(r: &Result<T, i32>, ok: impl Fn(&T) -> i32) -> i32 {
    match r {
        Ok(v) => ok(v),
        Err(e) => -e,
    }
}

fn state(m: &Message, out: &mut String, planted: usize) {
    let (a, b) = (m.at_end(false), if planted == 3 { m.at_end(false) } else { m.at_end(true) });
    write!(out, " r={} n={} e={},{}", m.rindex, m.depth(), u8::from(a), u8::from(b)).unwrap();
}

fn dump(m: &mut Message, out: &mut String, planted: usize) -> Result<(), ()> {
    loop {
        let (t, contents) = match m.peek_type() {
            Err(e) => {
                write!(out, " !P{}", -e).unwrap();
                return Err(());
            }
            Ok(None) => return Ok(()),
            Ok(Some(v)) => v,
        };
        if matches!(t, b'a' | b'v' | b'r' | b'e') {
            write!(out, " {}{}[", t as char, contents.as_deref().map_or("-".to_owned(), hex)).unwrap();
            match m.enter_container(t, contents.as_deref()) {
                Ok(true) => {}
                r => {
                    write!(out, " !E{}", code(&r, |_| 0)).unwrap();
                    return Err(());
                }
            }
            dump(m, out, planted)?;
            if let Err(e) = m.exit_container() {
                write!(out, " !X{}", -e).unwrap();
                return Err(());
            }
            out.push_str(" ]");
        } else {
            // What the value was on the wire, for the planted bug.
            let raw = m.body_bytes().get(m.rindex.next_multiple_of(4)..).and_then(|b| b.get(..4)).map(<[u8]>::to_vec);
            match m.read_basic(t) {
                Ok(Some(v)) => {
                    if planted == 1 && t == b'b' && raw.is_some_and(|r| r.iter().map(|b| *b as u32).sum::<u32>() > 1) {
                        // "Only 0 and 1 are valid values", says the
                        // specification.
                        out.push_str(" !B-74");
                        return Err(());
                    }
                    if planted == 4 && matches!(v, Basic::Fd(j) if j as usize + 1 == m.n_fds) {
                        out.push_str(" !B-74");
                        return Err(());
                    }
                    write!(out, " {}:", t as char).unwrap();
                    match v {
                        Basic::Byte(x) => write!(out, "{x}"),
                        Basic::Bool(x) => write!(out, "{}", u8::from(x)),
                        Basic::U16(x) => write!(out, "{x}"),
                        Basic::U32(x) | Basic::Fd(x) => write!(out, "{x}"),
                        Basic::U64(x) => write!(out, "{x:x}"),
                        Basic::Str(sp) => write!(out, "{}", hex(m.body_span(sp))),
                    }
                    .unwrap();
                }
                r => {
                    write!(out, " !B{}", code(&r, |_| 0)).unwrap();
                    return Err(());
                }
            }
        }
    }
}

/// The line `bus-oracle parse` prints for this message. `planted` is a
/// bug to put into ours.
fn ours(blob: &[u8], n_fds: usize, ctrunc: bool, planted: usize) -> String {
    if planted == 2 && blob.get(3) == Some(&2) {
        // "Major protocol version": 1, says the specification.
        return "E-74".to_owned();
    }
    let mut m = match parse(blob.to_vec(), n_fds, ctrunc) {
        Ok(m) => m,
        Err(e) => return format!("E{}", -e),
    };
    if planted == 5 && m.error_message.is_some() {
        m.error_message = None;
        m.rewind(true);
    }
    let mut out = String::new();
    write!(
        out,
        "ok k={} f={} v={} e={} serial={} reply={}",
        m.kind,
        m.flags,
        m.version,
        if m.big { 'B' } else { 'l' },
        m.serial,
        m.reply_serial
    )
    .unwrap();
    opt_hex(&mut out, "path", m.header_span(m.path));
    opt_hex(&mut out, "iface", m.header_span(m.interface));
    opt_hex(&mut out, "member", m.header_span(m.member));
    opt_hex(&mut out, "errname", m.header_span(m.error_name));
    opt_hex(&mut out, "dest", m.header_span(m.destination));
    opt_hex(&mut out, "sender", m.header_span(m.sender));
    opt_hex(&mut out, "errmsg", m.error_message.map(|sp| m.body_span(sp)));
    opt_hex(&mut out, "sig", m.has_signature.then(|| m.signature(true)));
    write!(out, " fields={} body={}", m.fields_size, m.body_size).unwrap();
    state(&m, &mut out, planted);

    out.push_str(" |");
    let _ = dump(&mut m, &mut out, planted);
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    let _ = dump(&mut m, &mut out, planted);
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    for _ in 0..1000 {
        let r = code(&m.skip(None), |b| i32::from(*b));
        write!(out, " s{r}").unwrap();
        if r <= 0 {
            break;
        }
    }
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    let all = m.signature(true).to_vec();
    write!(out, " S{}", code(&m.skip(Some(&all)), |b| i32::from(*b))).unwrap();
    state(&m, &mut out, planted);

    write!(out, " | rw={}", u8::from(m.rewind(true))).unwrap();
    for _ in 0..1000 {
        let t = match m.peek_type() {
            Ok(Some((t, _))) => t,
            r => {
                write!(out, " p{}", code(&r, |_| 0)).unwrap();
                break;
            }
        };
        if !matches!(t, b'a' | b'v' | b'r' | b'e') {
            let r = code(&m.skip(None), |b| i32::from(*b));
            write!(out, " s{r}").unwrap();
            if r <= 0 {
                break;
            }
            continue;
        }
        let r = code(&m.enter_container(0, None), |b| i32::from(*b));
        write!(out, " a{r}").unwrap();
        if r <= 0 {
            break;
        }
        let r = code(&m.skip(None), |b| i32::from(*b));
        write!(out, " s{r}:{}", m.rindex).unwrap();
        let r = m.rewind(false);
        write!(out, " w{}:{}", u8::from(r), m.rindex).unwrap();
        for j in 0..1000 {
            let r = code(&m.skip(None), |b| i32::from(*b));
            if r <= 0 {
                write!(out, " s{j}:{r}").unwrap();
                break;
            }
        }
        let r = code(&m.exit_container(), |()| 1);
        write!(out, " x{r}").unwrap();
        if r < 0 {
            break;
        }
    }
    state(&m, &mut out, planted);
    out
}

// ---- messages ----

const BASIC: &[u8] = b"ybnqiuxtdsogh";
const STRINGS: &[&[u8]] = &[b"", b"a", b"hello", b"gr\xc3\xbc\xc3\x9f", b"\xe2\x82\xac", b"a\xffb", b"with\0nul", b"0123456789abcdef"];
const PATHS: &[&[u8]] = &[b"/", b"/a", b"/org/freedesktop/DBus", b"/a/b_c/d1", b"//", b"/a/", b"a", b"", b"/org/freedesktop/DBus/Local"];
const INTERFACES: &[&[u8]] = &[b"a.b", b"org.freedesktop.DBus", b"x.y.z9", b"a", b"a..b", b".a.b", b"a.1b", b"org.freedesktop.DBus.Local"];
const MEMBERS: &[&[u8]] = &[b"m", b"GetAll", b"_x1", b"1a", b"a.b", b"", b"a-b"];
const SERVICES: &[&[u8]] = &[b":1.42", b"a.b", b"org.freedesktop.DBus", b"a-b.c", b":1", b"a", b"org.freedesktop.DBus.Local", b":a.b"];
const SIGNATURES: &[&[u8]] = &[b"", b"s", b"a{sv}", b"(ii)", b"{ss}", b"a", b"(", b"ai(s)v", b"z"];

struct Writer {
    out: Vec<u8>,
    big: bool,
    n_fds: u32,
    /// One in this many values is written wrongly.
    sloppy: usize,
}

impl Writer {
    fn align(&mut self, a: usize) {
        while self.out.len() % a != 0 {
            self.out.push(0);
        }
    }

    fn u16(&mut self, v: u16) {
        self.align(2);
        self.out.extend_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn u32(&mut self, v: u32) {
        self.align(4);
        self.out.extend_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn u64(&mut self, v: u64) {
        self.align(8);
        self.out.extend_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn set_u32(&mut self, at: usize, v: u32) {
        self.out[at..at + 4].copy_from_slice(&if self.big { v.to_be_bytes() } else { v.to_le_bytes() });
    }

    fn string(&mut self, s: &[u8]) {
        self.u32(s.len() as u32);
        self.out.extend_from_slice(s);
        self.out.push(0);
    }

    fn signature(&mut self, s: &[u8]) {
        self.out.push(s.len() as u8);
        self.out.extend_from_slice(s);
        self.out.push(0);
    }

    /// Values for each type of `sig`.
    fn values(&mut self, rng: &mut Rng, sig: &[u8]) {
        if !bus_signature::is_valid(sig, true) {
            // Nothing can be read by such a signature; some bytes.
            self.out.extend_from_slice(&rng.bytes::<3>());
            return;
        }
        let mut i = 0;
        while i < sig.len() {
            let l = bus_signature::element_length(&sig[i..]).unwrap_or(1);
            self.value(rng, &sig[i..i + l]);
            i += l;
        }
    }

    /// A value of the single type `t`.
    fn value(&mut self, rng: &mut Rng, t: &[u8]) {
        let sloppy = rng.chance(self.sloppy);
        match t[0] {
            b'y' => self.out.push(rng.next() as u8),
            b'b' => {
                let v = if sloppy { *rng.pick::<u32>(&[&2, &256, &0xffff_ffff]) } else { rng.below(2) as u32 };
                self.u32(v);
            }
            b'n' | b'q' => self.u16(rng.next() as u16),
            b'i' | b'u' => self.u32(rng.next() as u32),
            b'x' | b't' | b'd' => self.u64(rng.next()),
            b'h' => {
                let v = if sloppy || self.n_fds == 0 { self.n_fds + rng.below(2) as u32 } else { rng.below(self.n_fds as usize) as u32 };
                self.u32(v);
            }
            b's' => self.string(if sloppy { rng.pick::<[u8]>(STRINGS) } else { rng.pick::<[u8]>(&STRINGS[..5]) }),
            b'o' => self.string(if sloppy { rng.pick::<[u8]>(PATHS) } else { rng.pick::<[u8]>(&PATHS[..4]) }),
            b'g' => self.signature(if sloppy { rng.pick::<[u8]>(SIGNATURES) } else { rng.pick::<[u8]>(&SIGNATURES[..5]) }),
            b'a' => {
                self.u32(0);
                let at = self.out.len() - 4;
                self.align(bus_signature::alignment(t[1]).unwrap_or(1));
                let start = self.out.len();
                for _ in 0..[0, 0, 1, 1, 2, 3, 5][rng.below(7)] {
                    self.value(rng, &t[1..]);
                }
                let mut len = (self.out.len() - start) as u32;
                if sloppy {
                    len = len.wrapping_add(*rng.pick::<u32>(&[&1, &4, &0xffff_ffff, &0x0400_0001, &8]));
                }
                self.set_u32(at, len);
            }
            b'v' => {
                let mut inner = Vec::new();
                if sloppy {
                    inner.extend_from_slice(rng.pick::<[u8]>(SIGNATURES));
                } else {
                    gen_single(rng, 2, false, &mut inner);
                }
                self.signature(&inner);
                self.values(rng, &inner);
            }
            b'(' | b'{' => {
                self.align(8);
                self.values(rng, &t[1..t.len() - 1]);
            }
            _ => self.out.push(rng.next() as u8),
        }
    }
}

fn gen_single(rng: &mut Rng, depth: usize, allow_dict: bool, out: &mut Vec<u8>) {
    let kind = if depth == 0 { 0 } else { rng.below(11) };
    match kind {
        0..=4 => out.push(BASIC[rng.below(BASIC.len())]),
        5 => out.push(b'v'),
        6 | 7 => {
            out.push(b'a');
            gen_single(rng, depth - 1, true, out);
        }
        8 | 9 => {
            out.push(b'(');
            for _ in 0..1 + rng.below(3) {
                gen_single(rng, depth - 1, false, out);
            }
            out.push(b')');
        }
        _ => {
            if allow_dict {
                out.push(b'{');
                out.push(BASIC[rng.below(BASIC.len())]);
                gen_single(rng, depth - 1, false, out);
                out.push(b'}');
            } else {
                out.push(b'd');
            }
        }
    }
}

struct Case {
    blob: Vec<u8>,
    n_fds: usize,
    ctrunc: bool,
}

fn gen_message(rng: &mut Rng) -> Case {
    let big = rng.chance(2);
    let n_fds = if rng.chance(3) { rng.below(4) } else { 0 };
    let sloppy = *rng.pick::<usize>(&[&1_000_000, &1_000_000, &1_000_000, &40, &8]);
    let odd = rng.chance(12);

    let mut signature = Vec::new();
    for _ in 0..rng.below(5) {
        let depth = 1 + rng.below(4);
        gen_single(rng, depth, false, &mut signature);
    }
    if odd && rng.chance(3) {
        signature = rng.pick::<[u8]>(SIGNATURES).to_vec();
    }
    let kind = if odd && rng.chance(3) { *rng.pick::<u8>(&[&0, &5, &200]) } else { 1 + rng.below(4) as u8 };
    if kind == 3 && rng.chance(2) {
        signature.insert(0, b's');
    }
    let mut body = Writer { out: Vec::new(), big, n_fds: n_fds as u32, sloppy };
    body.values(rng, &signature);
    let body = body.out;

    // The header fields, in a random order: those the type needs, some
    // others, and now and then one too many, one missing or one of a
    // kind nobody knows.
    let mut codes: Vec<u8> = match kind {
        1 => vec![1, 3],
        2 => vec![5],
        3 => vec![5, 4],
        4 => vec![1, 2, 3],
        _ => vec![],
    };
    for c in [1u8, 2, 3, 6, 7] {
        if !codes.contains(&c) && rng.chance(3) {
            codes.push(c);
        }
    }
    if !signature.is_empty() || rng.chance(4) {
        codes.push(8);
    }
    if n_fds > 0 || rng.chance(10) {
        codes.push(9);
    }
    for _ in 0..[0, 0, 0, 1, 2][rng.below(5)] {
        codes.push(10 + rng.below(246) as u8);
    }
    if odd {
        match rng.below(4) {
            0 if !codes.is_empty() => {
                let at = rng.below(codes.len());
                codes.remove(at);
            }
            1 if !codes.is_empty() => {
                let c = codes[rng.below(codes.len())];
                codes.push(c);
            }
            2 => codes.push(rng.below(10) as u8),
            _ => codes.push(rng.next() as u8),
        }
    }
    for i in (1..codes.len()).rev() {
        codes.swap(i, rng.below(i + 1));
    }

    let mut f = Writer { out: Vec::new(), big, n_fds: n_fds as u32, sloppy };
    for c in codes {
        f.align(8);
        f.out.push(c);
        let wrong = rng.chance(if sloppy < 100 { 12 } else { 200 });
        let (sig, strings): (&[u8], &[&[u8]]) = match c {
            1 => (b"o", PATHS),
            2 | 4 => (b"s", INTERFACES),
            3 => (b"s", MEMBERS),
            6 | 7 => (b"s", SERVICES),
            5 | 9 => (b"u", &[]),
            8 => (b"g", &[]),
            _ => (b"", &[]),
        };
        if wrong && c <= 9 {
            let s = rng.pick::<[u8]>(&[b"s", b"o", b"u", b"g", b"", b"ss", b"v"]);
            f.signature(s);
            f.values(rng, s);
        } else if !strings.is_empty() {
            f.signature(sig);
            let good = match c {
                1 => 4,
                2 | 4 => 3,
                3 => 4,
                _ => 4,
            };
            f.string(if wrong || sloppy < 100 && rng.chance(8) { rng.pick::<[u8]>(strings) } else { rng.pick::<[u8]>(&strings[..good]) });
        } else if c == 5 {
            f.signature(sig);
            f.u32(if wrong { 0 } else { 1 + rng.below(1000) as u32 });
        } else if c == 9 {
            f.signature(sig);
            f.u32(if wrong { rng.below(6) as u32 } else { n_fds as u32 });
        } else if c == 8 {
            f.signature(sig);
            f.signature(&signature);
        } else {
            // Not a known field: a value of any signature, at times one
            // that is no single type, with dict entries or sloppy.
            let mut s = Vec::new();
            match rng.below(6) {
                0 => s.extend_from_slice(rng.pick::<[u8]>(SIGNATURES)),
                1 => {
                    for _ in 0..rng.below(4) {
                        gen_single(rng, 2, true, &mut s);
                    }
                }
                2 => s.extend_from_slice(b"a{sv}"),
                _ => gen_single(rng, 3, false, &mut s),
            }
            f.signature(&s);
            f.sloppy = if rng.chance(4) { 6 } else { sloppy };
            if bus_signature::is_valid(&s, true) {
                f.values(rng, &s);
            }
            f.sloppy = sloppy;
        }
    }
    let fields = f.out;

    let mut m = Writer { out: Vec::new(), big, n_fds: 0, sloppy };
    m.out.extend_from_slice(&[if big { b'B' } else { b'l' }, kind, rng.below(8) as u8, if odd && rng.chance(2) { rng.below(4) as u8 } else { 1 }]);
    m.u32(body.len() as u32);
    m.u32(if odd && rng.chance(6) { 0 } else { 1 + rng.below(100_000) as u32 });
    m.u32(fields.len() as u32);
    m.out.extend_from_slice(&fields);
    m.align(8);
    m.out.extend_from_slice(&body);
    let ctrunc = rng.chance(if n_fds > 0 { 12 } else { 60 });
    let came = if rng.chance(if ctrunc { 2 } else { 25 }) { rng.below(5) } else { n_fds };
    Case { blob: m.out, n_fds: came, ctrunc }
}

fn mutate(rng: &mut Rng, blob: &mut Vec<u8>) {
    for _ in 0..[1, 1, 1, 2, 3][rng.below(5)] {
        if blob.is_empty() {
            blob.push(rng.next() as u8);
            continue;
        }
        // Half of them towards the end, where the body is.
        let at = if rng.chance(2) { blob.len() - 1 - rng.below(blob.len().div_ceil(3)) } else { rng.below(blob.len()) };
        match [0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 5, 5, 6, 7, 8, 9][rng.below(17)] {
            0 => blob[at] ^= 1 << rng.below(8),
            1 => blob[at] = rng.next() as u8,
            2 => blob[at] = *rng.pick::<u8>(&[&0, &1, &0xff, &b'a', &b'v', &b'(', &b'{', &b's', &b'g']),
            3 => blob.truncate(at),
            4 => {
                for _ in 0..1 + rng.below(9) {
                    blob.push(if rng.chance(2) { 0 } else { rng.next() as u8 });
                }
            }
            5 | 6 => {
                // A 32-bit value on a boundary: a length, most likely.
                let at = at & !3;
                if at + 4 <= blob.len() {
                    let big = blob[0] == b'B';
                    let old = if big { u32::from_be_bytes(blob[at..at + 4].try_into().unwrap()) } else { u32::from_le_bytes(blob[at..at + 4].try_into().unwrap()) };
                    let new = match rng.below(8) {
                        0 => 0,
                        1 => old.wrapping_add(1),
                        2 => old.wrapping_sub(1),
                        3 => old.wrapping_add(4),
                        4 => old.wrapping_add(8),
                        5 => 0xffff_ffff,
                        6 => 0x0400_0000 + rng.below(2) as u32,
                        _ => old.wrapping_sub(8),
                    };
                    blob[at..at + 4].copy_from_slice(&if big { new.to_be_bytes() } else { new.to_le_bytes() });
                }
            }
            7 => blob[0] = *rng.pick::<u8>(&[&b'l', &b'B', &b'b', &0]),
            8 => {
                blob.remove(at);
            }
            _ => blob.insert(at, if rng.chance(2) { 0 } else { rng.next() as u8 }),
        }
    }
}

fn corpus() -> Vec<Vec<u8>> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../test/fuzz/fuzz-bus-message");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())).map(|e| e.unwrap().path()).collect();
    files.sort();
    files.iter().map(|f| std::fs::read(f).unwrap()).collect()
}

fn command(c: &Case) -> String {
    format!("parse {} {} {}", hex(&c.blob), c.n_fds, u8::from(c.ctrunc))
}

/// What a line says happened, for the statistics.
fn tally(lines: &[String]) -> String {
    let rejected = lines.iter().filter(|l| l.starts_with('E')).count();
    let clean = lines.iter().filter(|l| l.starts_with("ok") && !l.contains(" !")).count();
    format!("{rejected} refused, {clean} read to the end, {} with an error while reading", lines.len() - rejected - clean)
}

fn generated(oracle: &BusOracle, mutated: bool) -> Vec<Case> {
    let mut rng = Rng(oracle.seed ^ if mutated { 0xb055_0002 } else { 0xb055_0001 });
    (0..oracle.cases)
        .map(|_| {
            let mut c = gen_message(&mut rng);
            if mutated {
                // Mostly from messages that are accepted as they are.
                for _ in 0..3 {
                    if parse(c.blob.clone(), c.n_fds, c.ctrunc).is_ok() {
                        break;
                    }
                    c = gen_message(&mut rng);
                }
                mutate(&mut rng, &mut c.blob);
            }
            c
        })
        .collect()
}

fn from_corpus(oracle: &BusOracle) -> (Vec<Case>, Vec<Case>) {
    let files = corpus();
    assert_eq!(files.len(), 20, "upstream's fuzz corpus has 20 files");
    let mut rng = Rng(oracle.seed ^ 0xb055_0003);
    let mut mutated = Vec::new();
    for f in &files {
        for _ in 0..(oracle.cases / 20).clamp(1, 400) {
            let mut blob = f.clone();
            mutate(&mut rng, &mut blob);
            mutated.push(Case { blob, n_fds: 0, ctrunc: false });
        }
    }
    (files.into_iter().map(|blob| Case { blob, n_fds: 0, ctrunc: false }).collect(), mutated)
}

fn compare(oracle: &BusOracle, what: &str, cases: &[Case]) {
    let commands: Vec<String> = cases.iter().map(command).collect();
    let lines: Vec<String> = cases.iter().map(|c| ours(&c.blob, c.n_fds, c.ctrunc, 0)).collect();
    eprintln!("{what}: {}", tally(&lines));
    oracle.compare(what, &commands, &lines);
}

#[test]
fn matches_upstream_on_generated_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let cases = generated(&oracle, false);
    let big = cases.iter().filter(|c| c.blob.first() == Some(&b'B')).count();
    eprintln!("generated messages: {big} of {} big endian", cases.len());
    compare(&oracle, "bus messages, generated", &cases);
}

#[test]
fn matches_upstream_on_mutated_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    compare(&oracle, "bus messages, mutated", &generated(&oracle, true));
}

#[test]
fn matches_upstream_on_its_fuzz_corpus() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let (files, mutated) = from_corpus(&oracle);
    compare(&oracle, "bus messages, fuzz corpus", &files);
    compare(&oracle, "bus messages, fuzz corpus mutated", &mutated);
}

/// The test of the test: each of these bugs, two of them rules of the
/// D-Bus specification that v263 does not follow, is noticed.
#[test]
fn notices_planted_bugs() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let cases = generated(&oracle, false);
    let commands: Vec<String> = cases.iter().map(command).collect();
    let mut found = Vec::new();
    for planted in 1..=5 {
        let lines: Vec<String> = cases.iter().map(|c| ours(&c.blob, c.n_fds, c.ctrunc, planted)).collect();
        found.push(oracle.count_differences(&commands, &lines));
    }
    eprintln!("planted bugs: differences per bug: {found:?}");
    assert!(found.iter().all(|n| *n > 0), "a planted bug went unnoticed: {found:?}");
}

// ---- the builder ----
//
// A build script is a sequence of calls that lay out a message:
// `bus-oracle build ...` runs them through v263 and prints the bytes, and
// `build_ours` runs the same through the Rust `Builder`. The two must
// print the identical line: the return code of each call, then the wire
// bytes once the message is sealed. Both sides then read the bytes v263
// built, through the parser, and must agree there too.

/// One operation of a build script.
#[derive(Clone)]
enum BOp {
    /// dest, path, iface, member (`sd_bus_message_new_method_call`).
    Call(Option<Vec<u8>>, Vec<u8>, Option<Vec<u8>>, Vec<u8>),
    /// dest, path, iface, member (`sd_bus_message_new_signal_to`).
    Signal(Option<Vec<u8>>, Vec<u8>, Vec<u8>, Vec<u8>),
    Return(u32),
    /// cookie, error name, optional message.
    Error(u32, Vec<u8>, Option<Vec<u8>>),
    /// cookie, optional destination (`bus->unique_name`), error name,
    /// optional message (`bus_message_new_synthetic_error`).
    Synth(u32, Option<Vec<u8>>, Vec<u8>, Option<Vec<u8>>),
    /// cookie, error name, formatted message
    /// (`sd_bus_message_new_method_errorf`).
    Errorf(u32, Vec<u8>, Vec<u8>),
    /// A numeric basic value: type and its bits.
    Num(u8, u64),
    /// A string/object-path/signature value: type and its bytes.
    Str(u8, Vec<u8>),
    /// Open a container: type (`a`, `v`, `r`, `e`) and contents.
    Open(u8, Vec<u8>),
    Close,
    /// `append_array`: element type and the laid-out bytes.
    Array(u8, Vec<u8>),
    Strv(Vec<Vec<u8>>),
    Seal(u32),
}

fn opt_field(s: &Option<Vec<u8>>) -> String {
    match s {
        Some(v) => hex(v),
        None => "-".to_owned(),
    }
}

/// The `bus-oracle build` command for a script.
fn oracle_cmd(ops: &[BOp]) -> String {
    let mut s = String::from("build");
    for op in ops {
        s.push(' ');
        match op {
            BOp::Call(d, p, i, m) => write!(s, "call:{},{},{},{}", hex(p), opt_field(i), hex(m), opt_field(d)),
            BOp::Signal(d, p, i, m) => write!(s, "signal:{},{},{},{}", hex(p), hex(i), hex(m), opt_field(d)),
            BOp::Return(c) => write!(s, "return:{c}"),
            BOp::Error(c, n, msg) => write!(s, "error:{c},{},{}", hex(n), opt_field(msg)),
            BOp::Synth(c, d, n, msg) => write!(s, "synth:{c},{},{},{}", opt_field(d), hex(n), opt_field(msg)),
            BOp::Errorf(c, n, msg) => write!(s, "errorf:{c},{},{}", hex(n), hex(msg)),
            BOp::Num(t, v) => write!(s, "A{}:{v}", *t as char),
            BOp::Str(t, v) => write!(s, "A{}:{}", *t as char, hex(v)),
            BOp::Open(t, c) => write!(s, "O{}:{}", *t as char, hex(c)),
            BOp::Close => write!(s, "X"),
            BOp::Array(t, d) => write!(s, "arr:{},{}", hex(&[*t]), hex(d)),
            BOp::Strv(l) => {
                s.push_str("strv:");
                for (j, e) in l.iter().enumerate() {
                    if j > 0 {
                        s.push(',');
                    }
                    s.push_str(&hex(e));
                }
                Ok(())
            }
            BOp::Seal(c) => write!(s, "seal:{c}"),
        }
        .unwrap();
    }
    s
}

fn bcode(r: &Result<(), i32>) -> i32 {
    match r {
        Ok(()) => 0,
        Err(e) => -e,
    }
}

/// The line the Rust `Builder` prints for a script, in the same shape as
/// `bus-oracle build`. `big` is the byte order the `Builder` is created
/// with (the oracle always builds little-endian).
fn build_ours(big: bool, ops: &[BOp]) -> String {
    let mut out = String::new();
    let mut b: Option<Builder> = None;
    let mut sealed = false;
    let mut failed = false;
    for (k, op) in ops.iter().enumerate() {
        if k > 0 {
            out.push(' ');
        }
        let code = match b.as_mut() {
            None => {
                // The first op makes the message.
                let made = match op {
                    BOp::Call(d, p, i, m) => Builder::new_method_call(big, d.as_deref(), p, i.as_deref(), m),
                    BOp::Signal(d, p, i, m) => Builder::new_signal_to(big, d.as_deref(), p, i, m),
                    BOp::Return(c) => Builder::new_method_return(big, *c),
                    BOp::Error(c, n, msg) => Builder::new_method_error(big, *c, n, msg.as_deref()),
                    BOp::Synth(c, d, n, msg) => Builder::new_synthetic_error(big, *c, d.as_deref(), n, msg.as_deref()),
                    BOp::Errorf(c, n, msg) => Builder::new_method_errorf(big, *c, n, msg),
                    _ => Err(22),
                };
                match made {
                    Ok(x) => {
                        b = Some(x);
                        0
                    }
                    Err(e) => -e,
                }
            }
            Some(bb) => match op {
                BOp::Num(t, v) => bcode(&bb.append_basic(*t, Arg::Num(*v))),
                BOp::Str(t, v) => bcode(&bb.append_basic(*t, Arg::Str(v))),
                BOp::Open(t, c) => bcode(&bb.open_container(*t, c)),
                BOp::Close => bcode(&bb.close_container()),
                BOp::Array(t, d) => bcode(&bb.append_array(*t, d)),
                BOp::Strv(l) => bcode(&bb.append_strv(l)),
                BOp::Seal(c) => {
                    let r = bb.seal(*c);
                    if r.is_ok() {
                        sealed = true;
                    }
                    bcode(&r)
                }
                // A constructor after the first is not a build op.
                _ => -22,
            },
        };
        write!(out, "{code}").unwrap();
        if code < 0 {
            failed = true;
            break;
        }
    }
    out.push_str(" | ");
    if sealed && !failed {
        match b {
            Some(bb) => out.push_str(&hex(&bb.into_blob())),
            None => out.push('E'),
        }
    } else {
        out.push('E');
    }
    out
}

// Valid header-field strings and body values, so every op succeeds.
const B_PATHS: &[&[u8]] = &[b"/", b"/a", b"/org/freedesktop/DBus", b"/a/b_c/d1"];
const B_IFACES: &[&[u8]] = &[b"a.b", b"org.freedesktop.DBus", b"x.y.z9"];
const B_MEMBERS: &[&[u8]] = &[b"m", b"GetAll", b"_x1"];
const B_SERVICES: &[&[u8]] = &[b":1.42", b"a.b", b"org.freedesktop.DBus"];
const B_STRINGS: &[&[u8]] = &[b"", b"a", b"hello", b"gr\xc3\xbc\xc3\x9f", b"\xe2\x82\xac"];
const B_SIGS: &[&[u8]] = &[b"", b"s", b"u", b"a{sv}", b"(ii)", b"ai"];

/// A single complete type with no file descriptor in it, so every value
/// the builder lays out is supported (`h` is not ported).
fn gen_single_nofd(rng: &mut Rng, depth: usize, allow_dict: bool) -> Vec<u8> {
    for _ in 0..64 {
        let mut s = Vec::new();
        gen_single(rng, depth, allow_dict, &mut s);
        if !s.contains(&b'h') {
            return s;
        }
    }
    vec![b'y']
}

/// Emit the ops for one value of the single complete type `t`.
fn emit_value(rng: &mut Rng, t: &[u8], ops: &mut Vec<BOp>, depth: usize) {
    match t[0] {
        b'y' => ops.push(BOp::Num(b'y', rng.next() & 0xff)),
        b'b' => ops.push(BOp::Num(b'b', rng.below(2) as u64)),
        b'n' | b'q' => ops.push(BOp::Num(t[0], rng.next() & 0xffff)),
        b'i' | b'u' => ops.push(BOp::Num(t[0], rng.next() & 0xffff_ffff)),
        b'x' | b't' | b'd' => ops.push(BOp::Num(t[0], rng.next())),
        b's' => ops.push(BOp::Str(b's', rng.pick::<[u8]>(B_STRINGS).to_vec())),
        b'o' => ops.push(BOp::Str(b'o', rng.pick::<[u8]>(B_PATHS).to_vec())),
        b'g' => ops.push(BOp::Str(b'g', rng.pick::<[u8]>(B_SIGS).to_vec())),
        b'a' => {
            let elem = &t[1..];
            ops.push(BOp::Open(b'a', elem.to_vec()));
            for _ in 0..[0, 0, 1, 1, 2, 3][rng.below(6)] {
                if elem[0] == b'{' {
                    let inner = &elem[1..elem.len() - 1];
                    ops.push(BOp::Open(b'e', inner.to_vec()));
                    emit_value(rng, &inner[..1], ops, depth);
                    emit_value(rng, &inner[1..], ops, depth);
                    ops.push(BOp::Close);
                } else {
                    emit_value(rng, elem, ops, depth);
                }
            }
            ops.push(BOp::Close);
        }
        b'(' => {
            let inner = &t[1..t.len() - 1];
            ops.push(BOp::Open(b'r', inner.to_vec()));
            emit_seq(rng, inner, ops, depth);
            ops.push(BOp::Close);
        }
        b'v' => {
            let s = if depth == 0 { vec![b'y'] } else { gen_single_nofd(rng, 2, false) };
            ops.push(BOp::Open(b'v', s.clone()));
            emit_value(rng, &s, ops, depth.saturating_sub(1));
            ops.push(BOp::Close);
        }
        _ => ops.push(BOp::Num(b'y', 0)),
    }
}

/// Emit the ops for a sequence of complete types.
fn emit_seq(rng: &mut Rng, types: &[u8], ops: &mut Vec<BOp>, depth: usize) {
    let mut i = 0;
    while i < types.len() {
        let l = bus_signature::element_length(&types[i..]).unwrap_or(1);
        emit_value(rng, &types[i..i + l], ops, depth);
        i += l;
    }
}

fn gen_build(rng: &mut Rng, arrays: bool) -> Vec<BOp> {
    let mut ops = Vec::new();
    let kind = rng.below(4);
    let dest = if rng.chance(3) { Some(rng.pick::<[u8]>(B_SERVICES).to_vec()) } else { None };
    match kind {
        0 => {
            let iface = if rng.chance(2) { Some(rng.pick::<[u8]>(B_IFACES).to_vec()) } else { None };
            ops.push(BOp::Call(dest, rng.pick::<[u8]>(B_PATHS).to_vec(), iface, rng.pick::<[u8]>(B_MEMBERS).to_vec()));
        }
        1 => ops.push(BOp::Signal(
            dest,
            rng.pick::<[u8]>(B_PATHS).to_vec(),
            rng.pick::<[u8]>(B_IFACES).to_vec(),
            rng.pick::<[u8]>(B_MEMBERS).to_vec(),
        )),
        2 => ops.push(BOp::Return(1 + rng.below(100_000) as u32)),
        _ => {
            let msg = if rng.chance(2) { Some(rng.pick::<[u8]>(B_STRINGS).to_vec()) } else { None };
            ops.push(BOp::Error(1 + rng.below(100_000) as u32, rng.pick::<[u8]>(B_IFACES).to_vec(), msg));
        }
    }

    emit_body(rng, &mut ops, arrays);
    ops.push(BOp::Seal(1 + rng.below(100_000) as u32));
    ops
}

/// The body of a build script: now and then an append_array or
/// append_strv, else a generated run of values of random single types.
/// `arrays` allows the `append_array` branch; when false the body uses
/// only `append_strv` and `append_basic`, whose values and lengths are
/// all laid out by the builder in its byte order (`append_array` copies
/// the caller's bytes verbatim, so its element values are not comparable
/// across byte orders).
fn emit_body(rng: &mut Rng, ops: &mut Vec<BOp>, arrays: bool) {
    if arrays && rng.chance(6) {
        let t = *rng.pick::<u8>(&[&b'y', &b'n', &b'q', &b'i', &b'u', &b'x', &b't', &b'd']);
        let k = bus_signature::size(t).unwrap_or(1);
        let mut data = Vec::new();
        for _ in 0..(rng.below(4) * k) {
            data.push(rng.next() as u8);
        }
        ops.push(BOp::Array(t, data));
    } else if rng.chance(6) {
        let mut l = Vec::new();
        for _ in 0..rng.below(4) {
            l.push(rng.pick::<[u8]>(B_STRINGS).to_vec());
        }
        ops.push(BOp::Strv(l));
    } else {
        let mut sig = Vec::new();
        for _ in 0..rng.below(4) {
            let depth = 1 + rng.below(3);
            sig.extend_from_slice(&gen_single_nofd(rng, depth, false));
        }
        emit_seq(rng, &sig, ops, 3);
    }
}

/// A build script for the error constructors modelled with their strings:
/// `bus_message_new_synthetic_error` and `sd_bus_message_new_method_errorf`.
fn gen_error_build(rng: &mut Rng, arrays: bool) -> Vec<BOp> {
    let mut ops = Vec::new();
    // Error names are interface-shaped (`interface_name_is_valid`).
    let name = rng.pick::<[u8]>(B_IFACES).to_vec();
    if rng.chance(2) {
        // A synthetic error: the cookie may be 0, the destination
        // (`bus->unique_name`) and the message are each present or not.
        let cookie = if rng.chance(4) { 0 } else { 1 + rng.below(100_000) as u32 };
        let dest = if rng.chance(2) { Some(rng.pick::<[u8]>(B_SERVICES).to_vec()) } else { None };
        let msg = if rng.chance(2) { Some(rng.pick::<[u8]>(B_STRINGS).to_vec()) } else { None };
        ops.push(BOp::Synth(cookie, dest, name, msg));
    } else {
        let msg = rng.pick::<[u8]>(B_STRINGS).to_vec();
        ops.push(BOp::Errorf(1 + rng.below(100_000) as u32, name, msg));
    }
    emit_body(rng, &mut ops, arrays);
    ops.push(BOp::Seal(1 + rng.below(100_000) as u32));
    ops
}

/// The hex blob at the end of a `build`/`build_ours` line, as a `Case` for
/// the parser, or `None` if the build failed.
fn blob_of(line: &str) -> Option<Case> {
    let tail = line.rsplit(" | ").next()?;
    let hexpart = tail.strip_prefix('x')?;
    let mut blob = Vec::with_capacity(hexpart.len() / 2);
    let mut i = 0;
    while i + 2 <= hexpart.len() {
        blob.push(u8::from_str_radix(&hexpart[i..i + 2], 16).unwrap());
        i += 2;
    }
    Some(Case { blob, n_fds: 0, ctrunc: false })
}

#[test]
fn matches_upstream_on_built_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0004);
    let scripts: Vec<Vec<BOp>> = (0..oracle.cases).map(|_| gen_build(&mut rng, true)).collect();
    let commands: Vec<String> = scripts.iter().map(|s| oracle_cmd(s)).collect();
    let ours: Vec<String> = scripts.iter().map(|s| build_ours(false, s)).collect();
    let sealed = ours.iter().filter(|l| l.contains(" | x")).count();
    eprintln!("built messages: {sealed} of {} sealed and serialized", ours.len());
    oracle.compare("bus messages, built", &commands, &ours);
}

#[test]
fn built_messages_read_back() {
    // Each side reads the message v263 built: feed those bytes through the
    // parser on both sides and compare, as the `parse` tests do.
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0005);
    let scripts: Vec<Vec<BOp>> = (0..oracle.cases).map(|_| gen_build(&mut rng, true)).collect();
    let build_commands: Vec<String> = scripts.iter().map(|s| oracle_cmd(s)).collect();
    let built = oracle.run(&build_commands.iter().map(|c| format!("{c}\n")).collect::<String>());
    assert_eq!(built.len(), build_commands.len());
    let cases: Vec<Case> = built.iter().filter_map(|l| blob_of(l)).collect();
    eprintln!("read-back: {} of {} messages sealed", cases.len(), scripts.len());
    compare(&oracle, "bus messages, built then read", &cases);
}

// ---- error constructors ----

#[test]
fn matches_upstream_on_error_constructors() {
    // bus_message_new_synthetic_error and sd_bus_message_new_method_errorf,
    // built with the same strings on both sides: byte-identical bytes.
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0006);
    let scripts: Vec<Vec<BOp>> = (0..oracle.cases).map(|_| gen_error_build(&mut rng, true)).collect();
    let commands: Vec<String> = scripts.iter().map(|s| oracle_cmd(s)).collect();
    let ours: Vec<String> = scripts.iter().map(|s| build_ours(false, s)).collect();
    let synth = scripts.iter().filter(|s| matches!(s.first(), Some(BOp::Synth(..)))).count();
    let sealed = ours.iter().filter(|l| l.contains(" | x")).count();
    eprintln!("error messages: {synth} synthetic, {} errorf, {sealed} sealed", scripts.len() - synth);
    oracle.compare("bus error messages, built", &commands, &ours);
}

#[test]
fn built_error_messages_read_back() {
    // Each side reads v263's synthetic/errorf bytes.
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0007);
    let scripts: Vec<Vec<BOp>> = (0..oracle.cases).map(|_| gen_error_build(&mut rng, true)).collect();
    let build_commands: Vec<String> = scripts.iter().map(|s| oracle_cmd(s)).collect();
    let built = oracle.run(&build_commands.iter().map(|c| format!("{c}\n")).collect::<String>());
    assert_eq!(built.len(), build_commands.len());
    let cases: Vec<Case> = built.iter().filter_map(|l| blob_of(l)).collect();
    eprintln!("error read-back: {} of {} sealed", cases.len(), scripts.len());
    compare(&oracle, "bus error messages, built then read", &cases);
}

#[test]
fn matches_upstream_on_errno_constructors() {
    // sd_bus_message_new_method_errno / _errnof derive the error name from
    // an errno (sd_bus_error_set_errno, outside bus-message.c). v263 builds
    // the message; we read its reply cookie, error name and message out
    // with our own reader, rebuild from those with our constructor, and
    // must get byte-identical bytes. Each side then reads v263's bytes too.
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0008);
    // A spread of errnos: const-translated, dynamically named and unknown.
    const ERRNOS: &[i32] = &[1, 2, 5, 11, 12, 13, 22, 28, 38, 61, 95, 110, 111, 125, 200];
    let mut commands = Vec::new();
    let mut errnof = Vec::new();
    for _ in 0..oracle.cases {
        let cookie = 1 + rng.below(100_000) as u32;
        let e = ERRNOS[rng.below(ERRNOS.len())];
        if rng.chance(2) {
            let msg = rng.pick::<[u8]>(B_STRINGS);
            commands.push(format!("build errnof:{cookie},{e},{} seal:{cookie}", hex(msg)));
            errnof.push(true);
        } else {
            commands.push(format!("build errno:{cookie},{e} seal:{cookie}"));
            errnof.push(false);
        }
    }
    let built = oracle.run(&commands.iter().map(|c| format!("{c}\n")).collect::<String>());
    assert_eq!(built.len(), commands.len());

    let mut rebuilt = 0;
    let mut cases: Vec<Case> = Vec::new();
    for (i, line) in built.iter().enumerate() {
        let Some(case) = blob_of(line) else { continue };
        // Read v263's message with our reader.
        let Ok(m) = parse(case.blob.clone(), 0, false) else { continue };
        let Some(name) = m.header_span(m.error_name).map(<[u8]>::to_vec) else { continue };
        let cookie = m.reply_serial;
        let message = m.error_message.map(|sp| m.body_span(sp).to_vec());
        // Rebuild from the strings and compare the bytes.
        let built_again = if errnof[i] {
            Builder::new_method_errnof(false, cookie, &name, message.as_deref().unwrap_or(b""))
        } else {
            Builder::new_method_errno(false, cookie, &name, message.as_deref())
        };
        let mut b = built_again.expect("our errno constructor builds");
        b.seal(cookie).expect("seal");
        assert_eq!(b.into_blob(), case.blob, "errno rebuild differs at case {i}: {}", commands[i]);
        rebuilt += 1;
        cases.push(case);
    }
    eprintln!("errno constructors: {rebuilt} of {} rebuilt byte-identically", commands.len());
    assert!(rebuilt > 0, "no errno messages were produced");
    // Each side reads v263's bytes.
    compare(&oracle, "bus errno messages, built then read", &cases);
}

// ---- big-endian output ----
//
// v263's builder marshals native-endian only (its append path writes host
// byte order, and bus_message_remarshal() rebuilds native too), so there is
// no v263 big-endian build to compare bytes against on a little-endian
// host. Instead we build big-endian with our Builder and let v263's reader
// (the `parse` command) read it: v263 must decode our big-endian message to
// exactly the same values it decodes our (byte-identical-to-v263)
// little-endian build to, and our own reader must agree.

#[test]
fn matches_upstream_on_big_endian_built_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_0009);
    // A mix of ordinary and error-constructor scripts.
    let scripts: Vec<Vec<BOp>> =
        (0..oracle.cases).map(|_| if rng.chance(3) { gen_error_build(&mut rng, false) } else { gen_build(&mut rng, false) }).collect();

    // Build each script little-endian and big-endian with our Builder.
    let le: Vec<String> = scripts.iter().map(|s| build_ours(false, s)).collect();
    let be: Vec<String> = scripts.iter().map(|s| build_ours(true, s)).collect();

    // The sealed pairs, as blobs.
    let mut le_blobs: Vec<Case> = Vec::new();
    let mut be_blobs: Vec<Case> = Vec::new();
    for (l, b) in le.iter().zip(&be) {
        if let (Some(lc), Some(bc)) = (blob_of(l), blob_of(b)) {
            assert_eq!(bc.blob.first(), Some(&b'B'), "a big-endian build is not marked B");
            assert_eq!(lc.blob.first(), Some(&b'l'), "a little-endian build is not marked l");
            le_blobs.push(lc);
            be_blobs.push(bc);
        }
    }
    eprintln!("big-endian: {} of {} sealed in both orders", be_blobs.len(), scripts.len());
    assert!(!be_blobs.is_empty());

    // (1) v263 reads our big-endian bytes, and our reader agrees.
    compare(&oracle, "bus messages, big endian built then read", &be_blobs);

    // (2) v263 decodes our big-endian message to the same values as our
    // little-endian build (which is byte-identical to v263's own build),
    // once the endian marker in the parse line is normalised.
    let le_cmd: String = le_blobs.iter().map(|c| format!("{}\n", command(c))).collect();
    let be_cmd: String = be_blobs.iter().map(|c| format!("{}\n", command(c))).collect();
    let le_parsed = oracle.run(&le_cmd);
    let be_parsed = oracle.run(&be_cmd);
    assert_eq!(le_parsed.len(), be_parsed.len());
    let mut diffs = 0;
    for (i, (lp, bp)) in le_parsed.iter().zip(&be_parsed).enumerate() {
        if lp.replacen(" e=l ", " e=X ", 1) != bp.replacen(" e=B ", " e=X ", 1) {
            diffs += 1;
            if diffs <= 10 {
                eprintln!("big-endian value mismatch at {i}:\nLE: {lp}\nBE: {bp}");
            }
        }
    }
    assert_eq!(diffs, 0, "{diffs} big-endian messages decode to different values than little-endian");
}

// ---- append by a type string ----
//
// sd_bus_message_append()/appendv() lay out a body from a signature and a
// list of values: `bus-oracle append SIG TOK...` runs the real variadic
// sd_bus_message_append() through v263 (a va_list built with libffi) and
// prints the bytes, and `append_ours` runs our Builder::appendv() with the
// same values handed over in an AppendArgs. The two must print the
// identical line (the append return, the seal return, then the wire bytes),
// and each side reads back what v263 built. A plan is one random signature
// and the values its walk consumes, generated together so both sides agree
// on what goes where.

/// A generated append: a signature and the values its walk consumes, in the
/// three streams AppendArgs holds (basic values, array counts, variant
/// signatures), plus the oracle's flat token list in walk order.
struct AppendPlan {
    sig: Vec<u8>,
    tokens: Vec<String>,
    values: Vec<AppendVal>,
    counts: Vec<u32>,
    variants: Vec<Vec<u8>>,
}

fn clone_val(v: &AppendVal) -> AppendVal {
    match v {
        AppendVal::Num(n) => AppendVal::Num(*n),
        AppendVal::Str(s) => AppendVal::Str(s.clone()),
    }
}

/// Walk a sequence of complete types the way append does, picking a value
/// for each basic type, a count for each array and an inner signature for
/// each variant, and recording the oracle token and the AppendArgs stream
/// entry for each (the writer's twin of the reader's value generation).
fn plan_seq(rng: &mut Rng, types: &[u8], plan: &mut AppendPlan, depth: usize) {
    let mut i = 0;
    while i < types.len() {
        let l = bus_signature::element_length(&types[i..]).unwrap_or(1);
        match types[i] {
            b'y' => {
                let v = rng.next() & 0xff;
                plan.values.push(AppendVal::Num(v));
                plan.tokens.push(format!("w:{:08x}", v as u32));
            }
            b'b' => {
                let v = rng.below(2) as u64;
                plan.values.push(AppendVal::Num(v));
                plan.tokens.push(format!("w:{:08x}", v as u32));
            }
            b'n' | b'q' => {
                let v = rng.next() & 0xffff;
                plan.values.push(AppendVal::Num(v));
                plan.tokens.push(format!("w:{:08x}", v as u32));
            }
            b'i' | b'u' => {
                let v = rng.next() & 0xffff_ffff;
                plan.values.push(AppendVal::Num(v));
                plan.tokens.push(format!("w:{:08x}", v as u32));
            }
            b'x' | b't' => {
                let v = rng.next();
                plan.values.push(AppendVal::Num(v));
                plan.tokens.push(format!("q:{v:016x}"));
            }
            b'd' => {
                // A finite double, so its bits survive the ffi double
                // register bit-for-bit (a signalling NaN might not).
                let mut bits = rng.next();
                let mut dv = f64::from_bits(bits);
                if !dv.is_finite() {
                    dv = (rng.next() % 1000) as f64;
                    bits = dv.to_bits();
                }
                plan.values.push(AppendVal::Num(bits));
                plan.tokens.push(format!("d:{bits:016x}"));
            }
            b's' => {
                let s = rng.pick::<[u8]>(B_STRINGS).to_vec();
                plan.tokens.push(format!("s:{}", hex(&s)));
                plan.values.push(AppendVal::Str(s));
            }
            b'o' => {
                let s = rng.pick::<[u8]>(B_PATHS).to_vec();
                plan.tokens.push(format!("s:{}", hex(&s)));
                plan.values.push(AppendVal::Str(s));
            }
            b'g' => {
                let s = rng.pick::<[u8]>(B_SIGS).to_vec();
                plan.tokens.push(format!("s:{}", hex(&s)));
                plan.values.push(AppendVal::Str(s));
            }
            b'a' => {
                let elem = &types[i + 1..i + l];
                let count = [0u32, 0, 1, 1, 2, 3][rng.below(6)];
                plan.counts.push(count);
                plan.tokens.push(format!("c:{count:08x}"));
                for _ in 0..count {
                    plan_seq(rng, elem, plan, depth);
                }
            }
            b'(' | b'{' => {
                let inner = &types[i + 1..i + l - 1];
                plan_seq(rng, inner, plan, depth);
            }
            b'v' => {
                let s = if depth == 0 { vec![b'y'] } else { gen_single_nofd(rng, 2, false) };
                plan.tokens.push(format!("v:{}", hex(&s)));
                plan.variants.push(s.clone());
                plan_seq(rng, &s, plan, depth.saturating_sub(1));
            }
            _ => {}
        }
        i += l;
    }
}

fn gen_append_plan(rng: &mut Rng) -> AppendPlan {
    let mut sig = Vec::new();
    for _ in 0..rng.below(4) {
        let depth = 1 + rng.below(3);
        sig.extend_from_slice(&gen_single_nofd(rng, depth, false));
    }
    let mut plan = AppendPlan { sig: sig.clone(), tokens: Vec::new(), values: Vec::new(), counts: Vec::new(), variants: Vec::new() };
    plan_seq(rng, &sig, &mut plan, 3);
    plan
}

/// The `bus-oracle append` command for a plan.
fn append_cmd(plan: &AppendPlan) -> String {
    let mut s = String::from("append ");
    if plan.sig.is_empty() {
        s.push('-');
    } else {
        // A signature is ASCII type characters, with no spaces.
        s.push_str(std::str::from_utf8(&plan.sig).expect("signature is ASCII"));
    }
    for tok in &plan.tokens {
        s.push(' ');
        s.push_str(tok);
    }
    s
}

/// The line our `Builder::appendv()` prints for a plan, in the same shape
/// as `bus-oracle append`. `big` is the byte order the `Builder` is created
/// with (the oracle always appends little-endian).
fn append_ours(big: bool, plan: &AppendPlan) -> String {
    let mut out = String::new();
    let mut b = Builder::new_method_call(big, None, b"/", None, b"x").expect("base method call");
    let mut args =
        AppendArgs::new(plan.values.iter().map(clone_val).collect(), plan.counts.clone(), plan.variants.clone());
    let r_app = match b.appendv(&plan.sig, &mut args) {
        Ok(n) => n,
        Err(e) => -e,
    };
    write!(out, "{r_app}").unwrap();
    if r_app < 0 {
        out.push_str(" | E");
        return out;
    }
    let r_seal = match b.seal(1) {
        Ok(()) => 0,
        Err(e) => -e,
    };
    write!(out, " {r_seal} | ").unwrap();
    if r_seal < 0 {
        out.push('E');
    } else {
        out.push_str(&hex(&b.into_blob()));
    }
    out
}

#[test]
fn matches_upstream_on_appended_messages() {
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_000a);
    let plans: Vec<AppendPlan> = (0..oracle.cases).map(|_| gen_append_plan(&mut rng)).collect();
    let commands: Vec<String> = plans.iter().map(append_cmd).collect();
    let ours: Vec<String> = plans.iter().map(|p| append_ours(false, p)).collect();
    let sealed = ours.iter().filter(|l| l.contains(" | x")).count();
    let containers =
        plans.iter().filter(|p| !p.counts.is_empty() || !p.variants.is_empty() || p.sig.contains(&b'(')).count();
    eprintln!("appended messages: {sealed} of {} sealed, {containers} with containers", ours.len());
    oracle.compare("bus messages, appended", &commands, &ours);
}

#[test]
fn appended_messages_read_back() {
    // Each side reads the message v263 appended, as the parse tests do.
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_000b);
    let plans: Vec<AppendPlan> = (0..oracle.cases).map(|_| gen_append_plan(&mut rng)).collect();
    let commands: Vec<String> = plans.iter().map(append_cmd).collect();
    let built = oracle.run(&commands.iter().map(|c| format!("{c}\n")).collect::<String>());
    assert_eq!(built.len(), commands.len());
    let cases: Vec<Case> = built.iter().filter_map(|l| blob_of(l)).collect();
    eprintln!("append read-back: {} of {} sealed", cases.len(), plans.len());
    compare(&oracle, "bus messages, appended then read", &cases);
}

#[test]
fn matches_upstream_on_big_endian_appended_messages() {
    // v263 appends native-endian only, so there is no v263 big-endian build
    // to compare bytes against; instead v263's reader must decode our
    // big-endian append to the same values as our little-endian one (which
    // is byte-identical to v263's own append), and our reader must agree.
    let Some(oracle) = BusOracle::from_env(20000) else { return };
    let mut rng = Rng(oracle.seed ^ 0xb055_000c);
    let plans: Vec<AppendPlan> = (0..oracle.cases).map(|_| gen_append_plan(&mut rng)).collect();
    let le: Vec<String> = plans.iter().map(|p| append_ours(false, p)).collect();
    let be: Vec<String> = plans.iter().map(|p| append_ours(true, p)).collect();
    let mut le_blobs: Vec<Case> = Vec::new();
    let mut be_blobs: Vec<Case> = Vec::new();
    for (l, b) in le.iter().zip(&be) {
        if let (Some(lc), Some(bc)) = (blob_of(l), blob_of(b)) {
            assert_eq!(bc.blob.first(), Some(&b'B'), "a big-endian append is not marked B");
            assert_eq!(lc.blob.first(), Some(&b'l'), "a little-endian append is not marked l");
            le_blobs.push(lc);
            be_blobs.push(bc);
        }
    }
    eprintln!("big-endian appended: {} of {} sealed in both orders", be_blobs.len(), plans.len());
    assert!(!be_blobs.is_empty());

    // (1) v263 reads our big-endian bytes, and our reader agrees.
    compare(&oracle, "bus messages, big endian appended then read", &be_blobs);

    // (2) v263 decodes big-endian to the same values as little-endian.
    let le_cmd: String = le_blobs.iter().map(|c| format!("{}\n", command(c))).collect();
    let be_cmd: String = be_blobs.iter().map(|c| format!("{}\n", command(c))).collect();
    let le_parsed = oracle.run(&le_cmd);
    let be_parsed = oracle.run(&be_cmd);
    assert_eq!(le_parsed.len(), be_parsed.len());
    let mut diffs = 0;
    for (i, (lp, bp)) in le_parsed.iter().zip(&be_parsed).enumerate() {
        if lp.replacen(" e=l ", " e=X ", 1) != bp.replacen(" e=B ", " e=X ", 1) {
            diffs += 1;
            if diffs <= 10 {
                eprintln!("big-endian append value mismatch at {i}:\nLE: {lp}\nBE: {bp}");
            }
        }
    }
    assert_eq!(diffs, 0, "{diffs} big-endian appends decode to different values than little-endian");
}
