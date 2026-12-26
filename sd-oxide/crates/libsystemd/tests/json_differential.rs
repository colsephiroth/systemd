// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of the JSON text layer (`sd_verified::json`):
//! generated and mutated texts go into systemd v263's `sd_json_parse()`
//! through `tools/oracle/json-oracle.c`, and what it parsed back out
//! through `sd_json_variant_format()` with seven sets of flags; the Rust
//! does the same here in the test, and every difference fails. Compared
//! are the return value, the line and column of where reading stopped,
//! and every byte of the formatted text.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory with
//! tests; without it the test is skipped), `SD_ORACLE_CASES`,
//! `SD_ORACLE_SEED`, `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, BusOracle, Rng};
use sd_verified::json::{self, JsonType, Variant};
use sd_verified::json_stream;

/// The flags the oracle formats with, in its order. The three with
/// `FORMAT_COLOR` compare the exact ANSI colour sequences; the oracle runs
/// with `SYSTEMD_COLORS=16`, so its `ansi_*()` emit the base-16 escapes.
const FORMATS: &[u32] = &[
    0,
    json::FORMAT_NEWLINE,
    json::FORMAT_PRETTY,
    json::FORMAT_SSE,
    json::FORMAT_SEQ,
    json::FORMAT_PRETTY | json::FORMAT_NEWLINE | json::FORMAT_SSE | json::FORMAT_SEQ,
    json::FORMAT_OFF | json::FORMAT_PRETTY,
    json::FORMAT_COLOR,
    json::FORMAT_COLOR | json::FORMAT_PRETTY,
    json::FORMAT_COLOR | json::FORMAT_NEWLINE,
];

/// What the oracle prints for `parse FLAGS TEXT`, from the Rust.
fn parse_line(flags: u32, text: Option<&[u8]>) -> String {
    let parsed = match text {
        Some(t) => json::parse(t, flags),
        // sd_json_parse(NULL)
        None => json::Parsed { result: Err(json::ENODATA), position: None },
    };
    let (line, column) = parsed.position.unwrap_or((4242, 4242));
    let mut out = match &parsed.result {
        Ok(_) => format!("parse r=0 line={line} col={column}"),
        Err(e) => format!("parse r=-{e} line={line} col={column}"),
    };
    if let Ok(v) = &parsed.result {
        for f in FORMATS {
            match json::format(v, *f) {
                Ok(t) => out.push_str(&format!(" {f}={}:{}", t.len(), &hex(&t)[1..])),
                Err(e) => out.push_str(&format!(" {f}=-{e}:")),
            }
        }
    }
    out
}

const WORDS: &[&str] = &[
    "", "a", "key", "b", "k1", "é", "日本", "\u{1f600}", "a b", "x/y", "tab\there", "q\"uote", "back\\slash", "\u{7f}", "\u{fffd}", "\u{80}",
    "\u{7ff}", "\u{800}", "\u{ffff}", "\u{10000}", "\u{10ffff}", "\u{fdd0}", "long long long long long long long long", "A", "aa", "ab",
];

fn gen_string(rng: &mut Rng, out: &mut Vec<u8>) {
    out.push(b'"');
    for _ in 0..rng.below(4) {
        match rng.below(30) {
            0 => out.extend_from_slice(rng.pick(&["\\n", "\\t", "\\r", "\\b", "\\f", "\\\"", "\\\\", "\\/"]).as_bytes()),
            1 => out.extend_from_slice(
                rng.pick(&[
                    "\\u0041", "\\u00e9", "\\u00E9", "\\u20ac", "\\u0001", "\\u001f", "\\u007f", "\\u0080", "\\u07ff", "\\u0800", "\\ufffd",
                    "\\ud7ff", "\\ue000", "\\ufdd0", "\\ufdef", "\\ufffe", "\\uffff", "\\u0000", "\\uFFFF", "\\ud83d\\ude00", "\\udbff\\udfff",
                    "\\ud800\\udc00", "\\ud83f\\udffe", "\\ud83f\\udfff", "\\ud800", "\\udc00", "\\ud800\\u0041", "\\ud800x", "\\ud800\\ud800",
                    "\\udc00\\ud800", "\\udc00\\udc00", "\\udfff\\udc01", "\\u12", "\\u12g4", "\\u", "\\x41", "\\a", "\\'", "\\0", "\\U0041", "\\ud83d\\uDE00", "\\uD83D\\ude00",
                    "\\ud800\\n", "\\ud800\\",
                ])
                .as_bytes(),
            ),
            2 => out.extend_from_slice(rng.pick::<[u8]>(&[
                b"\xc3", b"\xff", b"\xc0\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82", b"\x80", b"\xef\xbf\xbe", b"\xef\xbf\xbf",
                b"\xef\xb7\x90", b"\xf0\x9f\xbf\xbf", b"\xf8\x88\x80\x80\x80", b"\x01", b"\x1f", b"\n", b"\t", b"\x7f", b"\xe0\x80\x80",
                b"\xf0\x80\x80\x80", b"\xc2\x80", b"\xdf\xbf",
            ])),
            _ => out.extend_from_slice(rng.pick(WORDS).as_bytes()),
        }
    }
    out.push(b'"');
}

const NUMBERS: &[&str] = &[
    "0", "-0", "1", "-1", "7", "42", "123456789", "9223372036854775807", "9223372036854775808", "-9223372036854775808",
    "-9223372036854775809", "18446744073709551615", "18446744073709551616", "18446744073709551610", "18446744073709551620",
    "-9223372036854775800", "-9223372036854775810", "99999999999999999999", "-99999999999999999999", "1844674407370955161",
    "1844674407370955162", "-922337203685477580", "-922337203685477581", "100000000000000000000000000000", "0.0", "-0.0", "0.5", "1.5",
    "-1.5", "3.14159", "2.5e3", "1e0", "1E5", "1e+5", "1e-5", "1.0e10", "0e0", "0E-0", "1e22", "1e23", "1e-22", "1e-23", "1e308", "1e309",
    "-1e309", "1e-308", "1e-309", "1e-324", "1e-400", "1e999999999999", "1e-999999999999", "1e2147483647", "1e2147483648", "0.1", "0.2",
    "0.3", "1.7976931348623157e308", "2.2250738585072014e-308", "4.9e-324", "5e-324", "2.3283064365386962890625e-10", "0.000030517578125",
    "0.00000000023283064365386962890625", "1.1102230246251565404236316680908203125e-16", "9007199254740993", "9007199254740993.0",
    "123456789012345678901234567890.123456789", "0.123456789012345678901234567890", "1.000000000000000000001", "4.35", "2.675", "1e15",
    "1e16", "123e-2", "12345678901234567890e-10", "0.5e1", "5e-1", "1.5e-1", "33333333333333333333.333333333333333333", "6.02214076e23",
    "1.602176634e-19", "0.1e1", "100e-2", "0.00001", "1024", "65536", "4294967296", "0.015625",
];

const BAD_NUMBERS: &[&str] = &[
    "01", "-", "-a", "1.", ".5", "1e", "1e+", "1e-", "+1", "1.e5", "0x10", "1_000", "--1", "1.5.5", "1e5e5", "-01", "00", "1,5", "Infinity", "NaN",
    "-Infinity", "0.", "-.5", "1ee5", "1e+-5",
];

fn gen_value(rng: &mut Rng, depth: usize, out: &mut Vec<u8>) {
    let kind = if depth == 0 { rng.below(7) } else { rng.below(11) };
    match kind {
        0 | 1 => out.extend_from_slice(rng.pick(NUMBERS).as_bytes()),
        2 => {
            // A number of its own.
            if rng.chance(2) {
                out.push(b'-');
            }
            out.extend_from_slice(format!("{}", rng.next() >> rng.below(64)).as_bytes());
            if rng.chance(2) {
                out.extend_from_slice(format!(".{}", rng.next() >> rng.below(64)).as_bytes());
            }
            if rng.chance(3) {
                out.extend_from_slice(format!("e{}{}", rng.pick(&["", "-", "+"]), rng.below(340)).as_bytes());
            }
        }
        3 | 4 => gen_string(rng, out),
        5 => out.extend_from_slice(rng.pick(&["true", "false", "null"]).as_bytes()),
        6 => out.extend_from_slice(
            rng.pick(&["[]", "{}", "[ ]", "{ }", "[[]]", "[{}]", "True", "nul", "nulll", "truefalse", "tru", "FALSE", "undefined", "'a'"]).as_bytes(),
        ),
        7 | 8 => {
            out.push(b'[');
            let n = rng.below(5);
            for i in 0..n {
                if i > 0 {
                    gen_space(rng, out);
                    out.push(b',');
                }
                gen_space(rng, out);
                gen_value(rng, depth - 1, out);
            }
            if rng.chance(25) {
                out.push(b',');
            }
            gen_space(rng, out);
            out.push(b']');
        }
        _ => {
            out.push(b'{');
            let n = rng.below(5);
            for i in 0..n {
                if i > 0 {
                    gen_space(rng, out);
                    out.push(b',');
                }
                gen_space(rng, out);
                if rng.chance(3) {
                    // Few names, so that some come twice.
                    out.extend_from_slice(rng.pick(&["\"a\"", "\"b\"", "\"\"", "\"a\\u0062\"", "\"ab\"", "\"\\u0061\""]).as_bytes());
                } else {
                    gen_string(rng, out);
                }
                gen_space(rng, out);
                out.push(b':');
                gen_space(rng, out);
                gen_value(rng, depth - 1, out);
            }
            if rng.chance(25) {
                out.push(b',');
            }
            gen_space(rng, out);
            out.push(b'}');
        }
    }
}

fn gen_space(rng: &mut Rng, out: &mut Vec<u8>) {
    if rng.chance(3) {
        for _ in 0..1 + rng.below(3) {
            out.extend_from_slice(rng.pick::<[u8]>(&[b" ", b"\n", b"\t", b"\r", b"  ", b"\r\n", b"\n\n", b"\x0b", b"\x0c", b"\xc2\xa0"]));
        }
    }
}

/// One text: a value, most of the time, and then perhaps damaged.
fn gen_text(rng: &mut Rng) -> Vec<u8> {
    let mut t = Vec::new();
    match rng.below(40) {
        // Nesting around the limit of 2048, now and then: the pretty text
        // of such a value is megabytes of tabs.
        0 if rng.chance(8) => {
            let n = *rng.pick::<usize>(&[&1, &100, &2046, &2047, &2048, &2049, &2050, &3000]);
            let (open, close) = *rng.pick::<(&[u8], &[u8])>(&[&(b"[", b"]"), &(b"{\"a\":", b"}"), &(b"[{\"k\":", b"}]")]);
            for _ in 0..n {
                t.extend_from_slice(open);
            }
            t.extend_from_slice(rng.pick::<[u8]>(&[b"1", b"[]", b"{}", b"null", b"", b"\"x\""]));
            let closes = if rng.chance(4) { n - rng.below(2.min(n) + 1) } else { n };
            for _ in 0..closes {
                t.extend_from_slice(close);
            }
            return t;
        }
        1 => {
            t.extend_from_slice(rng.pick(BAD_NUMBERS).as_bytes());
            return t;
        }
        // A power of two, written out: ties when its digits are rounded.
        2 => {
            let e = rng.below(140) as i32 - 70;
            t.extend_from_slice(format!("{:e}", 2f64.powi(e) * (1 + rng.below(3)) as f64).as_bytes());
            if rng.chance(3) {
                t.extend_from_slice(b"0");
            }
            return t;
        }
        3 => {
            t.extend_from_slice(format!("{}", f64::from_bits(rng.next())).as_bytes());
            return t;
        }
        // Many keys, in order or not.
        4 => {
            t.push(b'{');
            let n = rng.below(40);
            let rising = rng.chance(2);
            for i in 0..n {
                if i > 0 {
                    t.push(b',');
                }
                let k = if rising { i } else { rng.below(60) };
                t.extend_from_slice(format!("\"k{k:02}\":{i}").as_bytes());
            }
            t.push(b'}');
            return t;
        }
        _ => {}
    }
    gen_space(rng, &mut t);
    gen_value(rng, 4, &mut t);
    gen_space(rng, &mut t);
    // Damage, to one text in five.
    match rng.below(25) {
        0 if !t.is_empty() => {
            let n = rng.below(t.len());
            t.truncate(n);
        }
        1 if !t.is_empty() => {
            let i = rng.below(t.len());
            t[i] = *rng.pick::<u8>(&[&b'"', &b'\\', &b',', &b':', &b'[', &b']', &b'{', &b'}', &b' ', &b'\n', &b'1', &b'x', &0x80, &0xff, &0]);
        }
        2 if !t.is_empty() => {
            let i = rng.below(t.len());
            t.remove(i);
        }
        3 => {
            let i = rng.below(t.len() + 1);
            let extra: &[u8] = rng.pick::<[u8]>(&[b",", b":", b"]", b"}", b"[", b"{", b"\"", b"1", b" 2", b"null", b"\n", b"\\", b"-", b".", b"e"]);
            t.splice(i..i, extra.iter().copied());
        }
        4 => t.extend_from_slice(rng.pick::<[u8]>(&[b"x", b" 1", b",", b"]", b"\n\n\nq", b" \t ", b"{}", b"\"", b"//c", b"\x00[1"])),
        _ => {}
    }
    t
}

fn cases(oracle: &BusOracle) -> (Vec<String>, Vec<String>) {
    let mut rng = Rng(oracle.seed);
    let mut commands = vec!["parse 0 -".to_owned(), "parse 0 x".to_owned(), "parse 6 x20".to_owned()];
    let mut ours = vec![parse_line(0, None), parse_line(0, Some(b"")), parse_line(6, Some(b" "))];
    for n in NUMBERS.iter().chain(BAD_NUMBERS) {
        commands.push(format!("parse 0 {}", hex(n.as_bytes())));
        ours.push(parse_line(0, Some(n.as_bytes())));
    }
    for _ in 0..oracle.cases {
        let text = gen_text(&mut rng);
        // SENSITIVE is 1, MUST_BE_OBJECT 2, MUST_BE_ARRAY 4; the first is
        // not asked for, since nothing here censors.
        let flags = if rng.chance(4) { *rng.pick::<u32>(&[&2, &4, &6]) } else { 0 };
        commands.push(format!("parse {flags} {}", hex(&text)));
        ours.push(parse_line(flags, Some(&text)));
    }
    (commands, ours)
}

#[test]
fn matches_upstream_on_generated_texts() {
    let Some(oracle) = BusOracle::json_from_env(30000) else { return };
    let (commands, ours) = cases(&oracle);
    let values = ours.iter().filter(|l| l.starts_with("parse r=0 ")).count();
    let count = |e: i32| ours.iter().filter(|l| l.starts_with(&format!("parse r=-{e} "))).count();
    eprintln!(
        "json: {} texts, {values} values, EINVAL {}, ENOTUNIQ {}, EUCLEAN {}, ELNRNG {}, ENODATA {}",
        ours.len(),
        count(json::EINVAL),
        count(json::ENOTUNIQ),
        count(json::EUCLEAN),
        count(json::ELNRNG),
        count(json::ENODATA)
    );
    assert!(values > ours.len() / 5 && values < ours.len() * 4 / 5);
    for e in [json::EINVAL, json::ENOTUNIQ, json::EUCLEAN, json::ELNRNG, json::ENODATA] {
        assert!(count(e) > 0, "no text fails with errno {e}");
    }
    oracle.compare("json texts", &commands, &ours);
}

// --- Parse from a file and parse-continue (issue #312, L1.6).

/// Our line for a `parsefile FLAGS STRING` command: write the bytes to a
/// temporary file, parse it with the libsystemd file reader, and format
/// exactly as `parse_line` (the source filename is dropped, so the value
/// and its formats are those of `json::parse` on the same bytes).
fn parse_file_line(flags: u32, text: &[u8], nonce: usize) -> String {
    let path = std::env::temp_dir().join(format!("sdo-json-{}-{nonce}", std::process::id()));
    std::fs::write(&path, text).unwrap();
    let parsed = sd_libsystemd::json_io::parse_file(&path, flags);
    std::fs::remove_file(&path).ok();
    let (line, column) = parsed.position.unwrap_or((4242, 4242));
    let mut out = match &parsed.result {
        Ok(_) => format!("parsefile r=0 line={line} col={column}"),
        Err(e) => format!("parsefile r=-{e} line={line} col={column}"),
    };
    if let Ok(v) = &parsed.result {
        for f in FORMATS {
            match json::format(v, *f) {
                Ok(t) => out.push_str(&format!(" {f}={}:{}", t.len(), &hex(&t)[1..])),
                Err(e) => out.push_str(&format!(" {f}=-{e}:")),
            }
        }
    }
    out
}

/// Our line for a `continue FLAGS STRING` command: parse one value at a
/// time with [`json::parse_continue`], mirroring the oracle's loop.
fn continue_line(flags: u32, text: &[u8]) -> String {
    let mut out = String::from("continue");
    let mut off = 0usize;
    for _ in 0..64 {
        let start = off;
        let c = json::parse_continue(&text[off..], flags);
        let (line, column) = c.position;
        match &c.result {
            Ok(_) => out.push_str(&format!(" |off={start} r=0 line={line} col={column}")),
            Err(e) => out.push_str(&format!(" |off={start} r=-{e} line={line} col={column}")),
        }
        match &c.result {
            Ok(v) => {
                let t = json::format(v, 0).unwrap();
                out.push_str(&format!(" ={}:{}", t.len(), &hex(&t)[1..]));
                off += c.consumed;
            }
            Err(_) => break,
        }
    }
    out
}

/// Several JSON values one after another, with white space between them,
/// and no NUL byte (a C string for `sd_json_parse_continue`).
fn gen_continue_text(rng: &mut Rng) -> Vec<u8> {
    let sep: &[&[u8]] = &[b" ", b"", b"\n", b"\t ", b"  \n\t"];
    let mut t = Vec::new();
    for i in 0..1 + rng.below(5) {
        if i > 0 {
            t.extend_from_slice(rng.pick::<[u8]>(sep));
        }
        let mut v = gen_text(rng);
        v.retain(|&b| b != 0);
        if v.is_empty() {
            v.push(b'0');
        }
        t.extend_from_slice(&v);
    }
    t
}

fn file_continue_cases(oracle: &BusOracle) -> (Vec<String>, Vec<String>) {
    let mut rng = Rng(oracle.seed ^ 0x0003_0b1c);
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let mut nonce = 0usize;
    // Hand-written parsefile cases, including the empty file (ENODATA).
    for (flags, text) in [
        (0u32, &b""[..]),
        (0, b"42"),
        (0, b"{\"a\":1,\"b\":[2,3]}"),
        (2, b"[1,2]"),
        (4, b"{\"x\":true}"),
        (0, b"  \"hello\"  "),
    ] {
        commands.push(format!("parsefile {flags} {}", hex(text)));
        ours.push(parse_file_line(flags, text, nonce));
        nonce += 1;
    }
    // Hand-written continue cases: several values, errors, white space.
    for text in [
        &b"1 2 3"[..],
        b"{\"a\":1}[2,3]\"x\"",
        b"true false null",
        b"1 2 x",
        b"",
        b"   ",
        b"[1][2]",
        b"42",
    ] {
        commands.push(format!("continue 0 {}", hex(text)));
        ours.push(continue_line(0, text));
    }
    // Generated cases.
    for _ in 0..oracle.cases {
        let text = gen_text(&mut rng);
        let flags = if rng.chance(4) { *rng.pick::<u32>(&[&2, &4, &6]) } else { 0 };
        commands.push(format!("parsefile {flags} {}", hex(&text)));
        ours.push(parse_file_line(flags, &text, nonce));
        nonce += 1;

        let ct = gen_continue_text(&mut rng);
        commands.push(format!("continue {flags} {}", hex(&ct)));
        ours.push(continue_line(flags, &ct));
    }
    (commands, ours)
}

#[test]
fn matches_upstream_on_file_and_continue() {
    let Some(oracle) = BusOracle::json_from_env(8000) else { return };
    let (commands, ours) = file_continue_cases(&oracle);
    let files = ours.iter().filter(|l| l.starts_with("parsefile r=0 ")).count();
    let conts = ours.iter().filter(|l| l.contains("|off=0 r=0")).count();
    eprintln!("json file+continue: {} cases, {files} files parsed, {conts} continues with a first value", ours.len());
    assert!(files > 0 && conts > 0);
    oracle.compare("json file+continue", &commands, &ours);
}

// --- The variant object: constructors and accessors (issue #308, L1.2).
// `tools/oracle/json-oracle.c` builds the same variants through v263's
// sd-json and prints the same accessor battery; every difference fails.

fn type_name(t: JsonType) -> &'static str {
    match t {
        JsonType::String => "string",
        JsonType::Integer => "integer",
        JsonType::Unsigned => "unsigned",
        JsonType::Real => "real",
        JsonType::Number => "number",
        JsonType::Boolean => "boolean",
        JsonType::Array => "array",
        JsonType::Object => "object",
        JsonType::Null => "null",
    }
}

/// `len:hex` of `v` formatted with flag 0, as `print_fmt0()` prints it.
fn fmt0(v: &Variant) -> String {
    let t = json::format(v, 0).unwrap();
    format!("{}:{}", t.len(), &hex(&t)[1..])
}

fn bit(x: bool) -> u8 {
    u8::from(x)
}

/// The battery of accessor results, matching the oracle's `dump_variant()`
/// byte for byte (a leading space, no trailing newline).
fn dump(v: &Variant, key: Option<&[u8]>) -> String {
    let mut o = String::new();
    o.push_str(&format!(" type={}", type_name(v.vtype())));
    o.push_str(&format!(" null={}", bit(v.is_null())));
    o.push_str(&format!(" bool={}", bit(v.is_boolean())));
    o.push_str(&format!(" int={}", bit(v.is_integer())));
    o.push_str(&format!(" uint={}", bit(v.is_unsigned())));
    o.push_str(&format!(" real={}", bit(v.is_real())));
    o.push_str(&format!(" num={}", bit(v.is_number())));
    o.push_str(&format!(" str={}", bit(v.is_string())));
    o.push_str(&format!(" arr={}", bit(v.is_array())));
    o.push_str(&format!(" obj={}", bit(v.is_object())));
    o.push_str(&format!(" neg={}", bit(v.is_negative())));
    o.push_str(&format!(" barr={}", bit(v.is_blank_array())));
    o.push_str(&format!(" bobj={}", bit(v.is_blank_object())));
    o.push_str(&format!(" n={}", v.elements()));
    o.push_str(&format!(" i={}", v.integer()));
    o.push_str(&format!(" u={}", v.unsigned()));
    o.push_str(&format!(" d={:016x}", v.real().to_bits()));
    o.push_str(&format!(" b={}", bit(v.boolean())));
    match v.string() {
        Some(s) => o.push_str(&format!(" s={}", &hex(s)[1..])),
        None => o.push_str(" s=-"),
    }
    o.push_str(&format!(" sorted={}", bit(v.is_sorted())));
    match v.strv() {
        Ok(words) => {
            o.push_str(" strv=0:");
            for (k, w) in words.iter().enumerate() {
                if k > 0 {
                    o.push(',');
                }
                o.push_str(&hex(w)[1..]);
            }
        }
        Err(e) => o.push_str(&format!(" strv=-{e}")),
    }
    o.push_str(&format!(" fmt={}", fmt0(v)));
    o.push_str(" idx=");
    let n = v.elements();
    if n == 0 {
        o.push('-');
    } else {
        for i in 0..n {
            if i > 0 {
                o.push('|');
            }
            o.push_str(&fmt0(v.by_index(i).unwrap()));
        }
    }
    o.push_str(" key=");
    match key.and_then(|k| v.by_key(k)) {
        Some(w) => o.push_str(&fmt0(w)),
        None => o.push('-'),
    }
    o
}

/// The oracle's `acc`/`ctor` line for a value: `<lead> r=0` then the
/// battery, or just `<lead> r=-E` for an error.
fn probe_line(lead: &str, r: Result<&Variant, i32>, key: Option<&[u8]>) -> String {
    match r {
        Ok(v) => format!("{lead} r=0{}", dump(v, key)),
        Err(e) => format!("{lead} r=-{e}"),
    }
}

/// A constructor command and our matching line.
fn ctor_case(command: String, built: Result<Variant, i32>) -> (String, String) {
    let line = match &built {
        Ok(v) => probe_line("ctor", Ok(v), None),
        Err(e) => format!("ctor r=-{e}"),
    };
    (command, line)
}

/// Bit patterns of doubles that exercise `sd_json_variant_new_real()` and
/// the number accessors: zeroes, ±inf, NaN, the representable boundaries of
/// the integer types, and ordinary values.
const REAL_BITS: &[u64] = &[
    0x0000_0000_0000_0000, // +0.0
    0x8000_0000_0000_0000, // -0.0
    0x3ff0_0000_0000_0000, // 1.0
    0xbff8_0000_0000_0000, // -1.5
    0x4008_0000_0000_0000, // 3.0
    0x7ff0_0000_0000_0000, // +inf
    0xfff0_0000_0000_0000, // -inf
    0x7ff8_0000_0000_0000, // NaN
    0x43e0_0000_0000_0000, // 2^63
    0xc3e0_0000_0000_0000, // -2^63
    0x43f0_0000_0000_0000, // 2^64
    0x43d0_0000_0000_0000, // 2^62
    0x4340_0000_0000_0000, // 2^53
    0x4340_0000_0000_0001, // 2^53 + a bit
    0x3fd3_3333_3333_3333, // ~0.3
    0x7fe0_0000_0000_0000, // large
    0x0000_0000_0000_0001, // smallest subnormal
    0x4059_0000_0000_0000, // 100.0
    0xc059_0000_0000_0000, // -100.0
];

const INTS: &[i64] = &[0, 1, -1, 42, -42, i64::MAX, i64::MIN, 9007199254740992, 9007199254740993, -9007199254740993, 1000000, -7];

const UINTS: &[u64] = &[0, 1, 42, u64::MAX, 9223372036854775807, 9223372036854775808, 9007199254740992, 9007199254740993, 18446744073709551610];

/// Builds the constructor commands and our matching lines.
fn ctor_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let mut push = |tup: (String, String)| {
        commands.push(tup.0);
        ours.push(tup.1);
    };

    push(ctor_case("new_null".to_owned(), Ok(Variant::new_null())));
    for b in [0u8, 1] {
        push(ctor_case(format!("new_bool {b}"), Ok(Variant::new_boolean(b != 0))));
    }
    for &i in INTS {
        push(ctor_case(format!("new_int {i}"), Ok(Variant::new_integer(i))));
    }
    for &u in UINTS {
        push(ctor_case(format!("new_uint {u}"), Ok(Variant::new_unsigned(u))));
    }
    for &bits in REAL_BITS {
        push(ctor_case(format!("new_real {bits:016x}"), Ok(Variant::new_real(f64::from_bits(bits)))));
    }
    // Random reals too.
    for _ in 0..200 {
        let bits = rng.next();
        push(ctor_case(format!("new_real {bits:016x}"), Ok(Variant::new_real(f64::from_bits(bits)))));
    }
    // new_hex, new_array_bytes and the encoders over random byte strings,
    // empty included, and every length modulo the group size.
    for _ in 0..400 {
        let len = rng.below(12);
        let bytes: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        push(ctor_case(format!("new_hex {}", hex(&bytes)), Ok(Variant::new_hex(&bytes))));
        push(ctor_case(format!("new_array_bytes {}", hex(&bytes)), Ok(Variant::new_array_bytes(&bytes))));
        push(ctor_case(format!("new_base64 {}", hex(&bytes)), Ok(Variant::new_base64(&bytes))));
        push(ctor_case(format!("new_base32hex {}", hex(&bytes)), Ok(Variant::new_base32hex(&bytes))));
        push(ctor_case(format!("new_octescape {}", hex(&bytes)), Ok(Variant::new_octescape(&bytes))));
    }
    // new_id128 and new_uuid over random 16-byte IDs.
    for _ in 0..100 {
        let id: [u8; 16] = rng.bytes();
        push(ctor_case(format!("new_id128 {}", hex(&id)), Ok(Variant::new_id128(&id))));
        push(ctor_case(format!("new_uuid {}", hex(&id)), Ok(Variant::new_uuid(&id))));
    }
    // new_array_strv over lists of byte strings, some with invalid UTF-8
    // (→ EUCLEAN) and the empty list.
    let pieces: &[&[u8]] = &[b"a", b"", b"hello", b"\xc3\xa9", b"\xff", b"\xed\xa0\x80", b"x/y", b"\xc2\x80", b"ab", b"\xf0\x9f\x98\x80"];
    for _ in 0..200 {
        let count = rng.below(5);
        let list: Vec<Vec<u8>> = (0..count).map(|_| rng.pick(pieces).to_vec()).collect();
        let mut command = format!("new_array_strv {count}");
        for s in &list {
            command.push(' ');
            command.push_str(&hex(s));
        }
        push(ctor_case(command, Variant::new_array_strv(&list)));
    }
    (commands, ours)
}

/// The oracle's line for a decoder command (`unhex`/`unbase64`): parse the
/// JSON text, run the decoder, print `r=N:` and the bytes in hex.
fn decode_case(cmd: &str, jsontext: &[u8]) -> (String, String) {
    let command = format!("{cmd} {}", hex(jsontext));
    let line = match json::parse(jsontext, 0).result {
        Err(e) => format!("{cmd} perr=-{e}"),
        Ok(v) => {
            let r = if cmd == "unhex" { v.unhex() } else { v.unbase64() };
            match r {
                Ok(data) => format!("{cmd} r=0:{}", &hex(&data)[1..]),
                Err(e) => format!("{cmd} r=-{e}:"),
            }
        }
    };
    (command, line)
}

/// Builds the decoder commands (`unhex`, `unbase64`) over JSON strings of
/// hex/base64 content with whitespace and stray bytes, and a few non-string
/// values (which decode to `EINVAL`).
fn decode_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    // Fragments valid inside a JSON string (whitespace via escapes, since a
    // raw control byte is refused by the parser).
    let hexish: &[&str] =
        &["0", "1", "9", "a", "f", "A", "F", " ", "\\t", "\\n", "\\r", "g", "z", "G", "=", "+", "x", "00", "deadBEEF", "012"];
    let b64ish: &[&str] =
        &["A", "Z", "a", "z", "0", "9", "+", "/", "-", "_", "=", " ", "\\t", "\\n", "\\r", ".", "*", "AB", "QUJD", "aGk", "Zm9vYmFy"];
    // Non-string JSON values: a decoder returns EINVAL for each.
    let nonstr: &[&[u8]] = &[b"42", b"null", b"true", b"false", b"[1,2]", b"{}", b"-7", b"3.5", b"18446744073709551615"];
    for (cmd, pool) in [("unhex", hexish), ("unbase64", b64ish)] {
        for t in nonstr {
            let (c, o) = decode_case(cmd, t);
            commands.push(c);
            ours.push(o);
        }
        // The empty string, and random content.
        let (c, o) = decode_case(cmd, b"\"\"");
        commands.push(c);
        ours.push(o);
        for _ in 0..3000 {
            let mut t = vec![b'"'];
            for _ in 0..rng.below(12) {
                t.extend_from_slice(rng.pick(pool).as_bytes());
            }
            t.push(b'"');
            let (c, o) = decode_case(cmd, &t);
            commands.push(c);
            ours.push(o);
        }
    }
    (commands, ours)
}

// --- The recursive variant operations (issue #308, L1.2, P1): depth via
// new_array, equal, find, is_normalized, sort and normalize. Inputs come
// from a real-free grammar so that upstream's and our stored reals — which
// can differ in their last bits (`docs/upstream-issues.md`, entry 40) —
// never decide a comparison. Reals are exercised instead by `new_real`.

const PINTS: &[&str] = &["0", "1", "-1", "42", "-7", "255", "1000", "-9999", "123", "7", "2", "3", "9223372036854775807", "18446744073709551615"];
const PWORDS: &[&str] = &["a", "b", "c", "k", "m", "z", "ab", "key", "", "hello", "x"];
const PKEYS: &[&str] = &["a", "b", "c", "d", "k", "m", "z", "aa", "ab", "k0", "k1", "zz", "A", "B", "", "key"];

/// A valid JSON text with no real in it: integers, strings, booleans, null,
/// arrays and objects (whose keys are distinct, in random order).
fn gen_plain(rng: &mut Rng, depth: usize, out: &mut Vec<u8>) {
    let kind = if depth == 0 { rng.below(4) } else { rng.below(7) };
    match kind {
        0 => out.extend_from_slice(rng.pick(PINTS).as_bytes()),
        1 => {
            out.push(b'"');
            out.extend_from_slice(rng.pick(PWORDS).as_bytes());
            out.push(b'"');
        }
        2 => out.extend_from_slice(rng.pick(&["true", "false", "null"]).as_bytes()),
        3 | 4 => {
            out.push(b'[');
            let n = rng.below(4);
            for i in 0..n {
                if i > 0 {
                    out.push(b',');
                }
                gen_plain(rng, depth.saturating_sub(1), out);
            }
            out.push(b']');
        }
        _ => {
            out.push(b'{');
            let mut used: Vec<&str> = Vec::new();
            let n = rng.below(5);
            for _ in 0..n {
                let k = rng.pick(PKEYS);
                if used.contains(&k) {
                    continue;
                }
                if !used.is_empty() {
                    out.push(b',');
                }
                used.push(k);
                out.push(b'"');
                out.extend_from_slice(k.as_bytes());
                out.push(b'"');
                out.push(b':');
                gen_plain(rng, depth.saturating_sub(1), out);
            }
            out.push(b'}');
        }
    }
}

/// `n` nested arrays or `{"a":...}` objects around a scalar, to drive the
/// depth check of `new_array`.
fn gen_nested(open: &[u8], close: &[u8], n: usize) -> Vec<u8> {
    let mut t = Vec::new();
    for _ in 0..n {
        t.extend_from_slice(open);
    }
    t.extend_from_slice(b"0");
    for _ in 0..n {
        t.extend_from_slice(close);
    }
    t
}

/// The commands and our lines for the recursive operations.
fn tree_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    // is_normalized, sort and normalize over single values.
    for _ in 0..8000 {
        let mut t = Vec::new();
        gen_plain(rng, 4, &mut t);
        let v = json::parse(&t, 0).result.expect("plain text parses");
        commands.push(format!("norm {}", hex(&t)));
        ours.push(format!("norm v={}", bit(v.is_normalized())));
        commands.push(format!("sort {}", hex(&t)));
        ours.push(match v.clone().sort() {
            Ok((code, res)) => format!("sort r={code} {}", fmt0(&res)),
            Err(e) => format!("sort r=-{e} {}", fmt0(&v)),
        });
    }
    // new_array over parsed elements. The element texts are collected, the
    // array built, and the status and formatted result compared.
    let new_array_case = |texts: &[Vec<u8>]| -> (String, String) {
        let mut command = format!("new_array {}", texts.len());
        for t in texts {
            command.push(' ');
            command.push_str(&hex(t));
        }
        let mut elements: Vec<Variant> = Vec::new();
        let mut ok = true;
        for t in texts {
            match json::parse(t, 0).result {
                Ok(v) => elements.push(v),
                Err(_) => ok = false,
            }
        }
        let line = if !ok {
            "new_array perr".to_owned()
        } else {
            match Variant::new_array(elements) {
                Ok(v) => format!("new_array r=0 {}", fmt0(&v)),
                Err(e) => format!("new_array r=-{e} "),
            }
        };
        (command, line)
    };
    for _ in 0..3000 {
        let count = rng.below(5);
        let texts: Vec<Vec<u8>> = (0..count)
            .map(|_| {
                let mut t = Vec::new();
                gen_plain(rng, 3, &mut t);
                t
            })
            .collect();
        let (c, o) = new_array_case(&texts);
        commands.push(c);
        ours.push(o);
    }
    // Elements at and just under the nesting limit: depth DEPTH_MAX is
    // refused with ELNRNG, DEPTH_MAX-1 is accepted (giving an array of depth
    // DEPTH_MAX). Deeper than DEPTH_MAX does not parse and is left out.
    let dm = json::DEPTH_MAX;
    for (open, close) in [(&b"["[..], &b"]"[..]), (&b"{\"a\":"[..], &b"}"[..])] {
        for n in [dm - 1, dm] {
            let deep = gen_nested(open, close, n);
            let (c, o) = new_array_case(&[b"1".to_vec(), deep, b"\"x\"".to_vec()]);
            commands.push(c);
            ours.push(o);
        }
    }
    // equal: every value against itself (always equal), against a copy with
    // its top-level object keys reordered (still equal, since order does not
    // matter), and against an independent value (usually not).
    for _ in 0..5000 {
        let mut a = Vec::new();
        gen_plain(rng, 3, &mut a);
        let va = json::parse(&a, 0).result.expect("parses");
        let mut b = Vec::new();
        gen_plain(rng, 3, &mut b);
        let vb = json::parse(&b, 0).result.expect("parses");
        // A reordering of a's top-level object keys, written back out.
        let reordered = match va.clone().sort() {
            Ok((_, s)) => json::format(&s, 0).unwrap(),
            Err(_) => a.clone(),
        };
        for (x, vx, y, vy) in [(&a, &va, &a, &va), (&a, &va, &reordered, &json::parse(&reordered, 0).result.unwrap()), (&a, &va, &b, &vb)] {
            commands.push(format!("equal {} {}", hex(x), hex(y)));
            ours.push(format!("equal r={}", bit(vx.equal(vy))));
        }
    }
    // find: look for a needle in an array that sometimes contains it.
    for _ in 0..4000 {
        let mut needle = Vec::new();
        gen_plain(rng, 2, &mut needle);
        let k = rng.below(4);
        let mut elems: Vec<Vec<u8>> = (0..k)
            .map(|_| {
                let mut t = Vec::new();
                gen_plain(rng, 2, &mut t);
                t
            })
            .collect();
        if rng.chance(2) {
            let pos = rng.below(elems.len() + 1);
            elems.insert(pos, needle.clone());
        }
        let mut hay = vec![b'['];
        for (i, e) in elems.iter().enumerate() {
            if i > 0 {
                hay.push(b',');
            }
            hay.extend_from_slice(e);
        }
        hay.push(b']');
        let vhay = json::parse(&hay, 0).result.expect("parses");
        let vneedle = json::parse(&needle, 0).result.expect("parses");
        commands.push(format!("find {} {}", hex(&hay), hex(&needle)));
        ours.push(match vhay.find(&vneedle) {
            Some(w) => format!("find 1 {}", fmt0(w)),
            None => "find 0 ".to_owned(),
        });
    }
    (commands, ours)
}

/// Builds the accessor commands (`acc`) from parsed texts and our matching
/// lines. A bare real at the top level is left out: v263's parser does not
/// round to the nearest double (`docs/upstream-issues.md`, entry 40), so
/// the stored bits, and the number accessors read from them, legitimately
/// differ from ours — see `new_real` for the real accessors tested on
/// identical bits. A real nested in an array or object is still exercised,
/// through `fmt`/`idx`, which compare the formatted text (equal in v263).
fn acc_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let keys: &[&[u8]] = &[b"a", b"b", b"k", b"key", b"", b"k00", b"k01", b"missing"];
    let fixed: &[&[u8]] = &[
        b"null", b"true", b"false", b"\"hello\"", b"\"\"", b"42", b"-7", b"18446744073709551615", b"9223372036854775807",
        b"[]", b"{}", b"[1,2,3]", b"[\"a\",\"b\",\"c\"]", b"[\"a\",1]", b"{\"a\":1,\"b\":2}", b"{\"b\":1,\"a\":2}",
        b"{\"a\":[1,2],\"c\":{\"d\":3}}", b"[[1],[2]]", b"\"x/y\"",
    ];
    for t in fixed {
        if let Ok(v) = json::parse(t, 0).result {
            if !matches!(v, Variant::Real(_)) {
                let key: &[u8] = rng.pick(keys);
                commands.push(format!("acc 0 {} {}", hex(t), hex(key)));
                ours.push(probe_line("acc", Ok(&v), Some(key)));
            }
        }
    }
    for _ in 0..oracle_acc_count() {
        let text = gen_text(rng);
        let key: &[u8] = rng.pick(keys);
        let keyarg = if rng.chance(2) { hex(key) } else { "-".to_owned() };
        let want_key = if keyarg == "-" { None } else { Some(key) };
        match json::parse(&text, 0).result {
            Ok(v) if !matches!(v, Variant::Real(_)) => {
                commands.push(format!("acc 0 {} {keyarg}", hex(&text)));
                ours.push(probe_line("acc", Ok(&v), want_key));
            }
            // A text that fails to parse, or a bare real: use parse errors
            // sparingly so the error branch of `acc` is covered too.
            Err(e) if rng.chance(4) => {
                commands.push(format!("acc 0 {} {keyarg}", hex(&text)));
                ours.push(probe_line("acc", Err(e), want_key));
            }
            _ => {}
        }
    }
    (commands, ours)
}

fn oracle_acc_count() -> usize {
    std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(20000)
}

#[test]
fn matches_upstream_on_variant_object() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x308);
    let (mut commands, mut ours) = ctor_cases(&mut rng);
    let (acc_commands, acc_ours) = acc_cases(&mut rng);
    let (dec_commands, dec_ours) = decode_cases(&mut rng);
    let ctors = commands.len();
    commands.extend(acc_commands);
    ours.extend(acc_ours);
    let accs = commands.len() - ctors;
    commands.extend(dec_commands);
    ours.extend(dec_ours);
    let errs = ours.iter().filter(|l| l.contains(" r=-")).count();
    let euclean = ours.iter().filter(|l| l.ends_with("r=-117") || l.contains("strv=-117")).count();
    let strv_ok = ours.iter().filter(|l| l.contains(" strv=0:")).count();
    let decodes = commands.len() - ctors - accs;
    let dec_ok = ours.iter().filter(|l| (l.starts_with("unhex r=0:") || l.starts_with("unbase64 r=0:")) && l.len() > 10).count();
    let epipe = ours.iter().filter(|l| l.ends_with("r=-32:")).count();
    let etoolong = ours.iter().filter(|l| l.ends_with("r=-36:")).count();
    eprintln!(
        "json variant: {} cases ({ctors} constructors, {accs} accessors, {decodes} decoders), {errs} errors, {euclean} EUCLEAN, \
         {strv_ok} with a string list; decoders: {dec_ok} non-empty, {epipe} EPIPE, {etoolong} ENAMETOOLONG",
        commands.len(),
    );
    // The corpus must exercise the interesting branches.
    assert!(euclean > 0, "no new_array_strv with invalid UTF-8");
    assert!(strv_ok > 0, "no array of strings");
    assert!(errs > 0, "no error case");
    assert!(dec_ok > 0, "no decoder produced bytes");
    assert!(epipe > 0, "no decoder hit EPIPE");
    assert!(etoolong > 0, "no unbase64 hit ENAMETOOLONG");
    oracle.compare("json variant object", &commands, &ours);
}

#[test]
fn matches_upstream_on_tree_ops() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_080a);
    let (commands, ours) = tree_cases(&mut rng);
    let norm_yes = ours.iter().filter(|l| l.as_str() == "norm v=1").count();
    let norm_no = ours.iter().filter(|l| l.as_str() == "norm v=0").count();
    let sorted_now = ours.iter().filter(|l| l.starts_with("sort r=1 ")).count();
    let arr_ok = ours.iter().filter(|l| l.starts_with("new_array r=0 ")).count();
    let arr_deep = ours.iter().filter(|l| l.starts_with("new_array r=-48 ")).count();
    let eq_yes = ours.iter().filter(|l| l.as_str() == "equal r=1").count();
    let eq_no = ours.iter().filter(|l| l.as_str() == "equal r=0").count();
    let found = ours.iter().filter(|l| l.starts_with("find 1 ")).count();
    let not_found = ours.iter().filter(|l| l.as_str() == "find 0 ").count();
    eprintln!(
        "json tree ops: {} cases; is_normalized {norm_yes} yes / {norm_no} no; sort reordered {sorted_now}; \
         new_array {arr_ok} built, {arr_deep} too deep; equal {eq_yes} yes / {eq_no} no; find {found} hit / {not_found} miss",
        commands.len(),
    );
    assert!(norm_yes > 0 && norm_no > 0, "is_normalized corpus one-sided");
    assert!(sorted_now > 0, "no object was reordered by sort");
    assert!(arr_ok > 0 && arr_deep > 0, "new_array did not cover both outcomes");
    assert!(eq_yes > 0 && eq_no > 0, "equal corpus one-sided");
    assert!(found > 0 && not_found > 0, "find did not cover both outcomes");
    oracle.compare("json tree ops", &commands, &ours);
}

// --- The variant-changing operations (issue #309, L1.3): set_field and its
// typed and builder forms, merge_object(b), append_array(_nodup/b) and
// filter. Each makes a new variant. Inputs are real-free (see tree ops) so
// stored reals never decide a comparison. `tools/oracle/json-oracle.c` runs
// the same calls through v263 and formats the result; every byte must match.

/// An object with distinct keys drawn from `PKEYS`, so a field set or
/// removed by one of those keys often hits an existing pair.
fn gen_object(rng: &mut Rng, depth: usize, out: &mut Vec<u8>) {
    out.push(b'{');
    let mut used: Vec<&str> = Vec::new();
    let n = rng.below(5);
    for _ in 0..n {
        let k = rng.pick(PKEYS);
        if used.contains(&k) {
            continue;
        }
        if !used.is_empty() {
            out.push(b',');
        }
        used.push(k);
        out.push(b'"');
        out.extend_from_slice(k.as_bytes());
        out.push(b'"');
        out.push(b':');
        gen_plain(rng, depth.saturating_sub(1), out);
    }
    out.push(b'}');
}

/// An array of a few plain values.
fn gen_array(rng: &mut Rng, depth: usize, out: &mut Vec<u8>) {
    out.push(b'[');
    let n = rng.below(4);
    for i in 0..n {
        if i > 0 {
            out.push(b',');
        }
        gen_plain(rng, depth.saturating_sub(1), out);
    }
    out.push(b']');
}

/// A text biased towards objects (and the blank forms), with scalars and
/// arrays mixed in to exercise the `EINVAL` branch of the object operations.
fn gen_objectish(rng: &mut Rng) -> Vec<u8> {
    let mut t = Vec::new();
    match rng.below(10) {
        0 => t.extend_from_slice(b"null"),
        1 => t.extend_from_slice(b"{}"),
        2 | 3 => gen_plain(rng, 2, &mut t),
        _ => gen_object(rng, 2, &mut t),
    }
    t
}

/// A text biased towards arrays and the blank forms, with other values mixed
/// in for the `EINVAL` branch of `append_array`.
fn gen_arrayish(rng: &mut Rng) -> Vec<u8> {
    let mut t = Vec::new();
    match rng.below(10) {
        0 => t.extend_from_slice(b"null"),
        1 => t.extend_from_slice(b"[]"),
        2 | 3 => gen_plain(rng, 2, &mut t),
        _ => gen_array(rng, 2, &mut t),
    }
    t
}

/// A field name: usually one of `PKEYS`, now and then a NUL-free byte string
/// that is not valid UTF-8, so `set_field` reports `EUCLEAN` for the key.
fn gen_field(rng: &mut Rng) -> Vec<u8> {
    if rng.chance(12) {
        rng.pick::<[u8]>(&[b"\xff", b"\xc3", b"\xed\xa0\x80", b"\x80", b"\xf0\x9f"]).to_vec()
    } else {
        rng.pick(PKEYS).as_bytes().to_vec()
    }
}

/// The oracle's line for a variant operation: `<cmd> r=<status> <fmt0>` on
/// success, `<cmd> r=-<errno>` on error, matching `print_op_result()`.
fn op_line(cmd: &str, r: Result<(i32, Variant), i32>) -> String {
    match r {
        Ok((code, v)) => format!("{cmd} r={code} {}", fmt0(&v)),
        Err(e) => format!("{cmd} r=-{e}"),
    }
}

/// The commands and our lines for the variant-changing operations.
fn ops_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let parse = |t: &[u8]| json::parse(t, 0).result.expect("plain text parses");

    // set_field and set_fieldb: a parsed value under a (sometimes invalid)
    // field. Both forms take the value already built.
    for _ in 0..6000 {
        let v = gen_objectish(rng);
        let field = gen_field(rng);
        let mut value = Vec::new();
        gen_plain(rng, 2, &mut value);
        let cmd = if rng.chance(2) { "set_field" } else { "set_fieldb" };
        commands.push(format!("{cmd} {} {} {}", hex(&v), hex(&field), hex(&value)));
        let built = parse(&value);
        let r = if cmd == "set_field" {
            parse(&v).set_field(&field, built)
        } else {
            parse(&v).set_fieldb(&field, built)
        };
        ours.push(op_line(cmd, r));
    }

    // The typed set_field_* forms.
    let strv_pieces: &[&[u8]] = &[b"a", b"", b"hi", b"\xc3\xa9", b"\xff", b"x/y", b"ab"];
    for _ in 0..4000 {
        let v = gen_objectish(rng);
        let field = gen_field(rng);
        let vv = parse(&v);
        match rng.below(8) {
            0 => {
                let s: Vec<u8> = rng.pick::<[u8]>(&[b"hello", b"", b"\xc3\xa9", b"\xff", b"x", b"a b"]).to_vec();
                commands.push(format!("set_field_string {} {} {}", hex(&v), hex(&field), hex(&s)));
                ours.push(op_line("set_field_string", vv.set_field_string(&field, &s)));
            }
            1 => {
                let i = *rng.pick::<i64>(&[&0, &1, &-1, &42, &i64::MAX, &i64::MIN, &-7]);
                commands.push(format!("set_field_int {} {} {i}", hex(&v), hex(&field)));
                ours.push(op_line("set_field_int", vv.set_field_integer(&field, i)));
            }
            2 => {
                let u = *rng.pick::<u64>(&[&0, &1, &42, &u64::MAX, &9223372036854775808]);
                commands.push(format!("set_field_uint {} {} {u}", hex(&v), hex(&field)));
                ours.push(op_line("set_field_uint", vv.set_field_unsigned(&field, u)));
            }
            3 => {
                let b = rng.chance(2);
                commands.push(format!("set_field_bool {} {} {}", hex(&v), hex(&field), u8::from(b)));
                ours.push(op_line("set_field_bool", vv.set_field_boolean(&field, b)));
            }
            4 => {
                let id: [u8; 16] = rng.bytes();
                commands.push(format!("set_field_id128 {} {} {}", hex(&v), hex(&field), hex(&id)));
                ours.push(op_line("set_field_id128", vv.set_field_id128(&field, &id)));
            }
            5 => {
                let id: [u8; 16] = rng.bytes();
                commands.push(format!("set_field_uuid {} {} {}", hex(&v), hex(&field), hex(&id)));
                ours.push(op_line("set_field_uuid", vv.set_field_uuid(&field, &id)));
            }
            _ => {
                let count = rng.below(4);
                let list: Vec<Vec<u8>> = (0..count).map(|_| rng.pick(strv_pieces).to_vec()).collect();
                let mut command = format!("set_field_strv {} {} {count}", hex(&v), hex(&field));
                for s in &list {
                    command.push(' ');
                    command.push_str(&hex(s));
                }
                commands.push(command);
                ours.push(op_line("set_field_strv", vv.set_field_strv(&field, &list)));
            }
        }
    }

    // merge_object and merge_objectb: two values, the right winning.
    for _ in 0..5000 {
        let v = gen_objectish(rng);
        let m = gen_objectish(rng);
        let cmd = if rng.chance(2) { "merge" } else { "mergeb" };
        commands.push(format!("{cmd} {} {}", hex(&v), hex(&m)));
        let built = parse(&m);
        let r = if cmd == "merge" { parse(&v).merge_object(built) } else { parse(&v).merge_objectb(built) };
        ours.push(op_line(cmd, r));
    }

    // append_array, _nodup and _b: an element onto an array-ish value.
    for _ in 0..5000 {
        let v = gen_arrayish(rng);
        let mut element = Vec::new();
        gen_plain(rng, 2, &mut element);
        let cmd = rng.pick(&["append", "append_nodup", "appendb"]);
        commands.push(format!("{cmd} {} {}", hex(&v), hex(&element)));
        let built = parse(&element);
        let r = match cmd {
            "append_nodup" => parse(&v).append_array_nodup(built),
            "appendb" => parse(&v).append_arrayb(built),
            _ => parse(&v).append_array(built),
        };
        ours.push(op_line(cmd, r));
    }
    // append_nodup where the element is already present, so it is skipped.
    for _ in 0..2000 {
        let mut element = Vec::new();
        gen_plain(rng, 2, &mut element);
        let k = 1 + rng.below(3);
        let mut hay = vec![b'['];
        let pos = rng.below(k);
        for i in 0..k {
            if i > 0 {
                hay.push(b',');
            }
            if i == pos {
                hay.extend_from_slice(&element);
            } else {
                gen_plain(rng, 2, &mut hay);
            }
        }
        hay.push(b']');
        commands.push(format!("append_nodup {} {}", hex(&hay), hex(&element)));
        ours.push(op_line("append_nodup", parse(&hay).append_array_nodup(parse(&element))));
    }
    // Elements at and over the nesting limit drive the ELNRNG branch of
    // append: DEPTH_MAX is refused, DEPTH_MAX-1 accepted (into null and into
    // a non-empty array).
    let dm = json::DEPTH_MAX;
    for (open, close) in [(&b"["[..], &b"]"[..]), (&b"{\"a\":"[..], &b"}"[..])] {
        for n in [dm - 1, dm] {
            let deep = gen_nested(open, close, n);
            let bases: [(&str, &[u8]); 3] = [("append", b"null"), ("append", b"[1,2]"), ("appendb", b"[0]")];
            for (cmd, base) in bases {
                commands.push(format!("{cmd} {} {}", hex(base), hex(&deep)));
                let built = parse(&deep);
                let r = if cmd == "appendb" { parse(base).append_arrayb(built) } else { parse(base).append_array(built) };
                ours.push(op_line(cmd, r));
            }
        }
    }

    // filter: remove a handful of keys from an object-ish value.
    for _ in 0..5000 {
        let v = gen_objectish(rng);
        let count = rng.below(4);
        let keys: Vec<Vec<u8>> = (0..count).map(|_| gen_field(rng)).collect();
        let mut command = format!("filter {} {count}", hex(&v));
        for k in &keys {
            command.push(' ');
            command.push_str(&hex(k));
        }
        commands.push(command);
        ours.push(op_line("filter", parse(&v).filter(&keys)));
    }

    (commands, ours)
}

#[test]
fn matches_upstream_on_variant_ops() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_0901);
    let (commands, ours) = ops_cases(&mut rng);
    let starts = |p: &str| ours.iter().filter(|l| l.starts_with(p)).count();
    let exact = |s: &str| ours.iter().filter(|l| l.as_str() == s).count();
    let set_ok = starts("set_field r=1 ");
    let set_einval = exact("set_field r=-22");
    let set_euclean = exact("set_field r=-117");
    let merge0 = starts("merge r=0 ") + starts("mergeb r=0 ");
    let merge1 = starts("merge r=1 ") + starts("mergeb r=1 ");
    let merge_einval = exact("merge r=-22") + exact("mergeb r=-22");
    let append_ok = starts("append r=0 ") + starts("appendb r=0 ");
    let append_einval = exact("append r=-22") + exact("appendb r=-22");
    let append_deep = exact("append r=-48") + exact("appendb r=-48");
    let nodup_skip = starts("append_nodup r=0 ");
    let filter_removed = ours.iter().filter(|l| l.starts_with("filter r=") && !l.starts_with("filter r=0") && !l.starts_with("filter r=-")).count();
    let filter_zero = starts("filter r=0 ");
    eprintln!(
        "json variant ops: {} cases; set_field {set_ok} set / {set_einval} EINVAL / {set_euclean} EUCLEAN; \
         merge {merge0} noop / {merge1} merged / {merge_einval} EINVAL; append {append_ok} ok / {append_einval} EINVAL / \
         {append_deep} too deep; nodup {nodup_skip} skipped; filter {filter_removed} removed / {filter_zero} unchanged",
        commands.len(),
    );
    assert!(set_ok > 0 && set_einval > 0 && set_euclean > 0, "set_field corpus missed a branch");
    assert!(merge0 > 0 && merge1 > 0 && merge_einval > 0, "merge corpus missed a branch");
    assert!(append_ok > 0 && append_einval > 0 && append_deep > 0, "append corpus missed a branch");
    assert!(nodup_skip > 0, "append_nodup never skipped a duplicate");
    assert!(filter_removed > 0 && filter_zero > 0, "filter corpus missed a branch");
    oracle.compare("json variant ops", &commands, &ours);
}

// `tools/oracle/json-oracle.c` runs the same build programs through v263's
// variadic `sd_json_build()` (a `va_list` assembled with libffi) and prints
// the formatted result; every difference fails.

use sd_verified::json::BuildCmd;

/// Raw hex (no leading `x`), for the inline payload of a build token.
fn rawhex(b: &[u8]) -> String {
    hex(b)[1..].to_owned()
}

/// Valid-UTF-8, NUL-free byte strings for keys, strings and strv items.
const BWORDS: &[&[u8]] = &[b"a", b"", b"hi", b"name", b"\xc3\xa9", b"x/y", b"ZZ", b"k_1"];
/// Distinct keys for an object (deduplicated by the generator).
const BKEYS: &[&[u8]] = &[b"a", b"b", b"c", b"k1", b"k2", b"", b"x", b"\xc3\xa9"];

/// Boolean-string words for the `yes_no_string` dispatch field.
const BOOLWORDS: &[&[u8]] = &[b"yes", b"no", b"true", b"false", b"on", b"off", b"y", b"n", b"1", b"0", b"YES", b"Off"];

fn rand_bytes(rng: &mut Rng) -> Vec<u8> {
    let len = rng.below(10);
    (0..len).map(|_| rng.next() as u8).collect()
}

/// Appends the commands and the oracle tokens for one complete value, so
/// the program interprets to exactly one top-level value.
fn gen_bval(rng: &mut Rng, depth: usize, cmds: &mut Vec<BuildCmd>, toks: &mut Vec<String>) {
    let max = if depth == 0 { 13 } else { 15 };
    match rng.below(max) {
        0 => {
            let i = *rng.pick::<i64>(&[&0, &1, &-1, &42, &i64::MAX, &i64::MIN, &-7]);
            cmds.push(BuildCmd::Integer(i));
            toks.push(format!("i:{i}"));
        }
        1 => {
            let u = *rng.pick::<u64>(&[&0, &1, &42, &u64::MAX, &9223372036854775808]);
            cmds.push(BuildCmd::Unsigned(u));
            toks.push(format!("u:{u}"));
        }
        2 => {
            let b = rng.chance(2);
            cmds.push(BuildCmd::Boolean(b));
            toks.push(format!("b:{}", u8::from(b)));
        }
        3 => {
            cmds.push(BuildCmd::Null);
            toks.push("nul".to_owned());
        }
        4 => {
            if rng.chance(8) {
                cmds.push(BuildCmd::String(None));
                toks.push("s:-".to_owned());
            } else {
                let s = rng.pick(BWORDS).to_vec();
                toks.push(format!("s:{}", rawhex(&s)));
                cmds.push(BuildCmd::String(Some(s)));
            }
        }
        5 => {
            let bits = rng.next();
            cmds.push(BuildCmd::Real(f64::from_bits(bits)));
            toks.push(format!("r:{bits:016x}"));
        }
        6 => {
            if rng.chance(8) {
                cmds.push(BuildCmd::Variant(None));
                toks.push("v:-".to_owned());
            } else {
                let mut t = Vec::new();
                gen_plain(rng, 2, &mut t);
                let v = json::parse(&t, 0).result.expect("plain text parses");
                toks.push(format!("v:{}", rawhex(&t)));
                cmds.push(BuildCmd::Variant(Some(v)));
            }
        }
        7 => {
            if rng.chance(8) {
                cmds.push(BuildCmd::Literal(None));
                toks.push("l:-".to_owned());
            } else {
                let mut t = Vec::new();
                gen_plain(rng, 2, &mut t);
                toks.push(format!("l:{}", rawhex(&t)));
                cmds.push(BuildCmd::Literal(Some(t)));
            }
        }
        8 => {
            let n = rng.below(4);
            let list: Vec<Vec<u8>> = (0..n).map(|_| rng.pick(BWORDS).to_vec()).collect();
            let mut tk = format!("V:{n}");
            for s in &list {
                tk.push(':');
                tk.push_str(&rawhex(s));
            }
            toks.push(tk);
            cmds.push(BuildCmd::Strv(list));
        }
        9 => {
            let b = rand_bytes(rng);
            toks.push(format!("64:{}", rawhex(&b)));
            cmds.push(BuildCmd::Base64(b));
        }
        10 => {
            let b = rand_bytes(rng);
            toks.push(format!("32:{}", rawhex(&b)));
            cmds.push(BuildCmd::Base32hex(b));
        }
        11 => {
            let b = rand_bytes(rng);
            match rng.below(3) {
                0 => {
                    toks.push(format!("hx:{}", rawhex(&b)));
                    cmds.push(BuildCmd::Hex(b));
                }
                1 => {
                    toks.push(format!("oc:{}", rawhex(&b)));
                    cmds.push(BuildCmd::Octescape(b));
                }
                _ => {
                    toks.push(format!("ba:{}", rawhex(&b)));
                    cmds.push(BuildCmd::ByteArray(b));
                }
            }
        }
        12 => {
            let id: [u8; 16] = rng.bytes();
            if rng.chance(2) {
                toks.push(format!("id:{}", rawhex(&id)));
                cmds.push(BuildCmd::Id128(id));
            } else {
                toks.push(format!("uu:{}", rawhex(&id)));
                cmds.push(BuildCmd::Uuid(id));
            }
        }
        13 => {
            cmds.push(BuildCmd::ArrayBegin);
            toks.push("[".to_owned());
            let n = rng.below(4);
            for _ in 0..n {
                gen_bval(rng, depth.saturating_sub(1), cmds, toks);
            }
            cmds.push(BuildCmd::ArrayEnd);
            toks.push("]".to_owned());
        }
        _ => {
            cmds.push(BuildCmd::ObjectBegin);
            toks.push("{".to_owned());
            let n = rng.below(4);
            let mut used: Vec<Vec<u8>> = Vec::new();
            for _ in 0..n {
                let key = rng.pick(BKEYS).to_vec();
                if used.contains(&key) {
                    continue;
                }
                used.push(key.clone());
                if rng.chance(3) {
                    let flag = rng.chance(2);
                    toks.push(format!("c:{}:{}", u8::from(flag), rawhex(&key)));
                    cmds.push(BuildCmd::PairCondition(flag, Some(key)));
                } else {
                    toks.push(format!("p:{}", rawhex(&key)));
                    cmds.push(BuildCmd::Pair(Some(key)));
                }
                gen_bval(rng, depth.saturating_sub(1), cmds, toks);
            }
            cmds.push(BuildCmd::ObjectEnd);
            toks.push("}".to_owned());
        }
    }
}

/// The oracle command line and our line for one build program.
fn build_case(cmds: &[BuildCmd], toks: &[String]) -> (String, String) {
    let mut command = String::from("build");
    for t in toks {
        command.push(' ');
        command.push_str(t);
    }
    let line = op_line("build", Variant::build(cmds).map(|v| (0, v)));
    (command, line)
}

/// The build programs and our matching lines: random well-formed values of
/// the whole vocabulary, plus hand-written programs for each error branch.
fn build_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let mut push = |cmds: &[BuildCmd], toks: &[String]| {
        let (c, o) = build_case(cmds, toks);
        commands.push(c);
        ours.push(o);
    };

    // Random complete programs covering every ported command and nesting.
    for _ in 0..12000 {
        let mut cmds = Vec::new();
        let mut toks = Vec::new();
        gen_bval(rng, 3, &mut cmds, &mut toks);
        push(&cmds, &toks);
    }

    // Error branches, one program each.
    let s = |b: &[u8]| Some(b.to_vec());
    // EINVAL: a command in the wrong place.
    push(&[BuildCmd::ArrayEnd], &["]".to_owned()]);
    push(&[BuildCmd::ObjectEnd], &["}".to_owned()]);
    push(&[BuildCmd::ObjectBegin, BuildCmd::Integer(5), BuildCmd::ObjectEnd], &["{".to_owned(), "i:5".to_owned(), "}".to_owned()]);
    push(&[BuildCmd::ObjectBegin, BuildCmd::Pair(s(b"a")), BuildCmd::ObjectEnd], &["{".to_owned(), "p:61".to_owned(), "}".to_owned()]);
    push(&[BuildCmd::ObjectBegin, BuildCmd::ArrayEnd], &["{".to_owned(), "]".to_owned()]);
    push(&[BuildCmd::ArrayBegin, BuildCmd::ObjectEnd], &["[".to_owned(), "}".to_owned()]);
    push(&[BuildCmd::ArrayBegin, BuildCmd::Pair(s(b"a"))], &["[".to_owned(), "p:61".to_owned()]);
    // ENOTUNIQ: a repeated key.
    push(
        &[BuildCmd::ObjectBegin, BuildCmd::Pair(s(b"a")), BuildCmd::Integer(1), BuildCmd::Pair(s(b"a")), BuildCmd::Integer(2), BuildCmd::ObjectEnd],
        &["{".to_owned(), "p:61".to_owned(), "i:1".to_owned(), "p:61".to_owned(), "i:2".to_owned(), "}".to_owned()],
    );
    // EUCLEAN: invalid UTF-8 in a string and in a key.
    push(&[BuildCmd::String(s(b"\xff"))], &["s:ff".to_owned()]);
    push(&[BuildCmd::ObjectBegin, BuildCmd::Pair(s(b"\xff")), BuildCmd::Integer(1), BuildCmd::ObjectEnd], &["{".to_owned(), "p:ff".to_owned(), "i:1".to_owned(), "}".to_owned()]);
    // EINVAL: a null key is a non-string key new_object rejects.
    push(&[BuildCmd::ObjectBegin, BuildCmd::Pair(None), BuildCmd::Integer(1), BuildCmd::ObjectEnd], &["{".to_owned(), "p:-".to_owned(), "i:1".to_owned(), "}".to_owned()]);
    // Literal parse errors: empty text (ENODATA) and an unterminated object.
    push(&[BuildCmd::Literal(Some(Vec::new()))], &["l:".to_owned()]);
    push(&[BuildCmd::Literal(s(b"{"))], &["l:7b".to_owned()]);
    push(&[BuildCmd::Literal(s(b"[1,]"))], &["l:5b312c5d".to_owned()]);
    // ELNRNG: a literal nested past the limit, and an array element at it.
    let too_deep = gen_nested(b"[", b"]", json::DEPTH_MAX + 1);
    push(&[BuildCmd::Literal(Some(too_deep.clone()))], &[format!("l:{}", rawhex(&too_deep))]);
    let at_limit = gen_nested(b"[", b"]", json::DEPTH_MAX);
    let deep_v = json::parse(&at_limit, 0).result.expect("depth-max parses");
    push(
        &[BuildCmd::ArrayBegin, BuildCmd::Variant(Some(deep_v)), BuildCmd::ArrayEnd],
        &["[".to_owned(), format!("v:{}", rawhex(&at_limit)), "]".to_owned()],
    );
    // A false condition suppresses the key and its value; a true one keeps
    // them. Both with a following real pair, to show the order.
    push(
        &[
            BuildCmd::ObjectBegin,
            BuildCmd::PairCondition(false, s(b"skip")),
            BuildCmd::Integer(1),
            BuildCmd::Pair(s(b"keep")),
            BuildCmd::Integer(2),
            BuildCmd::ObjectEnd,
        ],
        &["{".to_owned(), "c:0:736b6970".to_owned(), "i:1".to_owned(), "p:6b656570".to_owned(), "i:2".to_owned(), "}".to_owned()],
    );
    // A false condition suppressing a nested array value.
    push(
        &[
            BuildCmd::ObjectBegin,
            BuildCmd::PairCondition(false, s(b"a")),
            BuildCmd::ArrayBegin,
            BuildCmd::Integer(1),
            BuildCmd::ArrayEnd,
            BuildCmd::ObjectEnd,
        ],
        &["{".to_owned(), "c:0:61".to_owned(), "[".to_owned(), "i:1".to_owned(), "]".to_owned(), "}".to_owned()],
    );

    (commands, ours)
}

#[test]
fn matches_upstream_on_build() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_0a00);
    let (commands, ours) = build_cases(&mut rng);
    let starts = |p: &str| ours.iter().filter(|l| l.starts_with(p)).count();
    let exact = |s: &str| ours.iter().filter(|l| l.as_str() == s).count();
    let ok = starts("build r=0 ");
    let einval = exact("build r=-22");
    let euclean = exact("build r=-117");
    let enotuniq = exact("build r=-76");
    let enodata = exact("build r=-61");
    let elnrng = exact("build r=-48");
    eprintln!(
        "json build: {} programs; {ok} built / {einval} EINVAL / {euclean} EUCLEAN / {enotuniq} ENOTUNIQ / \
         {enodata} ENODATA / {elnrng} ELNRNG",
        commands.len(),
    );
    assert!(ok > 0, "build corpus produced no value");
    assert!(einval > 0 && euclean > 0 && enotuniq > 0, "build error corpus missed a branch");
    assert!(enodata > 0 && elnrng > 0, "build error corpus missed ENODATA/ELNRNG");
    oracle.compare("json build", &commands, &ours);
}

// `tools/oracle/json-oracle.c` drives the real C `sd_json_dispatch()` through
// a fixed struct+table driver (no va_list is needed): a userdata buffer of
// one slot per field, each field's `.offset` pointing at its slot, and the
// slot formatted by its dispatcher after the call. Ours walks the object the
// same way; every byte of the return value and the slots must match.

/// The dispatchers the oracle knows, by their driver codes.
const DISPCODES: &[&str] = &[
    "cs", "s", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "dbl", "bool", "ibool", "tri", "var", "varn", "id128", "uid",
    "unsup", "none",
    // json-util.c dispatchers (L1.7, issue #313).
    "sne", "lvl", "af", "ifi", "jid", "yn", "ba", "ub64", "uhex", "uhex32", "ina", "in6a", "inad",
];

/// The `.type` codes the oracle knows (`inv` is `_SD_JSON_VARIANT_TYPE_INVALID`).
const TYPECODES: &[&str] = &["inv", "str", "int", "uint", "real", "num", "bool", "arr", "obj", "null"];

/// Whether a dispatcher accepts a numeric string through `safe_ato*` — the
/// fallback this port defers. Such a field must not be fed a bare JSON
/// string that would reach the dispatcher (i.e. with `.type` `inv` or `str`).
fn fallback_numeric(dcode: &str) -> bool {
    // The json-util dispatchers lvl/af/ifi/jid reach sd_json_dispatch_int /
    // sd_json_dispatch_uint32, so they inherit the same deferred fallback.
    matches!(
        dcode,
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "dbl" | "uid" | "lvl" | "af" | "ifi" | "jid"
    )
}

fn dispatcher_of(code: &str) -> Option<json::Dispatcher> {
    use json::Dispatcher::*;
    Some(match code {
        "cs" => ConstString,
        "s" => String,
        "i8" => Int8,
        "i16" => Int16,
        "i32" => Int32,
        "i64" => Int64,
        "u8" => Uint8,
        "u16" => Uint16,
        "u32" => Uint32,
        "u64" => Uint64,
        "dbl" => Double,
        "bool" => Stdbool,
        "ibool" => Intbool,
        "tri" => Tristate,
        "var" => Variant,
        "varn" => VariantNoref,
        "id128" => Id128,
        "uid" => UidGid,
        "unsup" => Unsupported,
        "sne" => StringNonEmpty,
        "lvl" => LogLevel,
        "af" => AddressFamily,
        "ifi" => Ifindex,
        "jid" => JobId,
        "yn" => YesNoString,
        "ba" => ByteArrayIovec,
        "ub64" => Unbase64Iovec,
        "uhex" => UnhexIovec,
        "uhex32" => UnhexIovec32,
        "ina" => InAddr,
        "in6a" => In6Addr,
        "inad" => InAddrData,
        _ => return None,
    })
}

fn jsontype_of(code: &str) -> Option<JsonType> {
    Some(match code {
        "str" => JsonType::String,
        "int" => JsonType::Integer,
        "uint" => JsonType::Unsigned,
        "real" => JsonType::Real,
        "num" => JsonType::Number,
        "bool" => JsonType::Boolean,
        "arr" => JsonType::Array,
        "obj" => JsonType::Object,
        "null" => JsonType::Null,
        _ => return None,
    })
}

/// A slot formatted exactly as the oracle's `print_slot()` does.
fn fmt_slot(code: &str, slot: &json::Slot) -> String {
    use json::Slot;
    match (code, slot) {
        ("cs" | "s" | "sne", Slot::Str(o)) => o.as_ref().map_or_else(|| "-".to_owned(), |b| hex(b)),
        ("i8" | "i16" | "i32" | "i64", Slot::I64(i)) => format!("{i}"),
        ("u8" | "u16" | "u32" | "u64" | "uid" | "jid", Slot::U64(u)) => format!("{u}"),
        ("dbl", Slot::Real(o)) => format!("{:016x}", o.map_or(0x7ff8_0000_0000_0000u64, f64::to_bits)),
        ("bool", Slot::Bool(b)) => u8::from(*b).to_string(),
        ("ibool" | "tri" | "lvl" | "af" | "ifi" | "yn", Slot::Int(i)) => format!("{i}"),
        ("var" | "varn", Slot::Var(o)) => o.as_ref().map_or_else(|| "-".to_owned(), fmt0),
        ("id128", Slot::Id128(id)) => id.iter().map(|b| format!("{b:02x}")).collect(),
        ("ba" | "ub64" | "uhex" | "uhex32", Slot::Iovec(b)) => format!("{}:{}", b.len(), rawhex(b)),
        ("ina", Slot::In4(b)) => rawhex(b),
        ("in6a", Slot::In6(b)) => rawhex(b),
        ("inad", Slot::InData(family, b)) => format!("{family}:{}", rawhex(b)),
        // "none" / "unsup" (Slot::Unit), or an unreachable variant mismatch.
        _ => "-".to_owned(),
    }
}

type FieldSpec = (Vec<u8>, &'static str, &'static str, u32);

/// The oracle command and our line for one dispatch: an object (`None` is a
/// NULL variant, which dispatch treats as an empty object), the global flags,
/// and the table fields.
fn dispatch_line(obj: Option<&[u8]>, gflags: u32, fields: &[FieldSpec]) -> (String, String) {
    let objtok = obj.map_or_else(|| "-".to_owned(), hex);
    let mut cmd = format!("dispatch {gflags} {objtok} {}", fields.len());
    for (name, tcode, dcode, fflags) in fields {
        cmd.push(' ');
        cmd.push_str(&format!("{}:{tcode}:{dcode}:{fflags}", rawhex(name)));
    }

    let table: Vec<json::DispatchField> = fields
        .iter()
        .map(|(name, tcode, dcode, fflags)| json::DispatchField {
            name: name.clone(),
            typ: jsontype_of(tcode),
            dispatcher: dispatcher_of(dcode),
            flags: *fflags,
        })
        .collect();
    let object = match obj {
        Some(t) => json::parse(t, 0).result.expect("dispatch object parses"),
        None => Variant::Object(Vec::new()),
    };
    let d = json::dispatch(&object, &table, gflags);
    let mut line = format!("dispatch r={}", match d.result {
        Ok(x) => x,
        Err(e) => -e,
    });
    for ((_, _, dcode, _), slot) in fields.iter().zip(d.slots.iter()) {
        line.push(' ');
        line.push_str(&fmt_slot(dcode, slot));
    }
    (cmd, line)
}

fn quote(b: &[u8]) -> Vec<u8> {
    let mut v = vec![b'"'];
    v.extend_from_slice(b);
    v.push(b'"');
    v
}

/// A JSON string / array / object value for a dispatch field. Several
/// shapes feed the json-util string dispatchers: boolean words (`yn`), hex
/// (`uhex`/`uhex32`) and Base64 (`ub64`).
fn gen_dispatch_string_value(rng: &mut Rng) -> Vec<u8> {
    match rng.below(20) {
        0 => quote(rng.pick::<[u8]>(BWORDS)),
        1 => b"\"0123456789abcdef0123456789abcdef\"".to_vec(),
        2 => b"\"12345678-9abc-def0-1234-56789abcdef0\"".to_vec(),
        3 => b"\"5\"".to_vec(),
        4 => b"\"zzz\"".to_vec(),
        5 => quote(b""),
        // Boolean strings for yes_no_string.
        6 => quote(rng.pick::<[u8]>(BOOLWORDS)),
        // Hex for the unhex iovecs (even and odd length, and 32 bytes).
        7 => b"\"deadbeef\"".to_vec(),
        8 => b"\"abc\"".to_vec(),
        9 => b"\"0011223344556677889900aabbccddeeff00112233445566778899aabbccddee\"".to_vec(),
        10 => b"\"zz\"".to_vec(),
        // Base64 for the unbase64 iovec (valid, padded, and invalid).
        11 => b"\"aGVsbG8=\"".to_vec(),
        12 => b"\"YWJjZA==\"".to_vec(),
        13 => b"\"!!!!\"".to_vec(),
        14 => b"\"\"".to_vec(),
        // IP-address strings for in_addr / in6_addr / in_addr_data.
        15 => b"\"1.2.3.4\"".to_vec(),
        16 => b"\"::1\"".to_vec(),
        17 => b"\"::ffff:1.2.3.4\"".to_vec(),
        18 => b"\"2001:db8::1\"".to_vec(),
        _ => quote(rng.pick::<[u8]>(BWORDS)),
    }
}

/// A JSON value text for a dispatch field. When `allow_string` is false a
/// bare string is never produced (the deferred `safe_ato*` fallback).
fn gen_dispatch_value(rng: &mut Rng, allow_string: bool) -> Vec<u8> {
    if allow_string && rng.chance(3) {
        return gen_dispatch_string_value(rng);
    }
    match rng.below(30) {
        0 => b"null".to_vec(),
        1 => b"true".to_vec(),
        2 => b"false".to_vec(),
        3 => b"0".to_vec(),
        4 => b"1".to_vec(),
        5 => b"-1".to_vec(),
        6 => b"127".to_vec(),
        7 => b"128".to_vec(),
        8 => b"255".to_vec(),
        9 => b"256".to_vec(),
        10 => b"-129".to_vec(),
        11 => b"32768".to_vec(),
        12 => b"65536".to_vec(),
        13 => b"2147483648".to_vec(),
        14 => b"4294967295".to_vec(),
        15 => b"4294967296".to_vec(),
        16 => b"18446744073709551615".to_vec(),
        17 => b"9223372036854775807".to_vec(),
        18 => b"3.14".to_vec(),
        19 => b"-0.5".to_vec(),
        20 => b"1000".to_vec(),
        21 => b"65535".to_vec(),
        22 => b"[\"a\",\"b\"]".to_vec(),
        23 => b"[\"a\",1]".to_vec(),
        24 => b"[]".to_vec(),
        // Byte arrays for byte_array_iovec (in range, out of range, negative).
        25 => b"[1,2,3]".to_vec(),
        26 => b"[255,0,128]".to_vec(),
        27 => b"[256]".to_vec(),
        28 => b"[-1]".to_vec(),
        _ => b"{}".to_vec(),
    }
}

fn gen_gflags(rng: &mut Rng) -> u32 {
    // Never SD_JSON_STRICT globally: it would reach string fields, whose
    // STRICT check (string_is_safe) is deferred.
    let mut f = 0;
    if rng.chance(3) {
        f |= json::DISPATCH_PERMISSIVE;
    }
    if rng.chance(3) {
        f |= json::DISPATCH_ALLOW_EXTENSIONS;
    }
    if rng.chance(5) {
        f |= json::DISPATCH_NULLABLE;
    }
    if rng.chance(5) {
        f |= json::DISPATCH_REFUSE_NULL;
    }
    if rng.chance(4) {
        f |= json::DISPATCH_NULL_TO_ZERO;
    }
    // SD_JSON_RELAX is read only by the json-util dispatchers (lvl/af/ifi);
    // no base dispatcher or the dispatch loop itself looks at it.
    if rng.chance(4) {
        f |= json::DISPATCH_RELAX;
    }
    f
}

fn gen_fflags(rng: &mut Rng, dcode: &str) -> u32 {
    let mut f = 0;
    if rng.chance(3) {
        f |= json::DISPATCH_MANDATORY;
    }
    if rng.chance(5) {
        f |= json::DISPATCH_NULLABLE;
    }
    if rng.chance(6) {
        f |= json::DISPATCH_REFUSE_NULL;
    }
    if rng.chance(4) {
        f |= json::DISPATCH_NULL_TO_ZERO;
    }
    if rng.chance(4) {
        f |= json::DISPATCH_PERMISSIVE;
    }
    // STRICT only where its handling is ported: not for the string
    // dispatchers (cs/s/sne), whose STRICT string_is_safe check is deferred.
    if !matches!(dcode, "cs" | "s" | "sne") && rng.chance(4) {
        f |= json::DISPATCH_STRICT;
    }
    // RELAX changes lvl/af/ifi; harmless elsewhere.
    if rng.chance(4) {
        f |= json::DISPATCH_RELAX;
    }
    f
}

fn dispatch_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut specs: Vec<(Option<Vec<u8>>, u32, Vec<FieldSpec>)> = Vec::new();

    for _ in 0..16000 {
        let nfields = 1 + rng.below(4);
        let mut fields: Vec<FieldSpec> = Vec::new();
        for _ in 0..nfields {
            let name = rng.pick::<[u8]>(BKEYS).to_vec();
            let dcode: &str = rng.pick(DISPCODES);
            let tcode: &str = rng.pick(TYPECODES);
            let ff = gen_fflags(rng, dcode);
            fields.push((name, tcode, dcode, ff));
        }
        let gf = gen_gflags(rng);
        match rng.below(12) {
            0 => specs.push((None, gf, fields)),
            1 => specs.push((Some(b"[]".to_vec()), gf, fields)),
            2 => specs.push((Some(b"5".to_vec()), gf, fields)),
            3 => specs.push((Some(b"null".to_vec()), gf, fields)),
            4 => specs.push((Some(b"\"x\"".to_vec()), gf, fields)),
            _ => {
                let mut text = vec![b'{'];
                let mut used: Vec<Vec<u8>> = Vec::new();
                let mut first = true;
                for _ in 0..rng.below(5) {
                    let key: Vec<u8> = if rng.chance(4) {
                        rng.pick::<[u8]>(BKEYS).to_vec()
                    } else {
                        fields[rng.below(fields.len())].0.clone()
                    };
                    if used.iter().any(|u| u == &key) {
                        continue;
                    }
                    used.push(key.clone());
                    let allow = match fields.iter().find(|f| f.0 == key) {
                        Some(f) => !(fallback_numeric(f.2) && matches!(f.1, "inv" | "str")),
                        None => true,
                    };
                    let val = gen_dispatch_value(rng, allow);
                    if !first {
                        text.push(b',');
                    }
                    first = false;
                    text.extend_from_slice(&quote(&key));
                    text.push(b':');
                    text.extend_from_slice(&val);
                }
                text.push(b'}');
                specs.push((Some(text), gf, fields));
            }
        }
    }

    // Hand-written cases, one per branch, named by their expected outcome.
    let f = |name: &[u8], t: &'static str, d: &'static str, fl: u32| -> FieldSpec { (name.to_vec(), t, d, fl) };
    let obj = |t: &[u8]| Some(t.to_vec());
    // unsupported field present -> EINVAL.
    specs.push((obj(b"{\"a\":1}"), 0, vec![f(b"a", "inv", "unsup", 0)]));
    // mandatory field missing -> ENXIO; present -> handled.
    specs.push((obj(b"{}"), 0, vec![f(b"a", "inv", "i64", json::DISPATCH_MANDATORY)]));
    specs.push((obj(b"{\"a\":7}"), 0, vec![f(b"a", "inv", "i64", json::DISPATCH_MANDATORY)]));
    // type mismatch -> EINVAL; with NULLABLE a null passes.
    specs.push((obj(b"{\"a\":\"s\"}"), 0, vec![f(b"a", "int", "i64", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "int", "i64", json::DISPATCH_NULLABLE)]));
    // refuse-null -> EINVAL.
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "i64", json::DISPATCH_REFUSE_NULL)]));
    // unknown field -> EADDRNOTAVAIL; with ALLOW_EXTENSIONS -> ok.
    specs.push((obj(b"{\"z\":1}"), 0, vec![f(b"a", "inv", "i64", 0)]));
    specs.push((obj(b"{\"z\":1}"), json::DISPATCH_ALLOW_EXTENSIONS, vec![f(b"a", "inv", "i64", 0)]));
    // range errors.
    specs.push((obj(b"{\"a\":128}"), 0, vec![f(b"a", "inv", "i8", 0)]));
    specs.push((obj(b"{\"a\":256}"), 0, vec![f(b"a", "inv", "u8", 0)]));
    specs.push((obj(b"{\"a\":4294967296}"), 0, vec![f(b"a", "inv", "u32", 0)]));
    // STRICT reserved value -> ERANGE.
    specs.push((obj(b"{\"a\":18446744073709551615}"), 0, vec![f(b"a", "inv", "u64", json::DISPATCH_STRICT)]));
    // uid validity.
    specs.push((obj(b"{\"a\":4294967295}"), 0, vec![f(b"a", "inv", "uid", 0)]));
    specs.push((obj(b"{\"a\":65535}"), 0, vec![f(b"a", "inv", "uid", 0)]));
    specs.push((obj(b"{\"a\":1000}"), 0, vec![f(b"a", "inv", "uid", 0)]));
    // id128 valid and invalid.
    specs.push((obj(b"{\"a\":\"0123456789abcdef0123456789abcdef\"}"), 0, vec![f(b"a", "inv", "id128", 0)]));
    specs.push((obj(b"{\"a\":\"nope\"}"), 0, vec![f(b"a", "inv", "id128", 0)]));
    // double: real, null (NaN), string-formatted is deferred so not tested.
    specs.push((obj(b"{\"a\":2.5}"), 0, vec![f(b"a", "inv", "dbl", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "dbl", 0)]));
    // null numeric defaults, with and without NULL_TO_ZERO.
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "i32", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "u16", json::DISPATCH_NULL_TO_ZERO)]));
    // variant / variant_noref store the value.
    specs.push((obj(b"{\"a\":[1,2]}"), 0, vec![f(b"a", "inv", "var", 0)]));
    specs.push((obj(b"{\"a\":{\"k\":1}}"), 0, vec![f(b"a", "inv", "varn", 0)]));
    // a field with no callback: marked present, nothing written.
    specs.push((obj(b"{\"a\":1}"), 0, vec![f(b"a", "inv", "none", 0)]));
    // several fields together.
    specs.push((
        obj(b"{\"a\":\"hi\",\"b\":true,\"c\":[\"p\",\"q\"]}"),
        0,
        vec![f(b"a", "str", "s", 0), f(b"b", "bool", "bool", 0), f(b"c", "inv", "var", 0)],
    ));

    // json-util.c dispatchers (L1.7, issue #313), one case per branch.
    // string_non_empty: non-empty string; empty and null -> NULL; non-string -> EINVAL.
    specs.push((obj(b"{\"a\":\"hi\"}"), 0, vec![f(b"a", "inv", "sne", 0)]));
    specs.push((obj(b"{\"a\":\"\"}"), 0, vec![f(b"a", "inv", "sne", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "sne", 0)]));
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "sne", 0)]));
    // log_level: valid, out of range, null (default/relax/strict), relaxed negative.
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "lvl", 0)]));
    specs.push((obj(b"{\"a\":8}"), 0, vec![f(b"a", "inv", "lvl", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "lvl", 0)]));
    specs.push((obj(b"{\"a\":null}"), json::DISPATCH_RELAX, vec![f(b"a", "inv", "lvl", 0)]));
    specs.push((obj(b"{\"a\":null}"), json::DISPATCH_STRICT, vec![f(b"a", "inv", "lvl", 0)]));
    specs.push((obj(b"{\"a\":-3}"), json::DISPATCH_RELAX, vec![f(b"a", "inv", "lvl", 0)]));
    specs.push((obj(b"{\"a\":-3}"), 0, vec![f(b"a", "inv", "lvl", 0)]));
    // address_family: AF_INET, AF_INET6, AF_UNSPEC (relax/not), null relaxed, out of range, negative.
    specs.push((obj(b"{\"a\":2}"), 0, vec![f(b"a", "inv", "af", 0)]));
    specs.push((obj(b"{\"a\":10}"), 0, vec![f(b"a", "inv", "af", 0)]));
    specs.push((obj(b"{\"a\":0}"), 0, vec![f(b"a", "inv", "af", 0)]));
    specs.push((obj(b"{\"a\":0}"), json::DISPATCH_RELAX, vec![f(b"a", "inv", "af", 0)]));
    specs.push((obj(b"{\"a\":null}"), json::DISPATCH_RELAX, vec![f(b"a", "inv", "af", 0)]));
    specs.push((obj(b"{\"a\":3}"), 0, vec![f(b"a", "inv", "af", 0)]));
    specs.push((obj(b"{\"a\":-1}"), 0, vec![f(b"a", "inv", "af", 0)]));
    // ifindex: positive, zero (relax/not), null, negative.
    specs.push((obj(b"{\"a\":3}"), 0, vec![f(b"a", "inv", "ifi", 0)]));
    specs.push((obj(b"{\"a\":0}"), 0, vec![f(b"a", "inv", "ifi", 0)]));
    specs.push((obj(b"{\"a\":0}"), json::DISPATCH_RELAX, vec![f(b"a", "inv", "ifi", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "ifi", 0)]));
    specs.push((obj(b"{\"a\":-5}"), 0, vec![f(b"a", "inv", "ifi", 0)]));
    // job_id: non-zero, zero -> EINVAL, null -> 0, out of range.
    specs.push((obj(b"{\"a\":7}"), 0, vec![f(b"a", "inv", "jid", 0)]));
    specs.push((obj(b"{\"a\":0}"), 0, vec![f(b"a", "inv", "jid", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "jid", 0)]));
    specs.push((obj(b"{\"a\":4294967296}"), 0, vec![f(b"a", "inv", "jid", 0)]));
    // yes_no_string: yes, off, bad string, non-string, null.
    specs.push((obj(b"{\"a\":\"yes\"}"), 0, vec![f(b"a", "inv", "yn", 0)]));
    specs.push((obj(b"{\"a\":\"off\"}"), 0, vec![f(b"a", "inv", "yn", 0)]));
    specs.push((obj(b"{\"a\":\"maybe\"}"), 0, vec![f(b"a", "inv", "yn", 0)]));
    specs.push((obj(b"{\"a\":1}"), 0, vec![f(b"a", "inv", "yn", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "yn", 0)]));
    // byte_array_iovec: bytes, out of range, negative, non-unsigned element, null, non-array.
    specs.push((obj(b"{\"a\":[1,2,255]}"), 0, vec![f(b"a", "inv", "ba", 0)]));
    specs.push((obj(b"{\"a\":[256]}"), 0, vec![f(b"a", "inv", "ba", 0)]));
    specs.push((obj(b"{\"a\":[-1]}"), 0, vec![f(b"a", "inv", "ba", 0)]));
    specs.push((obj(b"{\"a\":[\"x\"]}"), 0, vec![f(b"a", "inv", "ba", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "ba", 0)]));
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "ba", 0)]));
    // unhex_iovec: valid, odd length (EPIPE), bad digit (EINVAL), non-string, null.
    specs.push((obj(b"{\"a\":\"deadbeef\"}"), 0, vec![f(b"a", "inv", "uhex", 0)]));
    specs.push((obj(b"{\"a\":\"abc\"}"), 0, vec![f(b"a", "inv", "uhex", 0)]));
    specs.push((obj(b"{\"a\":\"zz\"}"), 0, vec![f(b"a", "inv", "uhex", 0)]));
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "uhex", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "uhex", 0)]));
    // unhex_iovec32: exactly 32 bytes, else EINVAL.
    specs.push((
        obj(b"{\"a\":\"0011223344556677889900aabbccddeeff00112233445566778899aabbccddee\"}"),
        0,
        vec![f(b"a", "inv", "uhex32", 0)],
    ));
    specs.push((obj(b"{\"a\":\"deadbeef\"}"), 0, vec![f(b"a", "inv", "uhex32", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "uhex32", 0)]));
    // unbase64_iovec: valid, invalid, non-string, null.
    specs.push((obj(b"{\"a\":\"aGVsbG8=\"}"), 0, vec![f(b"a", "inv", "ub64", 0)]));
    specs.push((obj(b"{\"a\":\"!!!!\"}"), 0, vec![f(b"a", "inv", "ub64", 0)]));
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "ub64", 0)]));
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "ub64", 0)]));

    // in_addr (ina): IPv4 dotted-quad string, byte array, null; and the
    // acceptance edges of glibc inet_pton for AF_INET.
    specs.push((obj(b"{\"a\":\"1.2.3.4\"}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":\"0.0.0.0\"}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":\"255.255.255.255\"}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":\"01.2.3.4\"}"), 0, vec![f(b"a", "inv", "ina", 0)])); // leading zero
    specs.push((obj(b"{\"a\":\"1.2.3.04\"}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":\"256.1.1.1\"}"), 0, vec![f(b"a", "inv", "ina", 0)])); // out of range
    specs.push((obj(b"{\"a\":\"1.2.3\"}"), 0, vec![f(b"a", "inv", "ina", 0)])); // too few
    specs.push((obj(b"{\"a\":\"1.2.3.4.5\"}"), 0, vec![f(b"a", "inv", "ina", 0)])); // too many
    specs.push((obj(b"{\"a\":\"1.2.3.\"}"), 0, vec![f(b"a", "inv", "ina", 0)])); // trailing dot
    specs.push((obj(b"{\"a\":\"1.2.3.4a\"}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":\"\"}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":\"::1\"}"), 0, vec![f(b"a", "inv", "ina", 0)])); // IPv6 is not IPv4
    specs.push((obj(b"{\"a\":[1,2,3,4]}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":[0,0,0,0]}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":[1,2,3]}"), 0, vec![f(b"a", "inv", "ina", 0)])); // wrong size
    specs.push((obj(b"{\"a\":[1,2,3,4,5]}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":[256,0,0,0]}"), 0, vec![f(b"a", "inv", "ina", 0)])); // byte out of range
    specs.push((obj(b"{\"a\":[-1,0,0,0]}"), 0, vec![f(b"a", "inv", "ina", 0)])); // not unsigned
    specs.push((obj(b"{\"a\":[\"x\",0,0,0]}"), 0, vec![f(b"a", "inv", "ina", 0)]));
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "ina", 0)])); // not array/string
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "ina", 0)]));

    // in6_addr (in6a): IPv6 string forms (`::`, compression, embedded IPv4),
    // byte array, null; and the inet_pton AF_INET6 acceptance edges.
    specs.push((obj(b"{\"a\":\"::\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"::1\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"1::\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:7:8\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"2001:db8::1\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"::ffff:1.2.3.4\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // embedded IPv4
    specs.push((obj(b"{\"a\":\"::1.2.3.4\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:7::\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:7:8:9\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // too many
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:7\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // too few, no ::
    specs.push((obj(b"{\"a\":\"1::2::3\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // two ::
    specs.push((obj(b"{\"a\":\"12345::\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // 5 hex digits
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:7:8:\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // trailing colon
    specs.push((obj(b"{\"a\":\"::g\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // bad digit
    specs.push((obj(b"{\"a\":\":\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\":::\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":\"1.2.3.4\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // IPv4 is not IPv6
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:7:1.2.3.4\"}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // no room for v4
    specs.push((obj(b"{\"a\":\"1:2:3:4:5:6:1.2.3.4\"}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":[1,2,3,4]}"), 0, vec![f(b"a", "inv", "in6a", 0)])); // wrong size
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "in6a", 0)]));
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "in6a", 0)]));

    // in_addr_data (inad): auto family from string (IPv4 then IPv6), byte
    // array sized by family, null (AF_UNSPEC); its array path checks
    // integers (not just unsigneds) in range 0..=255.
    specs.push((obj(b"{\"a\":\"1.2.3.4\"}"), 0, vec![f(b"a", "inv", "inad", 0)])); // -> AF_INET
    specs.push((obj(b"{\"a\":\"::1\"}"), 0, vec![f(b"a", "inv", "inad", 0)])); // -> AF_INET6
    specs.push((obj(b"{\"a\":\"::ffff:1.2.3.4\"}"), 0, vec![f(b"a", "inv", "inad", 0)]));
    specs.push((obj(b"{\"a\":\"0.0.0.0\"}"), 0, vec![f(b"a", "inv", "inad", 0)]));
    specs.push((obj(b"{\"a\":\"01.2.3.4\"}"), 0, vec![f(b"a", "inv", "inad", 0)])); // neither
    specs.push((obj(b"{\"a\":\"nope\"}"), 0, vec![f(b"a", "inv", "inad", 0)]));
    specs.push((obj(b"{\"a\":\"\"}"), 0, vec![f(b"a", "inv", "inad", 0)]));
    specs.push((obj(b"{\"a\":[1,2,3,4]}"), 0, vec![f(b"a", "inv", "inad", 0)])); // -> AF_INET
    specs.push((obj(b"{\"a\":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]}"), 0, vec![f(b"a", "inv", "inad", 0)])); // -> AF_INET6
    specs.push((obj(b"{\"a\":[1,2,3]}"), 0, vec![f(b"a", "inv", "inad", 0)])); // wrong size
    specs.push((obj(b"{\"a\":[1,2,3,4,5]}"), 0, vec![f(b"a", "inv", "inad", 0)]));
    specs.push((obj(b"{\"a\":[256,2,3,4]}"), 0, vec![f(b"a", "inv", "inad", 0)])); // out of range
    specs.push((obj(b"{\"a\":[-1,2,3,4]}"), 0, vec![f(b"a", "inv", "inad", 0)])); // negative integer
    specs.push((obj(b"{\"a\":[\"x\",2,3,4]}"), 0, vec![f(b"a", "inv", "inad", 0)])); // non-integer
    specs.push((obj(b"{\"a\":5}"), 0, vec![f(b"a", "inv", "inad", 0)])); // not array/string
    specs.push((obj(b"{\"a\":null}"), 0, vec![f(b"a", "inv", "inad", 0)])); // -> AF_UNSPEC

    let mut commands = Vec::new();
    let mut ours = Vec::new();
    for (o, gf, fields) in &specs {
        let (c, line) = dispatch_line(o.as_deref(), *gf, fields);
        commands.push(c);
        ours.push(line);
    }
    (commands, ours)
}

#[test]
fn matches_upstream_on_dispatch() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_0b00);
    let (commands, ours) = dispatch_cases(&mut rng);
    let exact = |s: &str| ours.iter().filter(|l| l.as_str() == s).count();
    let starts = |p: &str| ours.iter().filter(|l| l.starts_with(p)).count();
    let ok = starts("dispatch r=0") + starts("dispatch r=1") + starts("dispatch r=2") + starts("dispatch r=3");
    let einval = starts("dispatch r=-22");
    let enxio = exact("dispatch r=-6 0");
    let eaddr = starts("dispatch r=-99");
    let erange = starts("dispatch r=-34");
    eprintln!(
        "json dispatch: {} cases; {ok} handled / {einval} EINVAL / {enxio} ENXIO / {eaddr} EADDRNOTAVAIL / {erange} ERANGE",
        commands.len(),
    );
    assert!(ok > 0, "no dispatch succeeded");
    assert!(einval > 0 && enxio > 0 && eaddr > 0 && erange > 0, "dispatch corpus missed a branch");
    oracle.compare("json dispatch", &commands, &ours);
}

// `tools/oracle/json-oracle.c` runs `json_dashify()` / `json_underscorify()`
// over the same byte strings; both stop at the first NUL (a C string).

const DASH_BYTES: &[u8] = b"-+_abZ09/.=:\xc3\xa9 ";

fn gen_dash_word(rng: &mut Rng) -> Vec<u8> {
    let len = rng.below(10);
    (0..len).map(|_| DASH_BYTES[rng.below(DASH_BYTES.len())]).collect()
}

/// Our line for a dashify/underscorify command, matching the oracle (which
/// prints `strlen` bytes, i.e. up to the first NUL).
fn dash_line(cmd: &str, input: &[u8]) -> (String, String) {
    let mut p = input.to_vec();
    if cmd == "dashify" {
        json::json_dashify(&mut p);
    } else {
        json::json_underscorify(&mut p);
    }
    let end = p.iter().position(|&b| b == 0).unwrap_or(p.len());
    let out = &p[..end];
    (format!("{cmd} {}", hex(input)), format!("{cmd} {}:{}", out.len(), &hex(out)[1..]))
}

fn dash_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let mut push = |cmd: &str, input: &[u8]| {
        let (c, o) = dash_line(cmd, input);
        commands.push(c);
        ours.push(o);
    };
    for _ in 0..4000 {
        let w = gen_dash_word(rng);
        push("dashify", &w);
        push("underscorify", &w);
    }
    // Hand-written: each special byte, an embedded NUL (stop there), empty.
    for w in [&b""[..], b"-", b"+", b"_", b"a-b+c_d", b"no_special", b"x\x00-y", b"\x00"] {
        push("dashify", w);
        push("underscorify", w);
    }
    (commands, ours)
}

#[test]
fn matches_upstream_on_dashify() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_0b0d);
    let (commands, ours) = dash_cases(&mut rng);
    eprintln!("json dashify/underscorify: {} cases", commands.len());
    oracle.compare("json dashify/underscorify", &commands, &ours);
}

// `tools/oracle/json-oracle.c` drives a real v263 `JsonStream` on byte
// buffers (through a memfd, no socket, no event loop) for the pure framing
// core ported in `sd_verified::json_stream` (L1.8, issue #314): `framein`
// cuts a buffer into messages at the delimiter, `frameout` turns a value
// into the bytes the stream would send.

/// `len:hexdigits` of some bytes, as the oracle prints a message and the
/// leftover (empty is `0:`).
fn lenhex(b: &[u8]) -> String {
    if b.is_empty() {
        "0:".to_owned()
    } else {
        format!("{}:{}", b.len(), &hex(b)[1..])
    }
}

/// The delimiter as a command argument: `-` for the single-NUL (varlink)
/// delimiter (the empty slice), otherwise `x` and hex.
fn delim_arg(delim: &[u8]) -> String {
    if delim.is_empty() {
        "-".to_owned()
    } else {
        hex(delim)
    }
}

/// Our line for a `framein DELIM BUFFER` command, matching the oracle.
fn framein_line(delim: &[u8], buf: &[u8]) -> (String, String) {
    let framed = json_stream::cut_messages(buf, delim);
    let mut term = 0i32;
    let mut nok = 0usize;
    let mut msgs = String::new();
    for m in &framed.messages {
        match m {
            Ok(v) => {
                nok += 1;
                let t = json::format(v, 0).unwrap();
                msgs.push(' ');
                msgs.push_str(&lenhex(&t));
            }
            // At most one, always last: the parse that stopped the cutting.
            Err(code) => term = -code,
        }
    }
    let command = format!("framein {} {}", delim_arg(delim), hex(buf));
    let ours = format!("framein r={term} n={nok}{msgs} leftover={}", lenhex(&framed.leftover));
    (command, ours)
}

/// Our line for a `frameout DELIM TEXT` command, matching the oracle.
fn frameout_line(delim: &[u8], text: &[u8]) -> (String, String) {
    let command = format!("frameout {} {}", delim_arg(delim), hex(text));
    let ours = match json::parse(text, 0).result {
        Err(code) => format!("frameout parse=-{code}"),
        Ok(v) => match json_stream::serialize_message(&v, delim, 16 * 1024 * 1024) {
            Ok(wire) => format!("frameout r=0 wire={}", lenhex(&wire)),
            Err(code) => format!("frameout r=-{code} wire=0:"),
        },
    };
    (command, ours)
}

/// Message bodies placed between delimiters: valid objects, values that are
/// not objects (`PARSE_MUST_BE_OBJECT` fails), the empty body (`ENODATA`),
/// and truncated objects. None contains a byte of any delimiter below.
const FRAME_BODIES: &[&[u8]] = &[
    b"{}",
    b"{\"a\":1}",
    b"{\"b\":true,\"c\":[1,2,3]}",
    b"{\"n\":null}",
    b"{\"s\":\"hi\"}",
    b"{\"u\":123456789}",
    b"{\"nested\":{\"d\":[{}]}}",
    b"  {\"ws\":2}  ",
    b"[1,2]",
    b"5",
    b"\"x\"",
    b"true",
    b"null",
    b"",
    b"{bad",
    b"{\"k\":1",
];

/// Framing delimiters: the empty slice is the single-NUL (varlink)
/// delimiter; the rest are C strings with no NUL and no byte that appears
/// in a body above.
const FRAME_DELIMS: &[&[u8]] = &[b"", b"\n", b"\r\n", b";", b"!!", b"\t", b"END"];

fn framing_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();
    let mut push = |c: String, o: String| {
        commands.push(c);
        ours.push(o);
    };

    // Random framein: a run of bodies joined by a delimiter, sometimes with
    // a trailing delimiter, sometimes with trailing partial bytes.
    for _ in 0..3000 {
        let delim = FRAME_DELIMS[rng.below(FRAME_DELIMS.len())];
        let sep: &[u8] = if delim.is_empty() { b"\0" } else { delim };
        let k = rng.below(5);
        let mut buf = Vec::new();
        for i in 0..k {
            if i > 0 {
                buf.extend_from_slice(sep);
            }
            buf.extend_from_slice(FRAME_BODIES[rng.below(FRAME_BODIES.len())]);
        }
        if k > 0 && rng.chance(2) {
            buf.extend_from_slice(sep);
        }
        if rng.chance(3) {
            buf.extend_from_slice(FRAME_BODIES[rng.below(FRAME_BODIES.len())]);
        }
        let (c, o) = framein_line(delim, &buf);
        push(c, o);
    }

    // Random frameout: a generated value with a random delimiter.
    for _ in 0..3000 {
        let delim = FRAME_DELIMS[rng.below(FRAME_DELIMS.len())];
        let mut text = Vec::new();
        gen_value(rng, 2, &mut text);
        let (c, o) = frameout_line(delim, &text);
        push(c, o);
    }

    // Hand-written framein cases, one per behaviour.
    let fi = |buf: &[u8], delim: &[u8]| framein_line(delim, buf);
    // Two varlink messages and a partial third.
    push_pair(&mut commands, &mut ours, fi(b"{\"a\":1}\0{\"b\":2}\0{\"c\"", b""));
    // CRLF, a good message then a non-object: EINVAL stops the cut.
    push_pair(&mut commands, &mut ours, fi(b"{}\r\n[1,2]\r\n{}\r\n", b"\r\n"));
    // Empty message between delimiters: ENODATA stops the cut.
    push_pair(&mut commands, &mut ours, fi(b"\0", b""));
    push_pair(&mut commands, &mut ours, fi(b"{}\0\0{}\0", b""));
    // Empty buffer; a lone complete message; no delimiter at all.
    push_pair(&mut commands, &mut ours, fi(b"", b""));
    push_pair(&mut commands, &mut ours, fi(b"{\"x\":1}\0", b""));
    push_pair(&mut commands, &mut ours, fi(b"{\"only\":true}", b""));
    // Multi-byte delimiter straddles are found; trailing partial is leftover.
    push_pair(&mut commands, &mut ours, fi(b"{}ENDtrailing", b"END"));
    push_pair(&mut commands, &mut ours, fi(b"{}!!{}!!", b"!!"));
    // Truncated object as the only (incomplete, un-delimited) content.
    push_pair(&mut commands, &mut ours, fi(b"{\"k\":1", b""));

    // Hand-written frameout cases.
    let fo = frameout_line;
    push_pair(&mut commands, &mut ours, fo(b"", b"{\"a\":1}"));
    push_pair(&mut commands, &mut ours, fo(b"\r\n", b"{}"));
    push_pair(&mut commands, &mut ours, fo(b"", b"[1,2,3]"));
    push_pair(&mut commands, &mut ours, fo(b"", b"\"hello\""));
    push_pair(&mut commands, &mut ours, fo(b";", b"42"));
    push_pair(&mut commands, &mut ours, fo(b"", b"null"));
    push_pair(&mut commands, &mut ours, fo(b"\n", b"{\"nested\":{\"a\":[1,{\"b\":2}]}}"));
    push_pair(&mut commands, &mut ours, fo(b"", b"not json"));

    (commands, ours)
}

fn push_pair(commands: &mut Vec<String>, ours: &mut Vec<String>, pair: (String, String)) {
    commands.push(pair.0);
    ours.push(pair.1);
}

#[test]
fn matches_upstream_on_framing() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_0b1a);
    let (commands, ours) = framing_cases(&mut rng);
    // The corpus must reach each framing outcome.
    let clean = ours.iter().filter(|l| l.starts_with("framein r=0 ") && !l.contains("n=0 ")).count();
    let errored = ours.iter().filter(|l| l.starts_with("framein r=-")).count();
    let leftover = ours.iter().filter(|l| l.starts_with("framein ") && !l.ends_with("leftover=0:")).count();
    let wired = ours.iter().filter(|l| l.starts_with("frameout r=0 ")).count();
    eprintln!(
        "json framing: {} cases; {clean} with messages / {errored} stopped by a parse error / {leftover} with leftover / {wired} serialized",
        commands.len(),
    );
    assert!(clean > 0 && errored > 0 && leftover > 0 && wired > 0, "framing corpus missed a branch");
    oracle.compare("json framing", &commands, &ours);
}

// The json-util.c JSON-SEQ extractor `json_seq_extract()`, ported as
// `sd_verified::json::seq_extract` (L1.7, issue #313): the oracle feeds a
// byte buffer into the real v263 function in a loop (`seqextract`), and the
// Rust does the same here.

/// Our line for a `seqextract EOL BUFFER` command, matching the oracle:
/// repeatedly extract a value from the front of the buffer until the
/// extractor stops, then report the terminating code, the values and the
/// unconsumed leftover.
fn seqextract_line(eol: bool, buf: &[u8]) -> (String, String) {
    let mut off = 0usize;
    let mut term = 0i32;
    let mut nok = 0usize;
    let mut msgs = String::new();
    loop {
        let se = json::seq_extract(&buf[off..], 0, eol);
        off += se.consumed;
        match se.result {
            Ok(Some(v)) => {
                nok += 1;
                let t = json::format(&v, 0).unwrap();
                msgs.push(' ');
                msgs.push_str(&lenhex(&t));
            }
            // End of stream, or (with eol false) an incomplete record: stop,
            // term stays 0.
            Ok(None) => break,
            // A bad byte, embedded NUL or unparsable record: the negative
            // errno that stopped the scan.
            Err(code) => {
                term = -code;
                break;
            }
        }
    }
    let leftover = &buf[off..];
    let command = format!("seqextract {} {}", u8::from(eol), hex(buf));
    let ours = format!("seqextract r={term} n={nok}{msgs} leftover={}", lenhex(leftover));
    (command, ours)
}

/// Record-separator-free whitespace, from `WHITESPACE` (`" \t\n\r"`) only, so
/// that [`json::seq_extract`]'s empty-record test (which mirrors
/// `strstrip()`) matches upstream.
fn seq_ws(rng: &mut Rng, out: &mut Vec<u8>) {
    if rng.chance(3) {
        for _ in 0..1 + rng.below(3) {
            out.extend_from_slice(rng.pick::<[u8]>(&[b" ", b"\t", b"\n", b"\r", b"  "]));
        }
    }
}

/// A JSON-SEQ buffer: a run of records each introduced by the `0x1E` record
/// separator, with occasional whitespace padding, empty (whitespace-only)
/// records, embedded NULs, unparsable records, and sometimes a bad leading
/// byte or a trailing separator. Record bodies are real-free (see the tree
/// ops) so a stored real never makes the formatted output differ from
/// upstream (`docs/upstream-issues.md`, entry 40).
fn gen_seq_buffer(rng: &mut Rng) -> Vec<u8> {
    let mut buf = Vec::new();
    // Now and then a byte where a record separator is expected: EBADMSG at once.
    if rng.chance(12) {
        buf.extend_from_slice(rng.pick::<[u8]>(&[b"x", b" ", b"\x00", b"{\"a\":1}", b"\x1f", b"\n"]));
        return buf;
    }
    let n = rng.below(5);
    for _ in 0..n {
        buf.push(0x1e);
        seq_ws(rng, &mut buf);
        match rng.below(12) {
            // An empty record (nothing, or only whitespace): skipped.
            0 => {}
            1 => buf.extend_from_slice(b"   "),
            // An embedded NUL inside the record: EBADMSG.
            2 if rng.chance(2) => buf.push(0x00),
            // A record that does not parse: the parse error stops the scan.
            3 if rng.chance(3) => {
                buf.extend_from_slice(rng.pick::<[u8]>(&[b"{bad", b"1 2", b"[1,", b"}", b"nul", b"\"x", b"\x0b", b"\x0c"]));
            }
            // A parseable, real-free value.
            _ => gen_plain(rng, 2, &mut buf),
        }
        seq_ws(rng, &mut buf);
    }
    // Sometimes a trailing separator (an empty final record).
    if rng.chance(3) {
        buf.push(0x1e);
        seq_ws(rng, &mut buf);
    }
    buf
}

fn seq_cases(rng: &mut Rng) -> (Vec<String>, Vec<String>) {
    let mut commands = Vec::new();
    let mut ours = Vec::new();

    // Generated buffers, each tried as the end of the stream and not.
    for _ in 0..6000 {
        let buf = gen_seq_buffer(rng);
        for eol in [false, true] {
            push_pair(&mut commands, &mut ours, seqextract_line(eol, &buf));
        }
    }

    // Hand-written cases, one per behaviour.
    let si = seqextract_line;
    // The empty buffer: the last item, no value.
    push_pair(&mut commands, &mut ours, si(true, b""));
    push_pair(&mut commands, &mut ours, si(false, b""));
    // One record: the last of the stream when eol, incomplete otherwise.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e{\"a\":1}"));
    push_pair(&mut commands, &mut ours, si(false, b"\x1e{\"a\":1}"));
    // A terminated record is extracted even when eol is false.
    push_pair(&mut commands, &mut ours, si(false, b"\x1e{\"a\":1}\x1e"));
    // Two records in a row.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e{\"a\":1}\x1e{\"b\":2}"));
    push_pair(&mut commands, &mut ours, si(true, b"\x1e1\x1e2\x1e3"));
    // Empty records (nothing, or only whitespace) are skipped.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e\x1e{\"x\":1}"));
    push_pair(&mut commands, &mut ours, si(true, b"\x1e   \x1e1"));
    push_pair(&mut commands, &mut ours, si(true, b"\x1e"));
    push_pair(&mut commands, &mut ours, si(false, b"\x1e"));
    push_pair(&mut commands, &mut ours, si(true, b"\x1e \t\n\r "));
    // A byte where a record separator was expected: EBADMSG.
    push_pair(&mut commands, &mut ours, si(true, b"garbage"));
    push_pair(&mut commands, &mut ours, si(true, b"{\"a\":1}"));
    // An embedded NUL inside a record: EBADMSG.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e{\"a\"\x00:1}"));
    // Unparsable records: the parse error stops the scan.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e{bad"));
    push_pair(&mut commands, &mut ours, si(true, b"\x1e1 2"));
    // A value, then a record that fails: the first comes out, the second stops.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e1\x1e{bad\x1e2"));
    // A vertical tab is not WHITESPACE, so the record is not empty.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e\x0b"));
    // Whitespace padding around values is ignored.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e 1 \x1e\t\"x\"\n"));
    // A trailing separator: an empty final record.
    push_pair(&mut commands, &mut ours, si(true, b"\x1e1\x1e"));
    push_pair(&mut commands, &mut ours, si(false, b"\x1e1\x1e"));

    (commands, ours)
}

#[test]
fn matches_upstream_on_seq_extract() {
    let Some(oracle) = BusOracle::json_from_env(0) else { return };
    let mut rng = Rng(oracle.seed ^ 0x0003_1357);
    let (commands, ours) = seq_cases(&mut rng);
    // The corpus must reach each outcome.
    let values = ours.iter().filter(|l| l.starts_with("seqextract r=0 ") && !l.contains(" n=0 ")).count();
    let badmsg = ours.iter().filter(|l| l.starts_with("seqextract r=-74 ")).count();
    let parse_err = ours.iter().filter(|l| l.starts_with("seqextract r=-22 ")).count();
    let leftover = ours.iter().filter(|l| l.starts_with("seqextract ") && !l.ends_with("leftover=0:")).count();
    let empty = ours.iter().filter(|l| l.as_str().contains(" n=0 ") && l.ends_with("leftover=0:")).count();
    eprintln!(
        "json seq_extract: {} cases; {values} with values / {badmsg} EBADMSG / {parse_err} EINVAL / {leftover} with leftover / {empty} empty",
        commands.len(),
    );
    assert!(values > 0 && badmsg > 0 && parse_err > 0 && leftover > 0 && empty > 0, "seq_extract corpus missed a branch");
    oracle.compare("json seq_extract", &commands, &ours);
}

/// Whether two values are the same, but for the last bits of a real.
fn same(a: &Variant, b: &Variant) -> bool {
    match (a, b) {
        (Variant::Real(x), Variant::Real(y)) => (x - y).abs() <= x.abs() * 1e-13,
        // "-0" is an integer, and written as "0", which is unsigned.
        (Variant::Integer(0), Variant::Unsigned(0)) | (Variant::Unsigned(0), Variant::Integer(0)) => true,
        (Variant::Array(x), Variant::Array(y)) | (Variant::Object(x), Variant::Object(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q))
        }
        _ => a == b,
    }
}

/// A value read back from its own text is the same value: `format()` and
/// `parse()` agree with each other, not only with upstream. A real comes
/// back a few units in the last place off, as it does in v263, whose
/// parser does not round to the nearest `double`: `0.3` is written as
/// `2.999999999999999888978e-01`, and that is read as
/// `3.000000000000000444089e-01` (`docs/upstream-issues.md`, entry 40).
/// A string with a DEL in it does not come back at all.
#[test]
fn formatted_text_parses_to_the_same_value() {
    let mut rng = Rng(0x15_0a_7e);
    let mut values = 0;
    for _ in 0..20000 {
        let text = gen_text(&mut rng);
        let Ok(v) = json::parse(&text, 0).result else { continue };
        values += 1;
        for flags in [0, json::FORMAT_PRETTY] {
            let written = json::format(&v, flags).unwrap();
            if written.contains(&0x7f) {
                // Written raw and refused when read, in v263 too (entry 41).
                assert_eq!(json::parse(&written, 0).result, Err(json::EINVAL));
                continue;
            }
            let again = json::parse(&written, 0).result.unwrap();
            assert!(same(&again, &v), "{}: {v:?} came back as {again:?}", String::from_utf8_lossy(&text));
        }
        if let Variant::Real(d) = v {
            assert!(d.is_finite());
        }
    }
    assert!(values > 5000);
}
