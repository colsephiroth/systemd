// SPDX-License-Identifier: LGPL-2.1-or-later
//! JSON text: the tokenizer, the parser and the formatter of systemd
//! v263's `src/libsystemd/sd-json/sd-json.c`, on a value type of its own
//! ([`Variant`]). This is the text layer of sd-json only: no
//! `sd_json_variant` object, no reference counts, no source positions kept
//! in the values, no sensitive marking, and no entry point of
//! `libsystemd.so.0` yet.
//!
//! All of it sits in `verus!` and is checked by [Verus]. Verus proves,
//! for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends. The parser and the formatter keep their
//!   own stacks and do not call themselves for what is nested;
//! - a string, a number or a token that is accepted ends after where it
//!   started and within the input, so the parser's loop moves forward;
//! - a value that [`parse`] returns is `valid()`: every string in it is
//!   UTF-8 without a NUL, every object is pairs of a string and a value
//!   with no key twice, and every real lies between the largest `double`
//!   and its negative, so it is no NaN and not infinite;
//! - no more than [`DEPTH_MAX`] arrays and objects are nested in it, and
//!   it is an object or an array where the flags ask for one;
//! - the errors of [`parse`] are `EINVAL`, `ELNRNG`, `ENODATA`,
//!   `ENOTUNIQ` and `EUCLEAN`, `ENODATA` exactly for an empty text;
//!   [`Variant::new_object`] returns `ENOTUNIQ` exactly for keys that
//!   are strings and not all different;
//! - [`format_string`] writes no byte below 0x20 and leaves what was
//!   written before alone, so a string is one line of text without a raw
//!   control character but DEL, which upstream writes raw too; and
//!   [`format`] without `FORMAT_PRETTY` and `FORMAT_SEQ` writes one line;
//! - an integer that [`scan_number`] returns was accumulated without
//!   overflow; where upstream's check finds one, the number is a real.
//!
//! Floating point is inside too, but Verus only knows that it does not
//! panic. It has no value for a sum or a product, so nothing is proved
//! about what [`real_value`] returns; a comparison it takes at its word,
//! which is what "between" above rests on. The digits of a real come from
//! `format!`, of whose text Verus knows nothing, so "one line" above is
//! proved for a value without a real in it.
//!
//! Not proved: that [`format`] writes text that [`parse`] reads back as
//! the same value, which is not true of upstream: a DEL in a string is
//! written raw and refused when read, and a real can come back a few
//! units in the last place off (`docs/upstream-issues.md`, entries 40 and
//! 41). Nor how much stack it takes to drop a value, a call for each
//! level; a test below drops the deepest one. All of it is compared with
//! v263 by `crates/libsystemd/tests/json_differential.rs`.
//!
//! The input is bytes without a NUL, as a C string has them; [`parse`]
//! stops at the first NUL like the C code it follows.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::byte_char_slices,
    clippy::len_zero,
    clippy::redundant_as_str,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_return,
    clippy::manual_is_ascii_check,
    clippy::assign_op_pattern,
    clippy::question_mark,
    clippy::ptr_arg
)]

use crate::ascii::{eq_nocase, is_ws, starts_with};
use crate::byte_order::all_distinct;
use crate::byte_order::compare;
#[cfg(verus_keep_ghost)]
use crate::byte_order::{contents, distinct};
use crate::bytes::bytes_eq;
use crate::bytes::to_vec;
use crate::hex::hexmem;
use crate::hex::{hexchar, unhexchar};
use crate::id128;
use core::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use crate::utf8::{lemma_utf8_no_nul, utf8_valid_spec};
use crate::utf8::{char_len, push_utf8, utf8_valid};
use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::le_ensures;

verus! {

/// `EINVAL`
pub const EINVAL: i32 = 22;

/// `ENOEXEC`: formatting is switched off.
pub const ENOEXEC: i32 = 8;

/// `ELNRNG`: nested too deeply.
pub const ELNRNG: i32 = 48;

/// `ENODATA`: no input at all.
pub const ENODATA: i32 = 61;

/// `ENOTUNIQ`: an object has a key twice.
pub const ENOTUNIQ: i32 = 76;

/// `EUCLEAN`: a string is not valid UTF-8.
pub const EUCLEAN: i32 = 117;

/// `ENXIO`: a mandatory field of a dispatch table is missing.
pub const ENXIO: i32 = 6;

/// `ERANGE`: a dispatched number does not fit the field's width, or (with
/// `DISPATCH_STRICT`) a field holds the value reserved for null.
pub const ERANGE: i32 = 34;

/// `EADDRNOTAVAIL`: an object field has no entry in the dispatch table and
/// extensions are not allowed.
pub const EADDRNOTAVAIL: i32 = 99;

/// `EBADMSG`: a JSON-SEQ stream holds a byte where a record separator was
/// expected, or an embedded NUL inside a record ([`seq_extract`]).
pub const EBADMSG: i32 = 74;

/// `DEPTH_MAX`
pub const DEPTH_MAX: usize = 2048;

/// The byte at `i`, and 0 after the end: what C code reads from a string.
pub open spec fn at_spec(s: Seq<u8>, i: int) -> u8 {
    if 0 <= i < s.len() {
        s[i]
    } else {
        0
    }
}

pub fn byte_at(s: &[u8], i: usize) -> (b: u8)
    ensures
        b == at_spec(s@, i as int),
        b != 0 ==> i < s.len(),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

pub fn is_digit(c: u8) -> (r: bool)
    ensures
        r == (b'0' <= c <= b'9'),
        r ==> c != 0,
{
    b'0' <= c && c <= b'9'
}

/// `unhex_ucs2()`: four hex digits at `i`, as a number that is not 0.
// port: src/libsystemd/sd-json/sd-json.c unhex_ucs2 tested=json_differential
pub fn unhex_ucs2(s: &[u8], i: usize) -> (r: Option<u16>)
    requires
        i <= s.len(),
    ensures
        r.is_some() ==> i + 4 <= s.len(),
        r.is_some() ==> r.unwrap() != 0,
{
    let a = match unhexchar(byte_at(s, i)) {
        Some(a) => a,
        None => return None,
    };
    let b = match unhexchar(byte_at(s, i + 1)) {
        Some(b) => b,
        None => return None,
    };
    let c = match unhexchar(byte_at(s, i + 2)) {
        Some(c) => c,
        None => return None,
    };
    let d = match unhexchar(byte_at(s, i + 3)) {
        Some(d) => d,
        None => return None,
    };
    let x: u16 = (a as u16) * 4096 + (b as u16) * 256 + (c as u16) * 16 + (d as u16);
    if x == 0 {
        None
    } else {
        Some(x)
    }
}

/// `json_parse_string()`: the string that starts with the quote at
/// `start`, unescaped, and where it ends. Raw characters must be valid
/// UTF-8 one by one; an escaped surrogate needs its partner.
// port: src/libsystemd/sd-json/sd-json.c json_parse_string tested=json_differential
pub fn parse_string(s: &[u8], start: usize) -> (r: Result<(Vec<u8>, usize), i32>)
    requires
        start <= s.len(),
    ensures
        match r {
            Ok((_, end)) => start < end <= s.len(),
            Err(e) => e == EINVAL,
        },
{
    if byte_at(s, start) != b'"' {
        return Err(EINVAL);
    }
    let mut out: Vec<u8> = Vec::new();
    let mut c = start + 1;
    loop
        invariant
            start < c <= s.len(),
        decreases s.len() - c,
    {
        let b = byte_at(s, c);
        // The end, a control character, or DEL.
        if b < 0x20 || b == 0x7f {
            return Err(EINVAL);
        }
        if b == b'"' {
            return Ok((out, c + 1));
        }
        if b == b'\\' {
            c = c + 1;
            let e = byte_at(s, c);
            if e == b'u' {
                let x = match unhex_ucs2(s, c + 1) {
                    Some(x) => x,
                    None => return Err(EINVAL),
                };
                c = c + 5;
                if !(0xd800 <= x && x <= 0xdfff) {
                    push_utf8(&mut out, x as u32);
                } else if x >= 0xdc00 {
                    // A trailing surrogate first.
                    return Err(EINVAL);
                } else {
                    if byte_at(s, c) != b'\\' {
                        return Err(EINVAL);
                    }
                    if byte_at(s, c + 1) != b'u' {
                        return Err(EINVAL);
                    }
                    let y = match unhex_ucs2(s, c + 2) {
                        Some(y) => y,
                        None => return Err(EINVAL),
                    };
                    c = c + 6;
                    if !(0xdc00 <= y && y <= 0xdfff) {
                        return Err(EINVAL);
                    }
                    // utf16_surrogate_pair_to_unichar()
                    let g: u32 = 0x10000 + ((x - 0xd800) as u32) * 0x400 + ((y - 0xdc00) as u32);
                    push_utf8(&mut out, g);
                }
                continue;
            }
            let ch: u8 = if e == b'"' || e == b'\\' || e == b'/' {
                e
            } else if e == b'b' {
                0x08
            } else if e == b'f' {
                0x0c
            } else if e == b'n' {
                b'\n'
            } else if e == b'r' {
                b'\r'
            } else if e == b't' {
                b'\t'
            } else {
                return Err(EINVAL);
            };
            out.push(ch);
            c = c + 1;
            continue;
        }
        let len = char_len(s, c);
        if len == 0 {
            return Err(EINVAL);
        }
        let mut k = 0;
        while k < len
            invariant
                k <= len,
                c + len <= s.len(),
            decreases len - k,
        {
            out.push(s[c + k]);
            k += 1;
        }
        c = c + len;
    }
}

/// Appends a byte sequence that may hold control characters, such as an
/// ANSI colour escape. Leaves what was written before alone and makes no
/// claim about what it adds (`extends(.., false, ..)`), so a caller keeps
/// no "one line" guarantee once it has run.
fn push_ansi(out: &mut Vec<u8>, seq: &[u8])
    ensures
        old(out).len() <= final(out).len(),
        forall|k: int| 0 <= k < old(out).len() ==> #[trigger] final(out)[k] == old(out)[k],
{
    out.extend_from_slice(seq);
    assert(forall|k: int| 0 <= k < old(out).len() ==> out[k] == old(out)[k]);
}

/// `json_format_string()`: `q` between quotes, with the quote, the
/// backslash and everything below 0x20 escaped. When `color`, the content
/// between the quotes is wrapped in `ANSI_GREEN` … `ANSI_NORMAL`
/// (upstream's `ansi_green()` with colours enabled, then `ANSI_NORMAL`),
/// which puts control bytes in the output, so the "no byte below 0x20"
/// guarantee holds only without colour.
// port: src/libsystemd/sd-json/sd-json.c json_format_string tested=json_differential
pub fn format_string(out: &mut Vec<u8>, q: &[u8], color: bool)
    ensures
        final(out).len() >= old(out).len() + q.len() + 2,
        forall|k: int| 0 <= k < old(out).len() ==> #[trigger] final(out)[k] == old(out)[k],
        !color ==> forall|k: int| old(out).len() <= k < final(out).len() ==> #[trigger] final(out)[k] >= 0x20,
{
    let ghost before = out@;
    out.push(b'"');
    if color {
        push_ansi(out, ANSI_GREEN.as_slice());
    }
    let mut i = 0;
    while i < q.len()
        invariant
            i <= q.len(),
            out.len() >= before.len() + i + 1,
            forall|k: int| 0 <= k < before.len() ==> #[trigger] out[k] == before[k],
            !color ==> forall|k: int| before.len() <= k < out.len() ==> #[trigger] out[k] >= 0x20,
        decreases q.len() - i,
    {
        let c = q[i];
        if c == b'"' {
            out.push(b'\\');
            out.push(b'"');
        } else if c == b'\\' {
            out.push(b'\\');
            out.push(b'\\');
        } else if c == 0x08 {
            out.push(b'\\');
            out.push(b'b');
        } else if c == 0x0c {
            out.push(b'\\');
            out.push(b'f');
        } else if c == b'\n' {
            out.push(b'\\');
            out.push(b'n');
        } else if c == b'\r' {
            out.push(b'\\');
            out.push(b'r');
        } else if c == b'\t' {
            out.push(b'\\');
            out.push(b't');
        } else if c < 0x20 {
            // "\u%04x"
            out.push(b'\\');
            out.push(b'u');
            out.push(b'0');
            out.push(b'0');
            out.push(hexchar(c / 16));
            out.push(hexchar(c % 16));
        } else {
            out.push(c);
        }
        i += 1;
    }
    if color {
        push_ansi(out, ANSI_NORMAL.as_slice());
    }
    out.push(b'"');
}

/// What kind of number [`scan_number`] found. A real carries no value
/// here: [`real_value`] computes it from the same bytes.
pub enum Number {
    Integer(i64),
    Unsigned(u64),
    Real,
}

/// `json_parse_number()`, but for the value of a real: the number at
/// `start` and where it ends. An integer too large for its type is a
/// real, as upstream has it.
// port: src/libsystemd/sd-json/sd-json.c json_parse_number tested=json_differential
pub fn scan_number(s: &[u8], start: usize) -> (r: Result<(Number, usize), i32>)
    requires
        start <= s.len(),
    ensures
        match r {
            Ok((_, end)) => start < end <= s.len(),
            Err(e) => e == EINVAL,
        },
{
    let mut c = start;
    let mut negative = false;
    let mut is_real = false;
    let mut i: i64 = 0;
    let mut u: u64 = 0;
    if byte_at(s, c) == b'-' {
        negative = true;
        c = c + 1;
    }
    if byte_at(s, c) == b'0' {
        c = c + 1;
    } else {
        let first = byte_at(s, c);
        if !(b'1' <= first && first <= b'9') {
            return Err(EINVAL);
        }
        while is_digit(byte_at(s, c))
            invariant
                start <= c <= s.len(),
                c > start || b'1' <= at_spec(s@, c as int) <= b'9',
                i <= 0,
            decreases s.len() - c,
        {
            let d = byte_at(s, c) - b'0';
            if !is_real {
                if negative {
                    // INT64_MIN / 10
                    if i < -922337203685477580 {
                        is_real = true;
                    } else {
                        let t: i64 = 10 * i;
                        if t < i64::MIN + (d as i64) {
                            is_real = true;
                        } else {
                            i = t - (d as i64);
                        }
                    }
                } else {
                    // UINT64_MAX / 10
                    if u > 1844674407370955161 {
                        is_real = true;
                    } else {
                        let t: u64 = 10 * u;
                        if t > u64::MAX - (d as u64) {
                            is_real = true;
                        } else {
                            u = t + (d as u64);
                        }
                    }
                }
            }
            c = c + 1;
        }
    }
    if byte_at(s, c) == b'.' {
        is_real = true;
        c = c + 1;
        if !is_digit(byte_at(s, c)) {
            return Err(EINVAL);
        }
        while is_digit(byte_at(s, c))
            invariant
                start < c <= s.len(),
            decreases s.len() - c,
        {
            c = c + 1;
        }
    }
    let e = byte_at(s, c);
    if e == b'e' || e == b'E' {
        is_real = true;
        c = c + 1;
        let sign = byte_at(s, c);
        if sign == b'-' || sign == b'+' {
            c = c + 1;
        }
        if !is_digit(byte_at(s, c)) {
            return Err(EINVAL);
        }
        while is_digit(byte_at(s, c))
            invariant
                start < c <= s.len(),
            decreases s.len() - c,
        {
            c = c + 1;
        }
    }
    if is_real {
        Ok((Number::Real, c))
    } else if negative {
        Ok((Number::Integer(i), c))
    } else {
        Ok((Number::Unsigned(u), c))
    }
}

/// An unsigned counter of C: one more, and 0 after the largest.
pub fn wrap_inc(x: u32) -> (r: u32) {
    if x == u32::MAX {
        0
    } else {
        x + 1
    }
}

/// Where the tokenizer is: a byte offset, upstream's two states, and the
/// line and column after the last token, both counted from 1. A column is
/// a character, not a byte.
pub struct Lexer {
    pub pos: usize,
    /// `STATE_VALUE_POST`: a value has just ended.
    pub post: bool,
    pub line: u32,
    pub column: u32,
}

/// `inc_lines_columns()` over `s[from..to]`. A byte that is not the start
/// of a valid character counts as one.
// port: src/libsystemd/sd-json/sd-json.c inc_lines_columns tested=json_differential
pub fn inc_lines_columns(lx: &mut Lexer, s: &[u8], from: usize, to: usize)
    requires
        from <= to <= s.len(),
    ensures
        final(lx).pos == old(lx).pos,
        final(lx).post == old(lx).post,
{
    let mut i = from;
    while i < to
        invariant
            from <= i <= to <= s.len(),
            lx.pos == old(lx).pos,
            lx.post == old(lx).post,
        decreases to - i,
    {
        let b = s[i];
        if b == b'\n' {
            lx.line = wrap_inc(lx.line);
            lx.column = 1;
            i += 1;
        } else if b < 127 {
            lx.column = wrap_inc(lx.column);
            i += 1;
        } else {
            let mut w = char_len(s, i);
            if w == 0 {
                w = 1;
            } else if w > to - i {
                w = to - i;
            }
            lx.column = wrap_inc(lx.column);
            i += w;
        }
    }
}

/// What [`tokenize`] found. A real is the range of its bytes.
pub enum Token {
    End,
    ObjectOpen,
    ObjectClose,
    ArrayOpen,
    ArrayClose,
    Colon,
    Comma,
    String(Vec<u8>),
    Real(usize, usize),
    Integer(i64),
    Unsigned(u64),
    Boolean(bool),
    Null,
}

/// `json_tokenize()`: the next token, and the line and column it starts
/// at. On an error the position is the one after the white space before
/// what could not be read.
// port: src/libsystemd/sd-json/sd-json.c json_tokenize tested=json_differential
pub fn tokenize(s: &[u8], lx: &mut Lexer) -> (r: Result<(Token, u32, u32), i32>)
    requires
        old(lx).pos <= s.len(),
    ensures
        old(lx).pos <= final(lx).pos <= s.len(),
        match r {
            Ok((Token::End, _, _)) => true,
            Ok((Token::Real(a, b), _, _)) => a < b <= s.len() && old(lx).pos < final(lx).pos,
            Ok(_) => old(lx).pos < final(lx).pos,
            Err(e) => e == EINVAL,
        },
{
    // Skip over the whitespace.
    let mut c = lx.pos;
    while c < s.len() && is_ws(s[c])
        invariant
            lx.pos <= c <= s.len(),
        decreases s.len() - c,
    {
        c += 1;
    }
    let begin = lx.pos;
    inc_lines_columns(lx, s, begin, c);
    lx.pos = c;
    let start = c;
    let (line, column) = (lx.line, lx.column);
    let b = byte_at(s, c);
    if b == 0 {
        return Ok((Token::End, line, column));
    }
    let token: Token;
    let end: usize;
    let post: bool;
    if !lx.post {
        if b == b'{' {
            token = Token::ObjectOpen;
            end = c + 1;
            post = false;
        } else if b == b'}' {
            token = Token::ObjectClose;
            end = c + 1;
            post = true;
        } else if b == b'[' {
            token = Token::ArrayOpen;
            end = c + 1;
            post = false;
        } else if b == b']' {
            token = Token::ArrayClose;
            end = c + 1;
            post = true;
        } else if b == b'"' {
            match parse_string(s, c) {
                Ok((string, e)) => {
                    token = Token::String(string);
                    end = e;
                    post = true;
                },
                Err(e) => return Err(e),
            }
        } else if b == b'-' || is_digit(b) {
            match scan_number(s, c) {
                Ok((n, e)) => {
                    token = match n {
                        Number::Integer(i) => Token::Integer(i),
                        Number::Unsigned(u) => Token::Unsigned(u),
                        Number::Real => Token::Real(c, e),
                    };
                    end = e;
                    post = true;
                },
                Err(e) => return Err(e),
            }
        } else if starts_with(s, c, b"true".as_slice()) {
            token = Token::Boolean(true);
            end = c + 4;
            post = true;
        } else if starts_with(s, c, b"false".as_slice()) {
            token = Token::Boolean(false);
            end = c + 5;
            post = true;
        } else if starts_with(s, c, b"null".as_slice()) {
            token = Token::Null;
            end = c + 4;
            post = true;
        } else {
            return Err(EINVAL);
        }
    } else {
        if b == b':' {
            token = Token::Colon;
            end = c + 1;
            post = false;
        } else if b == b',' {
            token = Token::Comma;
            end = c + 1;
            post = false;
        } else if b == b'}' {
            token = Token::ObjectClose;
            end = c + 1;
            post = true;
        } else if b == b']' {
            token = Token::ArrayClose;
            end = c + 1;
            post = true;
        } else {
            return Err(EINVAL);
        }
    }
    inc_lines_columns(lx, s, start, end);
    lx.pos = end;
    lx.post = post;
    Ok((token, line, column))
}

/// A JSON value. An object is its keys and values in turn, in the order
/// of the text. What a value that [`parse`] returns holds is said by
/// `valid()`.
#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq)]
pub enum Variant {
    Null,
    Boolean(bool),
    Integer(i64),
    Unsigned(u64),
    Real(f64),
    String(Vec<u8>),
    Array(Vec<Variant>),
    Object(Vec<Variant>),
}

/// `d` lies between the largest `double` and its negative, as the
/// comparisons of the machine say. No NaN does, since every comparison
/// with one is false, and no infinity.
pub open spec fn finite(d: f64) -> bool {
    &&& le_ensures::<f64>(-1.7976931348623157e308f64, d, true)
    &&& le_ensures::<f64>(d, 1.7976931348623157e308f64, true)
}

pub open spec fn has_no_nul(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0
}

/// The bytes of a string, and nothing for another value.
pub open spec fn text(v: Variant) -> Seq<u8> {
    match v {
        Variant::String(s) => s@,
        _ => Seq::empty(),
    }
}

/// Every other element, from the first on: the keys of an object.
pub open spec fn keys(e: Seq<Variant>) -> Seq<Variant> {
    Seq::new(e.len() / 2, |i: int| e[2 * i])
}

pub open spec fn all_strings(e: Seq<Variant>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> #[trigger] e[i] is String
}

pub open spec fn texts(e: Seq<Variant>) -> Seq<Seq<u8>> {
    Seq::new(e.len(), |i: int| text(e[i]))
}

/// The elements of an object: as many values as keys, and the keys are
/// strings and all different.
pub open spec fn pairs_ok(e: Seq<Variant>) -> bool {
    &&& e.len() % 2 == 0
    &&& all_strings(keys(e))
    &&& distinct(texts(keys(e)))
}

/// What holds of a value and of everything in it: a real is finite, a
/// string is UTF-8 without a NUL, and an object has pairs of a string and
/// a value, with no key twice.
pub open spec fn valid(v: Variant) -> bool
    decreases v,
{
    match v {
        Variant::Real(d) => finite(d),
        Variant::String(s) => utf8_valid_spec(s@, 0) && has_no_nul(s@),
        Variant::Array(e) => forall|i: int| 0 <= i < e.len() ==> valid(#[trigger] e[i]),
        Variant::Object(e) => pairs_ok(e@) && forall|i: int| 0 <= i < e.len() ==> valid(#[trigger] e[i]),
        _ => true,
    }
}

/// No more than `n` arrays and objects in one another.
pub open spec fn nested_within(v: Variant, n: int) -> bool
    decreases v,
{
    match v {
        Variant::Array(e) => n > 0 && forall|i: int| 0 <= i < e.len() ==> nested_within(#[trigger] e[i], n - 1),
        Variant::Object(e) => n > 0 && forall|i: int| 0 <= i < e.len() ==> nested_within(#[trigger] e[i], n - 1),
        _ => true,
    }
}

/// Values that may stand in a container with room for `n` more levels.
pub open spec fn all_ok(e: Seq<Variant>, n: int) -> bool {
    forall|i: int| 0 <= i < e.len() ==> valid(#[trigger] e[i]) && nested_within(e[i], n)
}

impl Variant {
    /// `sd_json_variant_new_real()`: NaN and the infinities become null,
    /// and both zeros the positive one.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_real partial
    pub fn new_real(d: f64) -> (r: Variant)
        ensures
            valid(r),
            r is Real || r is Null,
    {
        let d = if d == 0.0 {
            0.0
        } else {
            d
        };
        // Not NaN and not infinite: `f64::is_finite()`, which Verus does
        // not know.
        if -1.7976931348623157e308f64 <= d && d <= 1.7976931348623157e308f64 {
            Variant::Real(d)
        } else {
            Variant::Null
        }
    }

    /// `sd_json_variant_new_stringn()` for bytes without a NUL: they must
    /// be valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_stringn partial
    pub fn new_string(s: Vec<u8>) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v == Variant::String(s) && valid(v),
                Err(e) => !utf8_valid_spec(s@, 0) && e == if has_no_nul(s@) {
                    EUCLEAN
                } else {
                    EINVAL
                },
            },
    {
        if utf8_valid(s.as_slice()) {
            proof {
                lemma_utf8_no_nul(s@, 0);
            }
            return Ok(Variant::String(s));
        }
        // Not valid: because of a NUL, or for another reason.
        let mut i = 0;
        while i < s.len()
            invariant
                i <= s.len(),
                !utf8_valid_spec(s@, 0),
                forall|k: int| 0 <= k < i ==> #[trigger] s[k] != 0,
            decreases s.len() - i,
        {
            if s[i] == 0 {
                assert(!has_no_nul(s@)) by {
                    assert(s[i as int] == 0);
                }
                return Err(EINVAL);
            }
            i += 1;
        }
        Err(EUCLEAN)
    }

    /// `sd_json_variant_new_object()`: keys and values in turn. Every key
    /// must be a string and different from the others. How deep the values
    /// are nested is not looked at here; [`parse`] has the limit.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_object partial
    // port: src/libsystemd/sd-json/sd-json.c json_object_keys_unique tested=json_differential
    pub fn new_object(elements: Vec<Variant>) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v == Variant::Object(elements) && pairs_ok(elements@),
                Err(e) => {
                    ||| e == EINVAL && !(elements.len() % 2 == 0 && all_strings(keys(elements@)))
                    ||| e == ENOTUNIQ && elements.len() % 2 == 0 && all_strings(keys(elements@)) && !distinct(
                        texts(keys(elements@)),
                    )
                },
            },
    {
        if elements.len() % 2 != 0 {
            return Err(EINVAL);
        }
        let n = elements.len() / 2;
        let mut names: Vec<&[u8]> = Vec::with_capacity(n);
        let mut i = 0;
        while i < n
            invariant
                i <= n,
                n == elements.len() / 2,
                elements.len() % 2 == 0,
                names.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] keys(elements@)[k] is String,
                forall|k: int| 0 <= k < i ==> (#[trigger] names[k])@ == text(keys(elements@)[k]),
            decreases n - i,
        {
            assert(keys(elements@)[i as int] == elements[2 * i]);
            match &elements[2 * i] {
                Variant::String(name) => names.push(name.as_slice()),
                _ => return Err(EINVAL),
            }
            i += 1;
        }
        assert(contents(names@) =~= texts(keys(elements@)));
        if !all_distinct(names.as_slice()) {
            return Err(ENOTUNIQ);
        }
        Ok(Variant::Object(elements))
    }
}

/// `xexp10i()`: ten to the power of `k`, or of `-k`, by repeated
/// multiplication from a table that ends at 1e22, 0 or infinity beyond
/// 308. The sign is apart, so that there is nothing to negate.
// port: src/basic/math-util.c xexp10i tested=json_differential
fn xexp10i(negative: bool, k: u32) -> f64 {
    let table: [f64; 23] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
    ];
    if k > 308 {
        return if negative {
            0.0
        } else {
            // Infinity, a constant Verus does not know.
            1.0 / 0.0
        };
    }
    let mut i = if k > 22 {
        22
    } else {
        k
    };
    let mut r = table[i as usize];
    while i < k
        invariant
            i <= k,
        decreases k - i,
    {
        r = r * 10.0;
        i += 1;
    }
    if negative {
        1.0 / r
    } else {
        r
    }
}

/// The digits at `i` as a `double`, summed up from `x` on; the power of
/// ten they stand for, times `shift`; and where they end.
fn sum_digits(s: &[u8], i: usize) -> (r: (f64, f64, usize))
    requires
        i <= s.len(),
    ensures
        i <= r.2 <= s.len(),
{
    let mut x: f64 = 0.0;
    let mut shift: f64 = 1.0;
    let mut c = i;
    while is_digit(byte_at(s, c))
        invariant
            i <= c <= s.len(),
        decreases s.len() - c,
    {
        x = 10.0 * x + (s[c] - b'0') as f64;
        shift = shift * 10.0;
        c += 1;
    }
    (x, shift, c)
}

/// The value `json_parse_number()` gives the real number in `token`, which
/// [`scan_number`] has accepted: the digits before the point, the digits
/// after it and the exponent are each summed up in a `double`, and then
/// combined, in upstream's order of operations. This is not the nearest
/// `double` to the decimal number.
// port: src/libsystemd/sd-json/sd-json.c json_parse_number tested=json_differential
pub fn real_value(token: &[u8]) -> f64 {
    let negative = byte_at(token, 0) == b'-';
    let start = if negative {
        1
    } else {
        0
    };
    let (x, _, mut c) = sum_digits(token, start);
    let mut y: f64 = 0.0;
    let mut shift: f64 = 1.0;
    if byte_at(token, c) == b'.' {
        let r = sum_digits(token, c + 1);
        y = r.0;
        shift = r.1;
        c = r.2;
    }
    let mut exponent: f64 = 0.0;
    let mut exponent_negative = false;
    let e = byte_at(token, c);
    if e == b'e' || e == b'E' {
        c += 1;
        let sign = byte_at(token, c);
        if sign == b'-' || sign == b'+' {
            exponent_negative = sign == b'-';
            c += 1;
        }
        exponent = sum_digits(token, c).0;
    }
    // Clamped before the conversion, as upstream does.
    let k: u32 = if exponent > 2147483647.0 {
        2147483647
    } else {
        exponent as u32
    };
    let sign: f64 = if negative {
        -1.0
    } else {
        1.0
    };
    (sign * (x + (y / shift))) * xexp10i(exponent_negative, k)
}

/// `SD_JSON_PARSE_MUST_BE_OBJECT`
pub const PARSE_MUST_BE_OBJECT: u32 = 1 << 1;

/// `SD_JSON_PARSE_MUST_BE_ARRAY`
pub const PARSE_MUST_BE_ARRAY: u32 = 1 << 2;

/// `JsonExpect`, as far as parsing uses it.
#[derive(Clone, Copy)]
enum Expect {
    Toplevel,
    End,
    ObjectFirstKey,
    ObjectNextKey,
    ObjectColon,
    ObjectValue,
    ObjectComma,
    ArrayFirstElement,
    ArrayNextElement,
    ArrayComma,
}

/// The state is one inside an object.
spec fn in_object(e: Expect) -> bool {
    e is ObjectFirstKey || e is ObjectNextKey || e is ObjectColon || e is ObjectValue || e is ObjectComma
}

/// The state is one inside an array.
spec fn in_array(e: Expect) -> bool {
    e is ArrayFirstElement || e is ArrayNextElement || e is ArrayComma
}

impl Expect {
    fn takes_value(self) -> (r: bool)
        ensures
            r == (self is Toplevel || self is ObjectValue || self is ArrayFirstElement || self is ArrayNextElement),
    {
        matches!(self, Expect::Toplevel | Expect::ObjectValue | Expect::ArrayFirstElement | Expect::ArrayNextElement)
    }

    fn takes_key(self) -> (r: bool)
        ensures
            r == (self is ObjectFirstKey || self is ObjectNextKey),
    {
        matches!(self, Expect::ObjectFirstKey | Expect::ObjectNextKey)
    }

    /// What follows a value, or a key, read in this state.
    fn after_value(self) -> (r: Expect)
        requires
            self is Toplevel || self is ObjectFirstKey || self is ObjectNextKey || self is ObjectValue || self
                is ArrayFirstElement || self is ArrayNextElement,
        ensures
            self is Toplevel ==> r is End,
            in_object(self) ==> in_object(r),
            in_array(self) ==> in_array(r),
    {
        match self {
            Expect::Toplevel => Expect::End,
            Expect::ObjectFirstKey | Expect::ObjectNextKey => Expect::ObjectColon,
            Expect::ObjectValue => Expect::ObjectComma,
            _ => Expect::ArrayComma,
        }
    }
}

/// `JsonStack`: what is read at one level, and the values read there so
/// far.
struct Frame {
    expect: Expect,
    elements: Vec<Variant>,
}

/// The kind of value the flags ask for: any without a flag, and with both
/// an object or an array.
pub open spec fn kind_ok(v: Variant, must_be_object: bool, must_be_array: bool) -> bool {
    must_be_object || must_be_array ==> (must_be_object && v is Object) || (must_be_array && v is Array)
}

/// The levels of the parser: `outer` around the innermost, `inner`.
/// Nothing is read at the top level before or after the one value; the
/// values at each level leave room for the levels around them; and the
/// container at the top is of the kind the flags ask for.
spec fn levels_ok(outer: Seq<Frame>, inner: Frame, must_be_object: bool, must_be_array: bool) -> bool {
    let levels = outer.push(inner);
    &&& outer.len() <= DEPTH_MAX
    &&& forall|k: int| 0 <= k < levels.len() ==> all_ok((#[trigger] levels[k]).elements@, DEPTH_MAX - k)
    &&& forall|k: int|
        1 <= k < levels.len() ==> in_object((#[trigger] levels[k]).expect) || in_array(levels[k].expect)
    &&& if outer.len() == 0 {
        ||| inner.expect is Toplevel && inner.elements.len() == 0
        ||| inner.expect is End && inner.elements.len() == 1 && kind_ok(inner.elements[0], must_be_object, must_be_array)
    } else {
        &&& levels[0].expect is End
        &&& levels[0].elements.len() == 0
        &&& in_object(levels[1].expect) ==> must_be_object || !must_be_array
        &&& in_array(levels[1].expect) ==> must_be_array || !must_be_object
    }
}

/// A value added to the innermost level.
proof fn lemma_add_value(outer: Seq<Frame>, a: Frame, b: Frame, v: Variant, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        valid(v),
        nested_within(v, DEPTH_MAX - outer.len()),
        b.elements@ == a.elements@.push(v),
        a.expect is Toplevel ==> b.expect is End && kind_ok(v, must_be_object, must_be_array),
        !(a.expect is End),
        in_object(a.expect) ==> in_object(b.expect),
        in_array(a.expect) ==> in_array(b.expect),
    ensures
        levels_ok(outer, b, must_be_object, must_be_array),
{
    let old_levels = outer.push(a);
    let levels = outer.push(b);
    assert forall|k: int| 0 <= k < levels.len() implies all_ok((#[trigger] levels[k]).elements@, DEPTH_MAX - k) by {
        assert(all_ok(old_levels[k].elements@, DEPTH_MAX - k));
        if k == outer.len() {
            assert forall|i: int| 0 <= i < b.elements.len() implies valid(#[trigger] b.elements[i]) && nested_within(
                b.elements[i],
                DEPTH_MAX - k,
            ) by {
                assert(b.elements[i] == a.elements@.push(v)[i]);
                if i < a.elements.len() {
                    assert(b.elements[i] == a.elements[i]);
                }
            }
        }
    }
    assert forall|k: int| 1 <= k < levels.len() implies in_object((#[trigger] levels[k]).expect) || in_array(
        levels[k].expect,
    ) by {
        assert(in_object(old_levels[k].expect) || in_array(old_levels[k].expect));
    }
    if outer.len() == 0 {
        assert(b.elements[0] == a.elements@.push(v)[0]);
    } else {
        assert(old_levels[0] == levels[0]);
        assert(old_levels[1].expect == levels[1].expect || outer.len() == 1);
    }
}

/// A new state at the innermost level, still in the same container.
proof fn lemma_new_state(outer: Seq<Frame>, a: Frame, b: Frame, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        b.elements == a.elements,
        in_object(a.expect) && in_object(b.expect) || in_array(a.expect) && in_array(b.expect),
    ensures
        levels_ok(outer, b, must_be_object, must_be_array),
{
    let old_levels = outer.push(a);
    let levels = outer.push(b);
    assert(forall|k: int| 0 <= k < levels.len() ==> (#[trigger] levels[k]).elements == old_levels[k].elements);
    assert(forall|k: int| 0 <= k < outer.len() ==> #[trigger] levels[k] == old_levels[k]);
    assert(levels[outer.len() as int] == b && old_levels[outer.len() as int] == a);
}

/// A container is opened: the level around it waits for what comes after.
proof fn lemma_open(outer: Seq<Frame>, a: Frame, waiting: Frame, b: Frame, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        outer.len() < DEPTH_MAX,
        waiting.elements == a.elements,
        a.expect is Toplevel ==> waiting.expect is End,
        !(a.expect is End),
        in_object(a.expect) ==> in_object(waiting.expect),
        in_array(a.expect) ==> in_array(waiting.expect),
        b.elements.len() == 0,
        in_object(b.expect) || in_array(b.expect),
        a.expect is Toplevel && in_object(b.expect) ==> must_be_object || !must_be_array,
        a.expect is Toplevel && in_array(b.expect) ==> must_be_array || !must_be_object,
    ensures
        levels_ok(outer.push(waiting), b, must_be_object, must_be_array),
{
    let old_levels = outer.push(a);
    let levels = outer.push(waiting).push(b);
    let n = outer.len() as int;
    assert(levels[n] == waiting && levels[n + 1] == b && old_levels[n] == a);
    assert(forall|k: int| 0 <= k < n ==> #[trigger] levels[k] == old_levels[k]);
    assert forall|k: int| 0 <= k < levels.len() implies all_ok((#[trigger] levels[k]).elements@, DEPTH_MAX - k) by {
        if k <= n {
            assert(all_ok(old_levels[k].elements@, DEPTH_MAX - k));
        }
    }
    assert forall|k: int| 1 <= k < levels.len() implies in_object((#[trigger] levels[k]).expect) || in_array(
        levels[k].expect,
    ) by {
        if k <= n {
            assert(in_object(old_levels[k].expect) || in_array(old_levels[k].expect));
        }
    }
}

/// A container is closed: it becomes a value of the level around it.
proof fn lemma_close(outer: Seq<Frame>, a: Frame, v: Variant, b: Frame, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        outer.len() > 0,
        match v {
            Variant::Object(e) => e == a.elements && in_object(a.expect) && pairs_ok(e@),
            Variant::Array(e) => e == a.elements && in_array(a.expect),
            _ => false,
        },
        b.expect == outer.last().expect,
        b.elements@ == outer.last().elements@.push(v),
    ensures
        levels_ok(outer.drop_last(), b, must_be_object, must_be_array),
{
    let levels = outer.push(a);
    let n = outer.len() as int;
    assert(levels[n] == a);
    assert(all_ok(levels[n].elements@, DEPTH_MAX - n));
    assert(valid(v) && nested_within(v, DEPTH_MAX - (n - 1)));
    let rest = outer.drop_last();
    let around = outer.last();
    assert(levels[n - 1] == around);
    if n > 1 {
        let inner_levels = rest.push(around);
        assert(inner_levels =~= outer);
        assert(forall|k: int| 0 <= k < n ==> #[trigger] inner_levels[k] == levels[k]);
        assert(levels_ok(rest, around, must_be_object, must_be_array));
        assert(in_object(levels[n - 1].expect) || in_array(levels[n - 1].expect));
        lemma_add_value(rest, around, b, v, must_be_object, must_be_array);
    } else {
        assert(levels[0] == around && levels[1] == a);
        assert(b.elements@ =~= seq![v]);
        assert(rest.push(b) =~= seq![b]);
        assert(b.elements[0] == b.elements@[0]);
    }
}

/// What [`parse`] returns.
#[verifier::external_derive]
#[derive(Debug, PartialEq)]
pub struct Parsed {
    /// The value, or the errno upstream returns, as a positive number.
    pub result: Result<Variant, i32>,
    /// Line and column where reading stopped (`reterr_line` and
    /// `reterr_column`, which upstream sets on success too): after the
    /// last token read, or, if a token could not be read, where it
    /// starts. `None` where upstream leaves them alone.
    pub position: Option<(u32, u32)>,
}

pub open spec fn has_flag(flags: u32, flag: u32) -> bool {
    flags & flag != 0
}

/// `sd_json_parse()`: the value `input` holds, up to its first NUL.
/// `flags` are `PARSE_MUST_BE_OBJECT` and `PARSE_MUST_BE_ARRAY`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_with_source partial
// port: src/libsystemd/sd-json/sd-json.c json_parse_internal partial
pub fn parse(input: &[u8], flags: u32) -> (r: Parsed)
    ensures
        match r.result {
            Ok(v) => {
                &&& valid(v)
                &&& nested_within(v, DEPTH_MAX as int)
                &&& kind_ok(v, has_flag(flags, PARSE_MUST_BE_OBJECT), has_flag(flags, PARSE_MUST_BE_ARRAY))
            },
            Err(e) => e == EINVAL || e == ELNRNG || e == ENODATA || e == ENOTUNIQ || e == EUCLEAN,
        },
        (r.result matches Err(e) && e == ENODATA) == (input.len() == 0 || input[0] == 0),
        r.position is None == (input.len() == 0 || input[0] == 0),
{
    let mut n = 0;
    while n < input.len() && input[n] != 0
        invariant
            n <= input.len(),
            n > 0 ==> input[0] != 0,
        decreases input.len() - n,
    {
        n += 1;
    }
    if n == 0 {
        return Parsed { result: Err(ENODATA), position: None };
    }
    let mut lx = Lexer { pos: 0, post: false, line: 1, column: 1 };
    let result = parse_internal(slice_subrange(input, 0, n), flags, &mut lx, false);
    Parsed { result, position: Some((lx.line, lx.column)) }
}

/// What [`parse_continue`] returns: the value, where reading stopped, and
/// how many bytes of `input` were read (the byte after the value, which
/// [`parse_continue`] is called from again).
#[verifier::external_derive]
#[derive(Debug, PartialEq)]
pub struct Continued {
    /// The value, or the errno as a positive number.
    pub result: Result<Variant, i32>,
    /// Line and column where reading stopped.
    pub position: (u32, u32),
    /// Bytes of `input` read, up to its first NUL.
    pub consumed: usize,
}

/// `sd_json_parse_continue()`: parse one value from the front of `input`
/// (up to its first NUL) and report the byte after it, so the next call
/// starts there. Unlike [`parse`] it does not require the text to end
/// after the value, and does not special-case an empty input (upstream's
/// `sd_json_parse_with_source_continue()` skips the `isempty()` check):
/// nothing but white space left gives `EINVAL`, as the end token is then
/// read where a value was expected.
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_continue tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_with_source_continue tested=json_differential
pub fn parse_continue(input: &[u8], flags: u32) -> (r: Continued)
    ensures
        match r.result {
            Ok(v) => {
                &&& valid(v)
                &&& nested_within(v, DEPTH_MAX as int)
                &&& kind_ok(v, has_flag(flags, PARSE_MUST_BE_OBJECT), has_flag(flags, PARSE_MUST_BE_ARRAY))
            },
            Err(e) => e == EINVAL || e == ELNRNG || e == ENOTUNIQ || e == EUCLEAN,
        },
        r.consumed <= input.len(),
{
    let mut n = 0;
    while n < input.len() && input[n] != 0
        invariant
            n <= input.len(),
        decreases input.len() - n,
    {
        n += 1;
    }
    let mut lx = Lexer { pos: 0, post: false, line: 1, column: 1 };
    let result = parse_internal(slice_subrange(input, 0, n), flags, &mut lx, true);
    assert(lx.pos <= n);
    Continued { result, position: (lx.line, lx.column), consumed: lx.pos }
}

fn parse_internal(s: &[u8], flags: u32, lx: &mut Lexer, continue_end: bool) -> (r: Result<Variant, i32>)
    requires
        old(lx).pos <= s.len(),
    ensures
        match r {
            Ok(v) => {
                &&& valid(v)
                &&& nested_within(v, DEPTH_MAX as int)
                &&& kind_ok(v, has_flag(flags, PARSE_MUST_BE_OBJECT), has_flag(flags, PARSE_MUST_BE_ARRAY))
            },
            Err(e) => e == EINVAL || e == ELNRNG || e == ENOTUNIQ || e == EUCLEAN,
        },
        final(lx).pos <= s.len(),
{
    let must_be_object = flags & PARSE_MUST_BE_OBJECT != 0;
    let must_be_array = flags & PARSE_MUST_BE_ARRAY != 0;
    // The innermost level, and those around it: upstream's stack.
    let mut outer: Vec<Frame> = Vec::new();
    let mut inner = Frame { expect: Expect::Toplevel, elements: Vec::new() };
    loop
        invariant
            lx.pos <= s.len(),
            levels_ok(outer@, inner, must_be_object, must_be_array),
            must_be_object == has_flag(flags, PARSE_MUST_BE_OBJECT),
            must_be_array == has_flag(flags, PARSE_MUST_BE_ARRAY),
        decreases s.len() - lx.pos,
    {
        // `sd_json_parse_continue()`: stop once one top-level value is in
        // hand, before the end token, leaving `lx.pos` at the byte after
        // it. The value is the sole element of the top frame, exactly as
        // the `Token::End` arm takes it.
        if continue_end && outer.len() == 0 {
            if let Expect::End = inner.expect {
                return match inner.elements.pop() {
                    Some(v) => Ok(v),
                    None => Err(EINVAL),
                };
            }
        }
        let token = match tokenize(s, lx) {
            Ok((token, _, _)) => token,
            Err(e) => return Err(e),
        };
        let toplevel = outer.len() == 0;
        let expect = inner.expect;
        let ghost before = inner;
        proof {
            let levels = outer@.push(inner);
            assert(levels[outer.len() as int] == inner);
            assert(all_ok(inner.elements@, DEPTH_MAX - outer.len()));
            assert(!toplevel ==> in_object(expect) || in_array(expect));
        }
        let scalar: Variant = match token {
            Token::End => {
                if !matches!(expect, Expect::End) {
                    return Err(EINVAL);
                }
                // There is one value at the top level in this state.
                return match inner.elements.pop() {
                    Some(v) => Ok(v),
                    None => Err(EINVAL),
                };
            },
            Token::Colon => {
                if !matches!(expect, Expect::ObjectColon) {
                    return Err(EINVAL);
                }
                inner.expect = Expect::ObjectValue;
                proof {
                    lemma_new_state(outer@, before, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::Comma => {
                inner.expect = match expect {
                    Expect::ObjectComma => Expect::ObjectNextKey,
                    Expect::ArrayComma => Expect::ArrayNextElement,
                    _ => return Err(EINVAL),
                };
                proof {
                    lemma_new_state(outer@, before, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::ObjectOpen | Token::ArrayOpen => {
                let object = matches!(token, Token::ObjectOpen);
                if !expect.takes_value() {
                    return Err(EINVAL);
                }
                if toplevel && if object {
                    must_be_array && !must_be_object
                } else {
                    must_be_object && !must_be_array
                } {
                    return Err(EINVAL);
                }
                // The levels around this one and this one, which is
                // upstream's n_stack less one.
                if outer.len() >= DEPTH_MAX {
                    return Err(ELNRNG);
                }
                inner.expect = expect.after_value();
                let ghost waiting = inner;
                let ghost around = outer@;
                outer.push(inner);
                inner = Frame {
                    expect: if object {
                        Expect::ObjectFirstKey
                    } else {
                        Expect::ArrayFirstElement
                    },
                    elements: Vec::new(),
                };
                proof {
                    lemma_open(around, before, waiting, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::ObjectClose | Token::ArrayClose => {
                let object = matches!(token, Token::ObjectClose);
                if object && !matches!(expect, Expect::ObjectFirstKey | Expect::ObjectComma) || !object && !matches!(
                    expect,
                    Expect::ArrayFirstElement | Expect::ArrayComma
                ) {
                    return Err(EINVAL);
                }
                let ghost levels = outer@;
                // Never none: the top level is not in these states.
                let mut around = match outer.pop() {
                    Some(around) => around,
                    None => return Err(EINVAL),
                };
                assert(outer@ =~= levels.drop_last());
                let v = if object {
                    match Variant::new_object(inner.elements) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    }
                } else {
                    Variant::Array(inner.elements)
                };
                around.elements.push(v);
                inner = around;
                proof {
                    lemma_close(levels, before, v, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::String(string) => {
                if !(expect.takes_key() || expect.takes_value()) || toplevel && (must_be_object || must_be_array) {
                    return Err(EINVAL);
                }
                match Variant::new_string(string) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                }
            },
            Token::Real(..) | Token::Integer(_) | Token::Unsigned(_) | Token::Boolean(_) | Token::Null => {
                if !expect.takes_value() || toplevel && (must_be_object || must_be_array) {
                    return Err(EINVAL);
                }
                match token {
                    Token::Real(from, to) => Variant::new_real(real_value(slice_subrange(s, from, to))),
                    Token::Integer(i) => Variant::Integer(i),
                    Token::Unsigned(u) => Variant::Unsigned(u),
                    Token::Boolean(b) => Variant::Boolean(b),
                    _ => Variant::Null,
                }
            },
        };
        inner.expect = expect.after_value();
        inner.elements.push(scalar);
        proof {
            lemma_add_value(outer@, before, inner, scalar, must_be_object, must_be_array);
        }
    }
}

/// `SD_JSON_FORMAT_OFF`: formatting fails with `ENOEXEC`.
pub const FORMAT_OFF: u32 = 1 << 0;

/// `SD_JSON_FORMAT_NEWLINE`
pub const FORMAT_NEWLINE: u32 = 1 << 1;

/// `SD_JSON_FORMAT_PRETTY`
pub const FORMAT_PRETTY: u32 = 1 << 2;

/// `SD_JSON_FORMAT_COLOR`: wrap scalars and strings in ANSI colour
/// sequences. Upstream's `ansi_green()`, `ansi_highlight_blue()` and the
/// like only emit when `colors_enabled()` (an environment and tty check);
/// here the flag means colours on, as upstream behaves with
/// `SYSTEMD_COLORS` set. `SD_JSON_FORMAT_COLOR_AUTO` (`1 << 5`), which
/// consults the environment, is not here: that choice is I/O.
pub const FORMAT_COLOR: u32 = 1 << 4;

/// `SD_JSON_FORMAT_SSE`
pub const FORMAT_SSE: u32 = 1 << 7;

/// `SD_JSON_FORMAT_SEQ`
pub const FORMAT_SEQ: u32 = 1 << 8;

/// `ANSI_GREEN` (`\x1b[0;32m`): the colour of a string, between its quotes.
pub const ANSI_GREEN: [u8; 7] = [0x1b, b'[', b'0', b';', b'3', b'2', b'm'];

/// `ANSI_HIGHLIGHT_BLUE` (`\x1b[0;1;34m`): the colour of a number.
pub const ANSI_HIGHLIGHT_BLUE: [u8; 9] = [0x1b, b'[', b'0', b';', b'1', b';', b'3', b'4', b'm'];

/// `ANSI_HIGHLIGHT` (`\x1b[0;1;39m`): the colour of `true`, `false` and `null`.
pub const ANSI_HIGHLIGHT: [u8; 9] = [0x1b, b'[', b'0', b';', b'1', b';', b'3', b'9', b'm'];

/// `ANSI_NORMAL` (`\x1b[0m`): ends a colour sequence.
pub const ANSI_NORMAL: [u8; 4] = [0x1b, b'[', b'0', b'm'];

/// `DECIMAL_DIG` of the C library: the digits that tell any two `long
/// double` apart, which upstream prints of every real. 21 where a `long
/// double` is the 80-bit type of x86, 36 where it is the 128-bit one, and
/// 17 where it is a `double`.
pub const DECIMAL_DIG: usize = if cfg!(any(target_arch = "x86_64", target_arch = "x86")) {
    21
} else if cfg!(any(target_arch = "aarch64", target_arch = "riscv64", target_arch = "s390x", target_arch = "loongarch64")) {
    36
} else {
    17
};

/// There is no real in `v`, whose digits the standard library writes.
pub open spec fn no_real(v: Variant) -> bool
    decreases v,
{
    match v {
        Variant::Real(_) => false,
        Variant::Array(e) => forall|i: int| 0 <= i < e.len() ==> no_real(#[trigger] e[i]),
        Variant::Object(e) => forall|i: int| 0 <= i < e.len() ==> no_real(#[trigger] e[i]),
        _ => true,
    }
}

/// Not a control character below 0x20, but for the line breaks and tabs
/// of the pretty form.
pub open spec fn plain(c: u8, pretty: bool) -> bool {
    c >= 0x20 || pretty && (c == b'\n' || c == b'\t')
}

/// `b` is `a` with something after it, which is plain if `known`.
pub open spec fn extends(a: Seq<u8>, b: Seq<u8>, known: bool, pretty: bool) -> bool {
    &&& a.len() <= b.len()
    &&& forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k]
    &&& known ==> forall|k: int| a.len() <= k < b.len() ==> plain(#[trigger] b[k], pretty)
}

/// Appends a piece of text that has no control character in it.
fn push_text(out: &mut Vec<u8>, t: &[u8])
    requires
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] >= 0x20,
    ensures
        extends(old(out)@, final(out)@, true, false),
        final(out).len() == old(out).len() + t.len(),
{
    out.extend_from_slice(t);
    assert(forall|k: int| 0 <= k < t.len() ==> #[trigger] out[old(out).len() + k] == t[k]);
    assert forall|k: int| old(out).len() <= k < out.len() implies plain(#[trigger] out[k], false) by {
        assert(out[old(out).len() + (k - old(out).len())] == t[k - old(out).len()]);
    }
}

fn push_tabs(out: &mut Vec<u8>, n: usize)
    ensures
        extends(old(out)@, final(out)@, true, true),
{
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            extends(old(out)@, out@, true, true),
        decreases n - i,
    {
        out.push(b'\t');
        i += 1;
    }
}

/// `printf("%" PRIu64, n)`
fn push_unsigned(out: &mut Vec<u8>, n: u64)
    ensures
        extends(old(out)@, final(out)@, true, false),
        final(out).len() > old(out).len(),
    decreases n,
{
    if n >= 10 {
        push_unsigned(out, n / 10);
    }
    out.push(b'0' + (n % 10) as u8);
}

/// `printf("%" PRIi64, i)`
fn push_integer(out: &mut Vec<u8>, i: i64)
    ensures
        extends(old(out)@, final(out)@, true, false),
{
    if i < 0 {
        out.push(b'-');
        push_unsigned(out, (-(i + 1)) as u64 + 1);
    } else {
        push_unsigned(out, i as u64);
    }
}

/// `printf("%.*e", DECIMAL_DIG, d)` in the C locale: the exact decimal
/// value of `d`, rounded to that many digits after the first. The digits
/// are those of the standard library.
fn format_real(out: &mut Vec<u8>, d: f64)
    ensures
        extends(old(out)@, final(out)@, false, false),
{
    let written: String = format!("{:.*e}", DECIMAL_DIG, d);
    let t = written.as_str().as_bytes();
    // Rust writes the exponent as it is; C with a sign and two digits.
    let mut i = 0;
    while i < t.len() && t[i] != b'e'
        invariant
            i <= t.len(),
            extends(old(out)@, out@, false, false),
        decreases t.len() - i,
    {
        out.push(t[i]);
        i += 1;
    }
    i = if i < t.len() {
        i + 1
    } else {
        i
    };
    out.push(b'e');
    if i < t.len() && t[i] == b'-' {
        out.push(b'-');
        i += 1;
    } else {
        out.push(b'+');
    }
    if t.len() - i < 2 {
        out.push(b'0');
    }
    while i < t.len()
        invariant
            i <= t.len(),
            extends(old(out)@, out@, false, false),
        decreases t.len() - i,
    {
        out.push(t[i]);
        i += 1;
    }
}

/// An array or object whose text has been begun: its elements, and the
/// next one to write.
struct Open<'a> {
    elements: &'a Vec<Variant>,
    object: bool,
    next: usize,
}

/// The steps it takes to write a value.
spec fn steps(v: Variant) -> nat
    decreases v, 0nat,
{
    match v {
        Variant::Array(e) => 2 + steps_from(e, 0),
        Variant::Object(e) => 2 + steps_from(e, 0),
        _ => 1,
    }
}

/// The steps it takes to write the elements from `i` on.
spec fn steps_from(e: Vec<Variant>, i: int) -> nat
    decreases e, e.len() - i,
{
    if 0 <= i < e.len() {
        steps(e[i]) + steps_from(e, i + 1)
    } else {
        0
    }
}

/// The steps left for all that has been begun.
spec fn steps_left(stack: Seq<Open>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else {
        steps_left(stack.drop_last()) + 1 + steps_from(*stack.last().elements, stack.last().next as int)
    }
}

spec fn none_real(o: Open) -> bool {
    forall|i: int| 0 <= i < o.elements.len() ==> no_real(#[trigger] o.elements[i])
}

/// Writes a value, or the beginning of one that has elements, which is
/// returned.
fn begin_value<'a>(out: &mut Vec<u8>, v: &'a Variant, pretty: bool, color: bool) -> (r: Option<Open<'a>>)
    ensures
        extends(old(out)@, final(out)@, no_real(*v) && !color, pretty),
        r matches Some(o) ==> o.next == 0 && steps(*v) == 2 + steps_from(*o.elements, 0) && (no_real(*v) ==> none_real(o)),
{
    let (elements, object) = match v {
        Variant::Null => {
            if color {
                push_ansi(out, ANSI_HIGHLIGHT.as_slice());
            }
            push_text(out, [b'n', b'u', b'l', b'l'].as_slice());
            if color {
                push_ansi(out, ANSI_NORMAL.as_slice());
            }
            return None;
        },
        Variant::Boolean(b) => {
            if color {
                push_ansi(out, ANSI_HIGHLIGHT.as_slice());
            }
            if *b {
                push_text(out, [b't', b'r', b'u', b'e'].as_slice());
            } else {
                push_text(out, [b'f', b'a', b'l', b's', b'e'].as_slice());
            }
            if color {
                push_ansi(out, ANSI_NORMAL.as_slice());
            }
            return None;
        },
        Variant::Integer(i) => {
            if color {
                push_ansi(out, ANSI_HIGHLIGHT_BLUE.as_slice());
            }
            push_integer(out, *i);
            if color {
                push_ansi(out, ANSI_NORMAL.as_slice());
            }
            return None;
        },
        Variant::Unsigned(u) => {
            if color {
                push_ansi(out, ANSI_HIGHLIGHT_BLUE.as_slice());
            }
            push_unsigned(out, *u);
            if color {
                push_ansi(out, ANSI_NORMAL.as_slice());
            }
            return None;
        },
        Variant::Real(d) => {
            if color {
                push_ansi(out, ANSI_HIGHLIGHT_BLUE.as_slice());
            }
            format_real(out, *d);
            if color {
                push_ansi(out, ANSI_NORMAL.as_slice());
            }
            return None;
        },
        Variant::String(s) => {
            format_string(out, s.as_slice(), color);
            return None;
        },
        Variant::Array(e) => (e, false),
        Variant::Object(e) => (e, true),
    };
    out.push(
        if object {
            b'{'
        } else {
            b'['
        },
    );
    if elements.len() == 0 {
        out.push(
            if object {
                b'}'
            } else {
                b']'
            },
        );
        return None;
    }
    if pretty {
        out.push(b'\n');
    }
    Some(Open { elements, object, next: 0 })
}

/// `json_format()` without sources and censoring. It keeps its own stack,
/// so that a deep value costs memory and no call depth. `color` wraps each
/// scalar and string in ANSI sequences; the structure (brackets, commas,
/// colons, whitespace) stays uncoloured, as upstream has it.
// port: src/libsystemd/sd-json/sd-json.c json_format partial
fn format_into(out: &mut Vec<u8>, root: &Variant, pretty: bool, color: bool)
    ensures
        extends(old(out)@, final(out)@, no_real(*root) && !color, pretty),
{
    let mut stack: Vec<Open> = Vec::new();
    if let Some(o) = begin_value(out, root, pretty, color) {
        stack.push(o);
    }
    loop
        invariant
            extends(old(out)@, out@, no_real(*root) && !color, pretty),
            no_real(*root) ==> forall|k: int| 0 <= k < stack.len() ==> none_real(#[trigger] stack[k]),
        decreases steps_left(stack@),
    {
        let ghost before = stack@;
        let mut top = match stack.pop() {
            Some(top) => top,
            None => return,
        };
        assert(stack@ =~= before.drop_last());
        assert(top == before.last());
        // The levels around this one.
        let depth = stack.len();
        if top.next >= top.elements.len() {
            // The end of this one.
            if pretty {
                out.push(b'\n');
                push_tabs(out, depth);
            }
            out.push(
                if top.object {
                    b'}'
                } else {
                    b']'
                },
            );
            continue;
        }
        if top.object && top.next % 2 == 1 {
            if pretty {
                out.push(b' ');
                out.push(b':');
                out.push(b' ');
            } else {
                out.push(b':');
            }
        } else {
            if top.next > 0 {
                out.push(b',');
                if pretty {
                    out.push(b'\n');
                }
            }
            if pretty {
                push_tabs(out, depth);
                out.push(b'\t');
            }
        }
        let element = &top.elements[top.next];
        top.next += 1;
        let ghost around = stack@;
        stack.push(top);
        let ghost here = stack@;
        proof {
            assert(here.drop_last() =~= around);
            assert(here.last() == top);
            assert(steps_left(before) == steps_left(around) + 1 + steps_from(*top.elements, top.next - 1));
            assert(steps_left(here) == steps_left(around) + 1 + steps_from(*top.elements, top.next as int));
            assert(steps_left(here) + steps(*element) == steps_left(before));
            assert(no_real(*root) ==> none_real(before.last()));
        }
        if let Some(o) = begin_value(out, element, pretty, color) {
            stack.push(o);
            proof {
                assert(stack@.drop_last() =~= here);
                assert(stack@.last() == o);
                assert(steps_left(stack@) == steps_left(here) + 1 + steps_from(*o.elements, 0));
            }
        }
    }
}

/// How many line breaks end a text that is neither pretty nor a record:
/// two after an event, else one if it is asked for.
pub open spec fn line_breaks(flags: u32) -> int {
    if has_flag(flags, FORMAT_SSE) {
        2
    } else if has_flag(flags, FORMAT_NEWLINE) {
        1
    } else {
        0
    }
}

/// `sd_json_variant_format()`: the text of `v`. `flags` are the
/// `FORMAT_*` above, `FORMAT_COLOR` included; the automatic ones, sources
/// and censoring are not there. With `FORMAT_COLOR` the output carries ANSI
/// escapes, so the "one line without a control character" guarantee below
/// holds only without it.
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_format partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_dump partial
pub fn format(v: &Variant, flags: u32) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            // One line without a control character, but for the line
            // breaks that may be asked for at the end.
            Ok(t) => no_real(*v) && !has_flag(flags, FORMAT_PRETTY) && !has_flag(flags, FORMAT_SEQ)
                && !has_flag(flags, FORMAT_COLOR) ==> {
                let text = t.len() - line_breaks(flags);
                &&& 0 <= text
                &&& forall|k: int| 0 <= k < text ==> #[trigger] t[k] >= 0x20
                &&& forall|k: int| text <= k < t.len() ==> #[trigger] t[k] == b'\n'
            },
            Err(e) => e == ENOEXEC && has_flag(flags, FORMAT_OFF),
        },
{
    if flags & FORMAT_OFF != 0 {
        return Err(ENOEXEC);
    }
    let pretty = flags & FORMAT_PRETTY != 0;
    let sse = flags & FORMAT_SSE != 0;
    let seq = flags & FORMAT_SEQ != 0;
    let newline = flags & FORMAT_NEWLINE != 0;
    let color = flags & FORMAT_COLOR != 0;
    let mut out: Vec<u8> = Vec::new();
    if sse {
        push_text(&mut out, [b'd', b'a', b't', b'a', b':', b' '].as_slice());
    }
    if seq {
        // ASCII Record Separator
        out.push(0x1e);
    }
    format_into(&mut out, v, pretty, color);
    if pretty || seq || sse || newline {
        out.push(b'\n');
    }
    if sse {
        out.push(b'\n');
    }
    Ok(out)
}

/// `sd_json_variant_type_t`: the type of a value. `Number` is the
/// pseudo-type [`Variant::has_type`] accepts for any of `Integer`,
/// `Unsigned` and `Real`; [`Variant::vtype`] never returns it, as a stored
/// value always has one of the concrete types.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonType {
    String,
    Integer,
    Unsigned,
    Real,
    Number,
    Boolean,
    Array,
    Object,
    Null,
}

/// `(int64_t) d` as the x86-64 `cvttsd2si` instruction computes it, which
/// is what upstream's casts compile to: the truncation toward zero when
/// `d` lies in `[-2^63, 2^63)`, and the "integer indefinite" `INT64_MIN`
/// for anything out of range (including the infinities and NaN, which the
/// enum never holds). Rust's own `as` saturates instead, which would turn
/// `2^63` into `i64::MAX` and so differ from upstream right at the edge.
fn real_as_i64(d: f64) -> (r: i64) {
    if -9223372036854775808.0f64 <= d && d < 9223372036854775808.0f64 {
        d as i64
    } else {
        i64::MIN
    }
}

/// `(uint64_t) d` for a `d` in range `[0, 2^64)`; out of range the only
/// thing that matters is that the value does not round-trip to `d`, so `0`
/// stands in for upstream's implementation-defined result there.
fn real_as_u64(d: f64) -> (r: u64) {
    if 0.0f64 <= d && d < 18446744073709551616.0f64 {
        d as u64
    } else {
        0
    }
}

impl Variant {
    /// `sd_json_variant_new_null()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_null tested=json_differential
    pub fn new_null() -> (r: Variant)
        ensures
            r == Variant::Null,
    {
        Variant::Null
    }

    /// `sd_json_variant_new_boolean()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_boolean tested=json_differential
    pub fn new_boolean(b: bool) -> (r: Variant)
        ensures
            r == Variant::Boolean(b),
    {
        Variant::Boolean(b)
    }

    /// `sd_json_variant_new_integer()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_integer tested=json_differential
    pub fn new_integer(i: i64) -> (r: Variant)
        ensures
            r == Variant::Integer(i),
    {
        Variant::Integer(i)
    }

    /// `sd_json_variant_new_unsigned()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_unsigned tested=json_differential
    pub fn new_unsigned(u: u64) -> (r: Variant)
        ensures
            r == Variant::Unsigned(u),
    {
        Variant::Unsigned(u)
    }

    /// `sd_json_variant_new_hex()`: the bytes of `p` as a string of two
    /// lower-case hex digits each, which is always valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_hex tested=json_differential
    pub fn new_hex(p: &[u8]) -> (r: Variant)
        ensures
            r is String,
    {
        Variant::String(hexmem(p))
    }

    /// `sd_json_variant_new_id128()`: the 32 lower-case hex digits of the
    /// 128-bit ID as a string.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_id128 tested=json_differential
    pub fn new_id128(id: &[u8; 16]) -> (r: Variant)
        ensures
            r is String,
    {
        let a = id128::to_string(id);
        let mut s: Vec<u8> = Vec::new();
        let mut k = 0;
        while k < 32
            invariant
                k <= 32,
            decreases 32 - k,
        {
            s.push(a[k]);
            k += 1;
        }
        Variant::String(s)
    }

    /// `sd_json_variant_new_uuid()`: the ID as the 36 characters of a UUID
    /// string.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_uuid tested=json_differential
    pub fn new_uuid(id: &[u8; 16]) -> (r: Variant)
        ensures
            r is String,
    {
        let a = id128::to_uuid_string(id);
        let mut s: Vec<u8> = Vec::new();
        let mut k = 0;
        while k < 36
            invariant
                k <= 36,
            decreases 36 - k,
        {
            s.push(a[k]);
            k += 1;
        }
        Variant::String(s)
    }

    /// `sd_json_variant_new_array_bytes()`: an array with one unsigned
    /// element for each byte of `p`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_array_bytes tested=json_differential
    pub fn new_array_bytes(p: &[u8]) -> (r: Variant)
        ensures
            r is Array,
    {
        let mut e: Vec<Variant> = Vec::new();
        let mut i = 0;
        while i < p.len()
            invariant
                i <= p.len(),
            decreases p.len() - i,
        {
            e.push(Variant::Unsigned(p[i] as u64));
            i += 1;
        }
        Variant::Array(e)
    }

    /// `sd_json_variant_new_array_strv()`: an array of string elements, one
    /// for each byte string in `l`. Each must be valid UTF-8, as JSON
    /// strings are, or the result is `EUCLEAN`. (Upstream reads C strings,
    /// which cannot hold an embedded NUL; `l` is expected to be free of
    /// one.)
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_array_strv tested=json_differential
    pub fn new_array_strv(l: &[Vec<u8>]) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v is Array,
                Err(e) => e == EUCLEAN,
            },
    {
        let mut e: Vec<Variant> = Vec::new();
        let mut i = 0;
        while i < l.len()
            invariant
                i <= l.len(),
            decreases l.len() - i,
        {
            let item: &[u8] = l[i].as_slice();
            if !utf8_valid(item) {
                return Err(EUCLEAN);
            }
            e.push(Variant::String(to_vec(item)));
            i += 1;
        }
        Ok(Variant::Array(e))
    }

    /// `sd_json_variant_type()`: the type of this value. Never `Number`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_type tested=json_differential
    pub fn vtype(&self) -> (r: JsonType)
        ensures
            r != JsonType::Number,
    {
        match self {
            Variant::Null => JsonType::Null,
            Variant::Boolean(_) => JsonType::Boolean,
            Variant::Integer(_) => JsonType::Integer,
            Variant::Unsigned(_) => JsonType::Unsigned,
            Variant::Real(_) => JsonType::Real,
            Variant::String(_) => JsonType::String,
            Variant::Array(_) => JsonType::Array,
            Variant::Object(_) => JsonType::Object,
        }
    }

    /// `sd_json_variant_has_type()`: whether this value is of `t`, allowing
    /// the conversions upstream allows — the three number types to one
    /// another where the value survives the round trip, any of them to the
    /// pseudo-type `Number`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_has_type tested=json_differential
    pub fn has_type(&self, t: JsonType) -> bool {
        let rt = self.vtype();
        if rt == t {
            return true;
        }
        if t == JsonType::Number {
            return rt == JsonType::Integer || rt == JsonType::Unsigned || rt == JsonType::Real;
        }
        match self {
            Variant::Integer(i) =>
                match t {
                    JsonType::Unsigned => *i >= 0,
                    JsonType::Real => real_as_i64(*i as f64) == *i,
                    _ => false,
                },
            Variant::Unsigned(u) =>
                match t {
                    JsonType::Integer => *u <= i64::MAX as u64,
                    JsonType::Real => real_as_u64(*u as f64) == *u,
                    _ => false,
                },
            Variant::Real(d) =>
                match t {
                    JsonType::Integer => (real_as_i64(*d) as f64) == *d,
                    JsonType::Unsigned => (real_as_u64(*d) as f64) == *d,
                    _ => false,
                },
            _ => false,
        }
    }

    /// `sd_json_variant_is_string()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_string tested=json_differential
    pub fn is_string(&self) -> bool {
        self.has_type(JsonType::String)
    }

    /// `sd_json_variant_is_integer()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_integer tested=json_differential
    pub fn is_integer(&self) -> bool {
        self.has_type(JsonType::Integer)
    }

    /// `sd_json_variant_is_unsigned()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_unsigned tested=json_differential
    pub fn is_unsigned(&self) -> bool {
        self.has_type(JsonType::Unsigned)
    }

    /// `sd_json_variant_is_real()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_real tested=json_differential
    pub fn is_real(&self) -> bool {
        self.has_type(JsonType::Real)
    }

    /// `sd_json_variant_is_number()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_number tested=json_differential
    pub fn is_number(&self) -> bool {
        self.has_type(JsonType::Number)
    }

    /// `sd_json_variant_is_boolean()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_boolean tested=json_differential
    pub fn is_boolean(&self) -> bool {
        self.has_type(JsonType::Boolean)
    }

    /// `sd_json_variant_is_array()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_array tested=json_differential
    pub fn is_array(&self) -> bool {
        self.has_type(JsonType::Array)
    }

    /// `sd_json_variant_is_object()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_object tested=json_differential
    pub fn is_object(&self) -> bool {
        self.has_type(JsonType::Object)
    }

    /// `sd_json_variant_is_null()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_null tested=json_differential
    pub fn is_null(&self) -> bool {
        self.has_type(JsonType::Null)
    }

    /// `sd_json_variant_is_negative()`: a real or signed integer below
    /// zero. An unsigned is never negative, and anything else answers
    /// false too.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_negative tested=json_differential
    pub fn is_negative(&self) -> bool {
        match self {
            Variant::Real(d) => *d < 0.0f64,
            Variant::Integer(i) => *i < 0,
            _ => false,
        }
    }

    /// `sd_json_variant_is_blank_object()`: null, or an object with no
    /// elements.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_blank_object tested=json_differential
    pub fn is_blank_object(&self) -> bool {
        self.is_null() || (self.is_object() && self.elements() == 0)
    }

    /// `sd_json_variant_is_blank_array()`: null, or an array with no
    /// elements.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_blank_array tested=json_differential
    pub fn is_blank_array(&self) -> bool {
        self.is_null() || (self.is_array() && self.elements() == 0)
    }

    /// `sd_json_variant_elements()`: how many elements an array or object
    /// has (for an object, keys and values both), and zero for anything
    /// else.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_elements tested=json_differential
    pub fn elements(&self) -> usize {
        match self {
            Variant::Array(e) => e.len(),
            Variant::Object(e) => e.len(),
            _ => 0,
        }
    }

    /// `sd_json_variant_by_index()`: the element at `index` of an array or
    /// object, or `None` when there is none or this is neither.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_index tested=json_differential
    pub fn by_index(&self, index: usize) -> (r: Option<&Variant>) {
        match self {
            Variant::Array(e) =>
                if index < e.len() {
                    Some(&e[index])
                } else {
                    None
                },
            Variant::Object(e) =>
                if index < e.len() {
                    Some(&e[index])
                } else {
                    None
                },
            _ => None,
        }
    }

    /// `sd_json_variant_by_key_full()`: the key and value of an object
    /// whose key string is `key`, searched linearly. `None` when this is
    /// not an object or has no such key.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_key_full tested=json_differential
    pub fn by_key_full(&self, key: &[u8]) -> (r: Option<(&Variant, &Variant)>) {
        match self {
            Variant::Object(e) => {
                let n = e.len();
                let pairs = n / 2;
                let mut p = 0;
                while p < pairs
                    invariant
                        p <= pairs,
                        pairs == n / 2,
                        n == e.len(),
                    decreases pairs - p,
                {
                    let ki = 2 * p;
                    assert(ki + 1 < n);
                    let is_match = match &e[ki] {
                        Variant::String(s) => bytes_eq(s.as_slice(), key),
                        _ => false,
                    };
                    if is_match {
                        return Some((&e[ki], &e[ki + 1]));
                    }
                    p += 1;
                }
                None
            }
            _ => None,
        }
    }

    /// `sd_json_variant_by_key()`: the value of an object at key `key`, or
    /// `None`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_key tested=json_differential
    pub fn by_key(&self, key: &[u8]) -> (r: Option<&Variant>) {
        match self.by_key_full(key) {
            Some((_, v)) => Some(v),
            None => None,
        }
    }

    /// `sd_json_variant_string()`: the bytes of a string value, or `None`
    /// for anything else.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_string tested=json_differential
    pub fn string(&self) -> (r: Option<&[u8]>) {
        match self {
            Variant::String(s) => Some(s.as_slice()),
            _ => None,
        }
    }

    /// `sd_json_variant_boolean()`: the value of a boolean, and false for
    /// anything else.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_boolean tested=json_differential
    pub fn boolean(&self) -> bool {
        match self {
            Variant::Boolean(b) => *b,
            _ => false,
        }
    }

    /// `sd_json_variant_integer()`: the value of a number as a signed
    /// integer, when it fits and survives the conversion, and zero
    /// otherwise.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_integer tested=json_differential
    pub fn integer(&self) -> i64 {
        match self {
            Variant::Integer(i) => *i,
            Variant::Unsigned(u) =>
                if *u <= i64::MAX as u64 {
                    *u as i64
                } else {
                    0
                },
            Variant::Real(d) => {
                let converted = real_as_i64(*d);
                if (converted as f64) == *d {
                    converted
                } else {
                    0
                }
            }
            _ => 0,
        }
    }

    /// `sd_json_variant_unsigned()`: the value of a number as an unsigned
    /// integer, when it fits and survives the conversion, and zero
    /// otherwise.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_unsigned tested=json_differential
    pub fn unsigned(&self) -> u64 {
        match self {
            Variant::Integer(i) =>
                if *i >= 0 {
                    *i as u64
                } else {
                    0
                },
            Variant::Unsigned(u) => *u,
            Variant::Real(d) => {
                let converted = real_as_u64(*d);
                if (converted as f64) == *d {
                    converted
                } else {
                    0
                }
            }
            _ => 0,
        }
    }

    /// `sd_json_variant_real()`: the value of a number as a real, when it
    /// survives the conversion, and zero otherwise.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_real tested=json_differential
    pub fn real(&self) -> f64 {
        match self {
            Variant::Real(d) => *d,
            Variant::Integer(i) => {
                let converted = *i as f64;
                if real_as_i64(converted) == *i {
                    converted
                } else {
                    0.0f64
                }
            }
            Variant::Unsigned(u) => {
                let converted = *u as f64;
                if real_as_u64(converted) == *u {
                    converted
                } else {
                    0.0f64
                }
            }
            _ => 0.0f64,
        }
    }

    /// `sd_json_variant_is_sorted()`: true unless this is an object with
    /// more than one key whose keys are not in strictly ascending `strcmp`
    /// order. Only the top level is looked at.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_sorted tested=json_differential
    pub fn is_sorted(&self) -> bool {
        match self {
            Variant::Object(e) => {
                let n = e.len();
                let pairs = n / 2;
                let mut p = 1;
                while p < pairs
                    invariant
                        1 <= p,
                        pairs == n / 2,
                        n == e.len(),
                    decreases pairs - p,
                {
                    assert(2 * p < n);
                    let prev: &[u8] = match &e[2 * p - 2] {
                        Variant::String(s) => s.as_slice(),
                        _ => [].as_slice(),
                    };
                    let cur: &[u8] = match &e[2 * p] {
                        Variant::String(s) => s.as_slice(),
                        _ => [].as_slice(),
                    };
                    if compare(prev, cur) != Ordering::Less {
                        return false;
                    }
                    p += 1;
                }
                true
            }
            _ => true,
        }
    }

    /// `sd_json_variant_strv()`: the strings of an array of strings. An
    /// array with a non-string element gives `EINVAL`; so does a value
    /// that is neither null nor an array. Null, like `NULL`, gives the
    /// empty list.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_strv tested=json_differential
    pub fn strv(&self) -> (r: Result<Vec<Vec<u8>>, i32>) {
        if self.is_null() {
            return Ok(Vec::new());
        }
        match self {
            Variant::Array(e) => {
                let n = e.len();
                let mut out: Vec<Vec<u8>> = Vec::new();
                let mut i = 0;
                while i < n
                    invariant
                        i <= n,
                        n == e.len(),
                    decreases n - i,
                {
                    match &e[i] {
                        Variant::String(s) => out.push(to_vec(s.as_slice())),
                        _ => return Err(EINVAL),
                    }
                    i += 1;
                }
                Ok(out)
            }
            _ => Err(EINVAL),
        }
    }
}

/// `EPIPE`: a hex or base64 string ends in the middle of a group.
pub const EPIPE: i32 = 32;

/// `ENAMETOOLONG`: base64 padding is followed by more than whitespace.
pub const ENAMETOOLONG: i32 = 36;

/// `EMEDIUMTYPE`: [`Variant::sort`] on a value that is not an object, and
/// [`Variant::normalize`] on one that is neither an object nor an array.
pub const EMEDIUMTYPE: i32 = 124;

/// `base64char()`: the base64 digit for the low six bits of `x`, from the
/// alphabet `A-Za-z0-9+/`.
pub open spec fn base64char_spec(x: u8) -> u8 {
    let v = (x & 63) as u8;
    if v < 26 {
        (b'A' + v) as u8
    } else if v < 52 {
        (b'a' + (v - 26)) as u8
    } else if v < 62 {
        (b'0' + (v - 52)) as u8
    } else if v == 62 {
        b'+'
    } else {
        b'/'
    }
}

// port: src/basic/hexdecoct.c base64char tested=json_differential
pub fn base64char(x: u8) -> (r: u8)
    ensures
        r == base64char_spec(x),
        r >= 0x20,
{
    assert((x & 63) < 64) by (bit_vector);
    let v = x & 63;
    if v < 26 {
        b'A' + v
    } else if v < 52 {
        b'a' + (v - 26)
    } else if v < 62 {
        b'0' + (v - 52)
    } else if v == 62 {
        b'+'
    } else {
        b'/'
    }
}

/// `base32hexchar()`: the base32hex digit for the low five bits of `x`,
/// from the alphabet `0-9A-V` (RFC 4648 section 7).
pub open spec fn base32hexchar_spec(x: u8) -> u8 {
    let v = (x & 31) as u8;
    if v < 10 {
        (b'0' + v) as u8
    } else {
        (b'A' + (v - 10)) as u8
    }
}

// port: src/basic/hexdecoct.c base32hexchar tested=json_differential
pub fn base32hexchar(x: u8) -> (r: u8)
    ensures
        r == base32hexchar_spec(x),
        r >= 0x20,
{
    assert((x & 31) < 32) by (bit_vector);
    let v = x & 31;
    if v < 10 {
        b'0' + v
    } else {
        b'A' + (v - 10)
    }
}

/// `unbase64char()`: the six-bit value of a base64 digit, of the regular
/// (`+/`) or the URL-safe (`-_`) alphabet, and `None` for anything else.
pub open spec fn unbase64char_spec(c: u8) -> Option<u8> {
    if b'A' <= c <= b'Z' {
        Some((c - b'A') as u8)
    } else if b'a' <= c <= b'z' {
        Some((c - b'a' + 26) as u8)
    } else if b'0' <= c <= b'9' {
        Some((c - b'0' + 52) as u8)
    } else if c == b'+' || c == b'-' {
        Some(62)
    } else if c == b'/' || c == b'_' {
        Some(63)
    } else {
        None
    }
}

// port: src/basic/hexdecoct.c unbase64char tested=json_differential
pub fn unbase64char(c: u8) -> (r: Option<u8>)
    ensures
        r == unbase64char_spec(c),
        r matches Some(v) ==> v < 64,
{
    if b'A' <= c && c <= b'Z' {
        Some(c - b'A')
    } else if b'a' <= c && c <= b'z' {
        Some(c - b'a' + 26)
    } else if b'0' <= c && c <= b'9' {
        Some(c - b'0' + 52)
    } else if c == b'+' || c == b'-' {
        Some(62)
    } else if c == b'/' || c == b'_' {
        Some(63)
    } else {
        None
    }
}

/// How a base64 digit position reads: the end of the text, a `=` pad, a
/// digit, or a byte that is neither.
pub enum B64 {
    End,
    Pad,
    Bad,
    Digit(u8),
}

/// `unbase64_next()`: skip whitespace, read one base64 digit or `=`, then
/// skip the whitespace after it; `from` moves past what was read.
fn b64_next(s: &[u8], from: usize) -> (r: (B64, usize))
    requires
        from <= s.len(),
    ensures
        from <= r.1 <= s.len(),
        !(r.0 is End) ==> from < r.1,
        r.0 matches B64::Digit(v) ==> v < 64,
{
    let mut i = from;
    while i < s.len() && is_ws(s[i])
        invariant
            from <= i <= s.len(),
        decreases s.len() - i,
    {
        i = i + 1;
    }
    if i >= s.len() {
        return (B64::End, i);
    }
    let here = s[i];
    let out = if here == b'=' {
        B64::Pad
    } else {
        match unbase64char(here) {
            Some(v) => B64::Digit(v),
            None => B64::Bad,
        }
    };
    i = i + 1;
    while i < s.len() && is_ws(s[i])
        invariant
            from < i <= s.len(),
        decreases s.len() - i,
    {
        i = i + 1;
    }
    (out, i)
}

impl Variant {
    /// `sd_json_variant_new_base64()`: the bytes of `p` as a base64 string
    /// with `=` padding (`base64mem()`), always valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_base64 tested=json_differential
    // port: src/basic/hexdecoct.c base64mem_full partial
    pub fn new_base64(p: &[u8]) -> (r: Variant)
        ensures
            r is String,
    {
        let mut out: Vec<u8> = Vec::new();
        let n = p.len();
        let mut i = 0;
        while n - i >= 3
            invariant
                i <= n,
                n == p.len(),
                i % 3 == 0,
            decreases n - i,
        {
            assert(i + 2 < n);
            let x0 = p[i];
            let x1 = p[i + 1];
            let x2 = p[i + 2];
            out.push(base64char(x0 / 4));
            out.push(base64char((x0 % 4) * 16 + x1 / 16));
            out.push(base64char((x1 % 16) * 4 + x2 / 64));
            out.push(base64char(x2 % 64));
            i = i + 3;
        }
        let rem = n - i;
        if rem == 2 {
            let x0 = p[i];
            let x1 = p[i + 1];
            out.push(base64char(x0 / 4));
            out.push(base64char((x0 % 4) * 16 + x1 / 16));
            out.push(base64char((x1 % 16) * 4));
            out.push(b'=');
        } else if rem == 1 {
            let x0 = p[i];
            out.push(base64char(x0 / 4));
            out.push(base64char((x0 % 4) * 16));
            out.push(b'=');
            out.push(b'=');
        }
        Variant::String(out)
    }

    /// `sd_json_variant_new_base32hex()`: the bytes of `p` as a base32hex
    /// string without padding (`base32hexmem(.., false)`), always valid
    /// UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_base32hex tested=json_differential
    // port: src/basic/hexdecoct.c base32hexmem partial
    pub fn new_base32hex(p: &[u8]) -> (r: Variant)
        ensures
            r is String,
    {
        let mut out: Vec<u8> = Vec::new();
        let n = p.len();
        let mut i = 0;
        while n - i >= 5
            invariant
                i <= n,
                n == p.len(),
                i % 5 == 0,
            decreases n - i,
        {
            assert(i + 4 < n);
            let x0 = p[i];
            let x1 = p[i + 1];
            let x2 = p[i + 2];
            let x3 = p[i + 3];
            let x4 = p[i + 4];
            out.push(base32hexchar(x0 / 8));
            out.push(base32hexchar((x0 % 8) * 4 + x1 / 64));
            out.push(base32hexchar((x1 % 64) / 2));
            out.push(base32hexchar((x1 % 2) * 16 + x2 / 16));
            out.push(base32hexchar((x2 % 16) * 2 + x3 / 128));
            out.push(base32hexchar((x3 % 128) / 4));
            out.push(base32hexchar((x3 % 4) * 8 + x4 / 32));
            out.push(base32hexchar(x4 % 32));
            i = i + 5;
        }
        let rem = n - i;
        if rem == 4 {
            let x0 = p[i];
            let x1 = p[i + 1];
            let x2 = p[i + 2];
            let x3 = p[i + 3];
            out.push(base32hexchar(x0 / 8));
            out.push(base32hexchar((x0 % 8) * 4 + x1 / 64));
            out.push(base32hexchar((x1 % 64) / 2));
            out.push(base32hexchar((x1 % 2) * 16 + x2 / 16));
            out.push(base32hexchar((x2 % 16) * 2 + x3 / 128));
            out.push(base32hexchar((x3 % 128) / 4));
            out.push(base32hexchar((x3 % 4) * 8));
        } else if rem == 3 {
            let x0 = p[i];
            let x1 = p[i + 1];
            let x2 = p[i + 2];
            out.push(base32hexchar(x0 / 8));
            out.push(base32hexchar((x0 % 8) * 4 + x1 / 64));
            out.push(base32hexchar((x1 % 64) / 2));
            out.push(base32hexchar((x1 % 2) * 16 + x2 / 16));
            out.push(base32hexchar((x2 % 16) * 2));
        } else if rem == 2 {
            let x0 = p[i];
            let x1 = p[i + 1];
            out.push(base32hexchar(x0 / 8));
            out.push(base32hexchar((x0 % 8) * 4 + x1 / 64));
            out.push(base32hexchar((x1 % 64) / 2));
            out.push(base32hexchar((x1 % 2) * 16));
        } else if rem == 1 {
            let x0 = p[i];
            out.push(base32hexchar(x0 / 8));
            out.push(base32hexchar((x0 % 8) * 4));
        }
        Variant::String(out)
    }

    /// `sd_json_variant_new_octescape()`: the bytes of `p` with every
    /// control character, `"`, `\` and byte above 126 written as `\nnn`
    /// octal (`octescape()`), always printable ASCII.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_octescape tested=json_differential
    // port: src/basic/escape.c octescape_full partial
    pub fn new_octescape(p: &[u8]) -> (r: Variant)
        ensures
            r is String,
    {
        let mut out: Vec<u8> = Vec::new();
        let mut i = 0;
        while i < p.len()
            invariant
                i <= p.len(),
            decreases p.len() - i,
        {
            let u = p[i];
            if u < 0x20 || u >= 127 || u == b'\\' || u == b'"' {
                out.push(b'\\');
                out.push(b'0' + u / 64);
                out.push(b'0' + (u / 8) % 8);
                out.push(b'0' + u % 8);
            } else {
                out.push(u);
            }
            i = i + 1;
        }
        Variant::String(out)
    }

    /// `sd_json_variant_unhex()`: the bytes a hex string stands for,
    /// whitespace between digits ignored (`unhexmem_full()`). `EINVAL` for a
    /// value that is not a string or a byte that is neither a hex digit nor
    /// whitespace, `EPIPE` for an odd number of digits.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_unhex tested=json_differential
    // port: src/basic/hexdecoct.c unhexmem_full tested=json_differential
    pub fn unhex(&self) -> (r: Result<Vec<u8>, i32>)
        ensures
            match r {
                Ok(_) => self is String,
                Err(e) => e == EINVAL || e == EPIPE,
            },
    {
        let s: &[u8] = match self {
            Variant::String(s) => s.as_slice(),
            _ => return Err(EINVAL),
        };
        let mut out: Vec<u8> = Vec::new();
        let mut i = 0;
        loop
            invariant
                i <= s.len(),
                self is String,
            decreases s.len() - i,
        {
            let ghost start = i;
            // The first digit of a byte, skipping whitespace before it.
            while i < s.len() && is_ws(s[i])
                invariant
                    start <= i <= s.len(),
                decreases s.len() - i,
            {
                i = i + 1;
            }
            if i >= s.len() {
                return Ok(out);
            }
            let a = match unhexchar(s[i]) {
                Some(a) => a,
                None => return Err(EINVAL),
            };
            assert(a < 16);
            i = i + 1;
            while i < s.len() && is_ws(s[i])
                invariant
                    start < i <= s.len(),
                decreases s.len() - i,
            {
                i = i + 1;
            }
            // The second digit; its absence is an odd count.
            if i >= s.len() {
                return Err(EPIPE);
            }
            let b = match unhexchar(s[i]) {
                Some(b) => b,
                None => return Err(EINVAL),
            };
            assert(b < 16);
            i = i + 1;
            while i < s.len() && is_ws(s[i])
                invariant
                    start < i <= s.len(),
                decreases s.len() - i,
            {
                i = i + 1;
            }
            out.push(a * 16 + b);
        }
    }

    /// `sd_json_variant_unbase64()`: the bytes a base64 string stands for,
    /// whitespace ignored (`unbase64mem_full()`). `EINVAL` for a value that
    /// is not a string, a stray byte or misplaced padding; `EPIPE` for a
    /// truncated group; `ENAMETOOLONG` for anything but whitespace after the
    /// padding.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_unbase64 tested=json_differential
    // port: src/basic/hexdecoct.c unbase64mem_full tested=json_differential
    pub fn unbase64(&self) -> (r: Result<Vec<u8>, i32>)
        ensures
            match r {
                Ok(_) => self is String,
                Err(e) => e == EINVAL || e == EPIPE || e == ENAMETOOLONG,
            },
    {
        let s: &[u8] = match self {
            Variant::String(s) => s.as_slice(),
            _ => return Err(EINVAL),
        };
        let mut out: Vec<u8> = Vec::new();
        let mut i = 0;
        loop
            invariant
                i <= s.len(),
                self is String,
            decreases s.len() - i,
        {
            let (a, ia) = b64_next(s, i);
            let av = match a {
                B64::End => return Ok(out),
                B64::Bad => return Err(EINVAL),
                // Padding is not allowed at the start of a group.
                B64::Pad => return Err(EINVAL),
                B64::Digit(v) => v,
            };
            let (b, ib) = b64_next(s, ia);
            let bv = match b {
                B64::End => return Err(EPIPE),
                B64::Bad => return Err(EINVAL),
                // Nor at the second character.
                B64::Pad => return Err(EINVAL),
                B64::Digit(v) => v,
            };
            let (c, ic) = b64_next(s, ib);
            let (d, id) = b64_next(s, ic);
            // Upstream reads c and d and reports their End/stray-byte errors
            // before looking at where the padding sits.
            match c {
                B64::End => return Err(EPIPE),
                B64::Bad => return Err(EINVAL),
                _ => {},
            }
            match d {
                B64::End => return Err(EPIPE),
                B64::Bad => return Err(EINVAL),
                _ => {},
            }
            if matches!(c, B64::Pad) {
                // Padding at the third character: the fourth must pad too.
                if !matches!(d, B64::Pad) {
                    return Err(EINVAL);
                }
                if bv % 16 != 0 {
                    return Err(EINVAL);
                }
                if id < s.len() {
                    return Err(ENAMETOOLONG);
                }
                out.push(av * 4 + bv / 16);
                return Ok(out);
            }
            let cv = match c {
                B64::Digit(v) => v,
                _ => return Err(EINVAL),
            };
            if matches!(d, B64::Pad) {
                if cv % 4 != 0 {
                    return Err(EINVAL);
                }
                if id < s.len() {
                    return Err(ENAMETOOLONG);
                }
                out.push(av * 4 + bv / 16);
                out.push((bv % 16) * 16 + cv / 4);
                return Ok(out);
            }
            let dv = match d {
                B64::Digit(v) => v,
                _ => return Err(EINVAL),
            };
            out.push(av * 4 + bv / 16);
            out.push((bv % 16) * 16 + cv / 4);
            out.push((cv % 4) * 64 + dv);
            i = id;
        }
    }
}

/// The key bytes of the pair at index `p` of an object's elements, and an
/// empty slice for a key that is not a string (which a valid object never
/// holds).
fn obj_key(e: &Vec<Variant>, p: usize) -> (r: &[u8])
    requires
        2 * p < e.len(),
{
    match &e[2 * p] {
        Variant::String(s) => s.as_slice(),
        _ => [].as_slice(),
    }
}

/// The key/value pairs of `e` (an object's elements) in ascending `strcmp`
/// order of their keys (`json_cmp_strings()`), by a selection sort that
/// moves each pair as a whole. Keys that are not strings compare as empty,
/// which a valid object never has.
fn sort_object_pairs(e: &Vec<Variant>) -> (r: Vec<Variant>)
    ensures
        r.len() == 2 * (e.len() / 2),
{
    let n = e.len();
    let pairs = n / 2;
    // The order of the pairs, as indices into the pairs of `e`.
    let mut order: Vec<usize> = Vec::new();
    let mut p = 0;
    while p < pairs
        invariant
            p <= pairs,
            pairs == n / 2,
            order.len() == p,
            forall|k: int| 0 <= k < p ==> #[trigger] order[k] < pairs,
        decreases pairs - p,
    {
        order.push(p);
        p = p + 1;
    }
    let mut i = 0;
    while i < pairs
        invariant
            i <= pairs,
            pairs == n / 2,
            n == e.len(),
            order.len() == pairs,
            forall|k: int| 0 <= k < pairs ==> #[trigger] order[k] < pairs,
        decreases pairs - i,
    {
        let mut m = i;
        let mut j = i + 1;
        while j < pairs
            invariant
                i < pairs,
                i <= m < pairs,
                i < j <= pairs,
                pairs == n / 2,
                n == e.len(),
                order.len() == pairs,
                forall|k: int| 0 <= k < pairs ==> #[trigger] order[k] < pairs,
            decreases pairs - j,
        {
            assert(2 * order[j as int] < n) by {
                assert(order[j as int] < pairs);
            }
            assert(2 * order[m as int] < n) by {
                assert(order[m as int] < pairs);
            }
            let kj = obj_key(e, order[j]);
            let km = obj_key(e, order[m]);
            if compare(kj, km) == Ordering::Less {
                m = j;
            }
            j = j + 1;
        }
        let t = order[i];
        order.set(i, order[m]);
        order.set(m, t);
        i = i + 1;
    }
    let mut flat: Vec<Variant> = Vec::new();
    let mut k = 0;
    while k < pairs
        invariant
            k <= pairs,
            pairs == n / 2,
            n == e.len(),
            order.len() == pairs,
            flat.len() == 2 * k,
            forall|q: int| 0 <= q < pairs ==> #[trigger] order[q] < pairs,
        decreases pairs - k,
    {
        let idx = order[k];
        assert(2 * idx + 1 < n) by {
            assert(idx < pairs);
            assert(2 * pairs <= n);
        }
        flat.push(e[2 * idx].clone());
        flat.push(e[2 * idx + 1].clone());
        k = k + 1;
    }
    flat
}

/// Whether the keys of an object's elements `e` are in strictly ascending
/// `strcmp` order, the condition `sd_json_variant_is_sorted()` and the
/// "sorted" flag record. One pair or none is trivially sorted.
fn keys_sorted(e: &Vec<Variant>) -> bool {
    let pairs = e.len() / 2;
    let mut p = 1;
    while p < pairs
        invariant
            1 <= p,
            pairs == e.len() / 2,
        decreases pairs - p,
    {
        assert(2 * p < e.len());
        let prev = obj_key(e, p - 1);
        let cur = obj_key(e, p);
        if compare(prev, cur) != Ordering::Less {
            return false;
        }
        p = p + 1;
    }
    true
}

/// What a value contributes to [`Variant::is_normalized`]: `Bad` for a real
/// that is not an integer (which cannot be normalized), `Leaf` for any
/// other scalar and for an empty container, and `Cont` for a non-empty
/// array or object whose elements must be examined in turn.
enum NClass<'a> {
    Bad,
    Leaf,
    Cont(&'a Vec<Variant>, bool),
}

fn classify_norm(v: &Variant) -> (r: NClass<'_>)
    ensures
        r matches NClass::Cont(e, _) ==> steps(*v) == 2 + steps_from(*e, 0),
{
    match v {
        Variant::Real(d) =>
            if (real_as_i64(*d) as f64) == *d || (real_as_u64(*d) as f64) == *d {
                NClass::Leaf
            } else {
                NClass::Bad
            },
        Variant::Array(e) =>
            if e.len() == 0 {
                NClass::Leaf
            } else {
                NClass::Cont(e, false)
            },
        Variant::Object(e) =>
            if e.len() == 0 {
                NClass::Leaf
            } else {
                NClass::Cont(e, true)
            },
        _ => NClass::Leaf,
    }
}

/// The bytes of a string value, and an empty slice otherwise (a key that a
/// valid object never has).
fn as_key(v: &Variant) -> &[u8] {
    match v {
        Variant::String(s) => s.as_slice(),
        _ => [].as_slice(),
    }
}

/// The pair index in an object's elements `e` whose key equals `key`, if
/// any. Keys of a valid object are unique, so there is at most one.
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_key_full partial
fn find_key(e: &Vec<Variant>, key: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(j) ==> 2 * j + 1 < e.len(),
{
    let pairs = e.len() / 2;
    let mut p = 0;
    while p < pairs
        invariant
            p <= pairs,
            pairs == e.len() / 2,
        decreases pairs - p,
    {
        assert(2 * p < e.len());
        if bytes_eq(obj_key(e, p), key) {
            assert(2 * p + 1 < e.len());
            return Some(p);
        }
        p = p + 1;
    }
    None
}

/// How two values compare at the top: `No` if they already differ, `Yes` if
/// they are equal scalars, `Both` if they are an array or object of the same
/// length whose elements must be compared. This is
/// `sd_json_variant_equal()` for everything but the recursion, with the same
/// cross-type number rules (`sd_json_variant_has_type()`).
enum EqShallow<'a> {
    No,
    Yes,
    Both(&'a Vec<Variant>, &'a Vec<Variant>, bool),
}

fn eq_shallow<'a>(a: &'a Variant, b: &'a Variant) -> (r: EqShallow<'a>)
    ensures
        r matches EqShallow::Both(ea, eb, _) ==> steps(*a) == 2 + steps_from(*ea, 0) && ea.len() == eb.len(),
{
    let ta = a.vtype();
    if !b.has_type(ta) {
        return EqShallow::No;
    }
    match a {
        Variant::String(sa) =>
            match b.string() {
                Some(sb) =>
                    if bytes_eq(sa.as_slice(), sb) {
                        EqShallow::Yes
                    } else {
                        EqShallow::No
                    },
                None => EqShallow::No,
            },
        Variant::Integer(_) =>
            if a.integer() == b.integer() {
                EqShallow::Yes
            } else {
                EqShallow::No
            },
        Variant::Unsigned(_) =>
            if a.unsigned() == b.unsigned() {
                EqShallow::Yes
            } else {
                EqShallow::No
            },
        Variant::Real(_) =>
            if a.real() == b.real() {
                EqShallow::Yes
            } else {
                EqShallow::No
            },
        Variant::Boolean(_) =>
            if a.boolean() == b.boolean() {
                EqShallow::Yes
            } else {
                EqShallow::No
            },
        Variant::Null => EqShallow::Yes,
        Variant::Array(ea) =>
            match b {
                Variant::Array(eb) =>
                    if ea.len() == eb.len() {
                        EqShallow::Both(ea, eb, false)
                    } else {
                        EqShallow::No
                    },
                _ => EqShallow::No,
            },
        Variant::Object(ea) =>
            match b {
                Variant::Object(eb) =>
                    if ea.len() == eb.len() {
                        EqShallow::Both(ea, eb, true)
                    } else {
                        EqShallow::No
                    },
                _ => EqShallow::No,
            },
    }
}

/// A level of the two-tree comparison of [`Variant::equal`]: the elements of
/// a matching array or object pair, and the next element of the left one to
/// line up with the right.
struct EqFrame<'a> {
    ea: &'a Vec<Variant>,
    eb: &'a Vec<Variant>,
    object: bool,
    next: usize,
}

/// The comparisons still to make: as in the formatter, one for the left
/// value of each open frame from the next element on.
spec fn eq_steps_left(stack: Seq<EqFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else {
        eq_steps_left(stack.drop_last()) + 1 + steps_from(*stack.last().ea, stack.last().next as int)
    }
}

/// The elements of a non-empty array or object, and `None` for anything
/// else (a scalar or an empty container, both of depth 0).
fn child_elements(v: &Variant) -> (r: Option<&Vec<Variant>>)
    ensures
        r matches Some(e) ==> steps(*v) == 2 + steps_from(*e, 0),
{
    match v {
        Variant::Array(e) =>
            if e.len() == 0 {
                None
            } else {
                Some(e)
            },
        Variant::Object(e) =>
            if e.len() == 0 {
                None
            } else {
                Some(e)
            },
        _ => None,
    }
}

/// `json_variant_depth(v) >= DEPTH_MAX`: whether some array or object in `v`
/// is nested `DEPTH_MAX` levels deep. The nesting level of the container
/// on top of the stack is the stack's length, as in the formatter, so a
/// child reached from it sits one level deeper. An explicit stack keeps a
/// deep value off the call stack.
// port: src/libsystemd/sd-json/sd-json.c json_variant_depth tested=json_differential
fn too_deep(v: &Variant) -> (r: bool) {
    let mut stack: Vec<Open> = Vec::new();
    match child_elements(v) {
        None => return false,
        Some(e) => {
            if 1 >= DEPTH_MAX {
                return true;
            }
            stack.push(Open { elements: e, object: false, next: 0 });
        },
    }
    loop
        invariant
            stack.len() < DEPTH_MAX,
        decreases steps_left(stack@),
    {
        let ghost before = stack@;
        let mut top = match stack.pop() {
            Some(top) => top,
            None => return false,
        };
        assert(stack@ =~= before.drop_last());
        assert(top == before.last());
        if top.next >= top.elements.len() {
            proof {
                assert(steps_from(*top.elements, top.next as int) == 0);
                assert(steps_left(before) == steps_left(stack@) + 1 + steps_from(*top.elements, top.next as int));
            }
            continue;
        }
        let element = &top.elements[top.next];
        top.next += 1;
        let ghost around = stack@;
        stack.push(top);
        let ghost here = stack@;
        proof {
            assert(here.drop_last() =~= around);
            assert(here.last() == top);
            assert(steps_left(before) == steps_left(around) + 1 + steps_from(*top.elements, top.next - 1));
            assert(steps_left(here) == steps_left(around) + 1 + steps_from(*top.elements, top.next as int));
            assert(steps_left(here) + steps(*element) == steps_left(before));
            assert(steps(*element) >= 1);
        }
        match child_elements(element) {
            None => {},
            Some(e2) => {
                // This child sits one level below the container now on top.
                if stack.len() + 1 >= DEPTH_MAX {
                    return true;
                }
                stack.push(Open { elements: e2, object: false, next: 0 });
                proof {
                    assert(stack@.drop_last() =~= here);
                    assert(stack@.last() == Open { elements: e2, object: false, next: 0 });
                    assert(steps_left(stack@) == steps_left(here) + 1 + steps_from(*e2, 0));
                }
            },
        }
    }
}

impl Variant {
    /// `sd_json_variant_equal()`: whether two values are equal, comparing
    /// numbers across the integer/unsigned/real types where the value
    /// survives (`sd_json_variant_has_type()`), arrays element by element,
    /// and objects by matching each key of the left against the right
    /// regardless of order. An explicit stack keeps the two-tree walk off
    /// the call stack.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_equal tested=json_differential
    pub fn equal(&self, other: &Variant) -> (r: bool) {
        let mut stack: Vec<EqFrame> = Vec::new();
        match eq_shallow(self, other) {
            EqShallow::No => return false,
            EqShallow::Yes => return true,
            EqShallow::Both(ea, eb, object) => {
                stack.push(EqFrame { ea, eb, object, next: 0 });
            },
        }
        loop
            invariant
                forall|k: int| 0 <= k < stack.len() ==> (#[trigger] stack[k]).ea.len() == stack[k].eb.len(),
            decreases eq_steps_left(stack@),
        {
            let ghost before = stack@;
            let mut top = match stack.pop() {
                Some(top) => top,
                None => return true,
            };
            assert(stack@ =~= before.drop_last());
            assert(top == before.last());
            assert(top.ea.len() == top.eb.len());
            if top.next >= top.ea.len() {
                proof {
                    assert(steps_from(*top.ea, top.next as int) == 0);
                    assert(eq_steps_left(before) == eq_steps_left(stack@) + 1 + steps_from(*top.ea, top.next as int));
                }
                continue;
            }
            if top.object && top.ea.len() - top.next < 2 {
                proof {
                    assert(eq_steps_left(before) == eq_steps_left(stack@) + 1 + steps_from(*top.ea, top.next as int));
                }
                continue;
            }
            let ghost prev_next = top.next;
            let ca: &Variant;
            let cb: &Variant;
            if top.object {
                let key = as_key(&top.ea[top.next]);
                let j = match find_key(top.eb, key) {
                    Some(j) => j,
                    None => return false,
                };
                ca = &top.ea[top.next + 1];
                cb = &top.eb[2 * j + 1];
                top.next = top.next + 2;
            } else {
                ca = &top.ea[top.next];
                cb = &top.eb[top.next];
                top.next = top.next + 1;
            }
            let ghost around = stack@;
            stack.push(top);
            let ghost here = stack@;
            proof {
                assert(here.drop_last() =~= around);
                assert(here.last() == top);
                assert(eq_steps_left(before) == eq_steps_left(around) + 1 + steps_from(*top.ea, prev_next as int));
                assert(eq_steps_left(here) == eq_steps_left(around) + 1 + steps_from(*top.ea, top.next as int));
                // The steps consumed from this frame bound the decrease.
                assert(steps(*ca) >= 1);
                if top.object {
                    assert(steps_from(*top.ea, prev_next as int) == steps(top.ea[prev_next as int]) + steps(
                        top.ea[prev_next as int + 1],
                    ) + steps_from(*top.ea, top.next as int));
                    assert(ca == top.ea[prev_next as int + 1]);
                    assert(steps(top.ea[prev_next as int]) >= 1);
                } else {
                    assert(steps_from(*top.ea, prev_next as int) == steps(top.ea[prev_next as int]) + steps_from(
                        *top.ea,
                        top.next as int,
                    ));
                    assert(ca == top.ea[prev_next as int]);
                }
            }
            match eq_shallow(ca, cb) {
                EqShallow::No => return false,
                EqShallow::Yes => {},
                EqShallow::Both(ea2, eb2, object2) => {
                    stack.push(EqFrame { ea: ea2, eb: eb2, object: object2, next: 0 });
                    proof {
                        assert(stack@.drop_last() =~= here);
                        assert(stack@.last() == EqFrame { ea: ea2, eb: eb2, object: object2, next: 0 });
                        assert(eq_steps_left(stack@) == eq_steps_left(here) + 1 + steps_from(*ea2, 0));
                    }
                },
            }
        }
    }

    /// `sd_json_variant_find()`: the first element of an array that equals
    /// `needle`, or `None`. A value that is not an array has no element to
    /// find.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_find tested=json_differential
    pub fn find(&self, needle: &Variant) -> (r: Option<&Variant>) {
        match self {
            Variant::Array(e) => {
                let n = e.len();
                let mut i = 0;
                while i < n
                    invariant
                        i <= n,
                        n == e.len(),
                    decreases n - i,
                {
                    if e[i].equal(needle) {
                        return Some(&e[i]);
                    }
                    i += 1;
                }
                None
            },
            _ => None,
        }
    }

    /// `sd_json_variant_new_array()`: an array of the given elements. Each
    /// is refused with `ELNRNG` if it is nested `DEPTH_MAX` deep, so the new
    /// array stays within the limit; an empty list makes an empty array.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_array partial
    // port: src/libsystemd/sd-json/sd-json.c json_variant_array_put_element partial
    pub fn new_array(elements: Vec<Variant>) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v == Variant::Array(elements),
                Err(e) => e == ELNRNG,
            },
    {
        let mut i = 0;
        while i < elements.len()
            invariant
                i <= elements.len(),
            decreases elements.len() - i,
        {
            if too_deep(&elements[i]) {
                return Err(ELNRNG);
            }
            i += 1;
        }
        Ok(Variant::Array(elements))
    }

    /// `sd_json_variant_is_normalized()`: whether every object anywhere in
    /// the value has strictly ascending keys and no real that is not an
    /// integer appears (upstream cannot normalize such a real). A scalar or
    /// an empty container is normalized. Done with an explicit stack, as the
    /// formatter is, so a deep value costs memory and not call depth.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_normalized tested=json_differential
    pub fn is_normalized(&self) -> (r: bool) {
        let mut stack: Vec<Open> = Vec::new();
        match classify_norm(self) {
            NClass::Bad => return false,
            NClass::Leaf => return true,
            NClass::Cont(e, object) => {
                if object && !keys_sorted(e) {
                    return false;
                }
                stack.push(Open { elements: e, object, next: 0 });
            },
        }
        loop
            decreases steps_left(stack@),
        {
            let ghost before = stack@;
            let mut top = match stack.pop() {
                Some(top) => top,
                None => return true,
            };
            assert(stack@ =~= before.drop_last());
            assert(top == before.last());
            if top.next >= top.elements.len() {
                proof {
                    assert(steps_from(*top.elements, top.next as int) == 0);
                    assert(steps_left(before) == steps_left(stack@) + 1 + steps_from(*top.elements, top.next as int));
                }
                continue;
            }
            let element = &top.elements[top.next];
            top.next += 1;
            let ghost around = stack@;
            stack.push(top);
            let ghost here = stack@;
            proof {
                assert(here.drop_last() =~= around);
                assert(here.last() == top);
                assert(steps_left(before) == steps_left(around) + 1 + steps_from(*top.elements, top.next - 1));
                assert(steps_left(here) == steps_left(around) + 1 + steps_from(*top.elements, top.next as int));
                assert(steps_left(here) + steps(*element) == steps_left(before));
                assert(steps(*element) >= 1);
            }
            match classify_norm(element) {
                NClass::Bad => return false,
                NClass::Leaf => {},
                NClass::Cont(e2, object2) => {
                    if object2 && !keys_sorted(e2) {
                        return false;
                    }
                    stack.push(Open { elements: e2, object: object2, next: 0 });
                    proof {
                        assert(stack@.drop_last() =~= here);
                        assert(stack@.last() == Open { elements: e2, object: object2, next: 0 });
                        assert(steps_left(stack@) == steps_left(here) + 1 + steps_from(*e2, 0));
                    }
                },
            }
        }
    }

    /// `sd_json_variant_sort()`: an object with its key/value pairs put in
    /// ascending key order. The value is returned together with the status
    /// upstream returns: 0 if it was already sorted (so nothing moved), 1 if
    /// it was reordered. A value that is not an object is already "sorted"
    /// and comes back with 0. `EMEDIUMTYPE` is upstream's code for a
    /// non-object, which this never reaches since such a value is sorted;
    /// `new_object()` may still answer `EINVAL` or `ENOTUNIQ` when rebuilding.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_sort tested=json_differential
    // port: src/libsystemd/sd-json/sd-json.c json_cmp_strings tested=json_differential
    pub fn sort(self) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => (code == 0 || code == 1) && (code == 1 ==> v is Object),
                Err(e) => e == EMEDIUMTYPE || e == EINVAL || e == ENOTUNIQ,
            },
    {
        if self.is_sorted() {
            return Ok((0, self));
        }
        match self {
            Variant::Object(e) => {
                let flat = sort_object_pairs(&e);
                match Variant::new_object(flat) {
                    Ok(v) => Ok((1, v)),
                    Err(e) => Err(e),
                }
            },
            // Unreachable: a non-object is already sorted above.
            _ => Err(EMEDIUMTYPE),
        }
    }
}

/// Whether any byte string in `l` equals `key`, matching `strv_contains()`
/// over C strings (none of which hold a NUL, as the keys of a valid object
/// and the names to remove never do).
fn strv_contains(l: &[Vec<u8>], key: &[u8]) -> (r: bool) {
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
        decreases l.len() - i,
    {
        if bytes_eq(l[i].as_slice(), key) {
            return true;
        }
        i += 1;
    }
    false
}

/// The tail of [`Variant::set_field`]: a new object made of the kept pairs
/// `keep` with `field` and `value` appended as the last pair. `field` is
/// turned into a string (which may fail, as `sd_json_variant_new_string()`
/// does), and [`Variant::new_object`] rebuilds the object, so the result is
/// an object whenever the keys are unique, which they are once the old
/// `field` pair is gone.
fn set_field_finish(keep: Vec<Variant>, field: &[u8], value: Variant) -> (r: Result<(i32, Variant), i32>)
    ensures
        match r {
            Ok((code, v)) => code == 1 && v is Object,
            Err(_) => true,
        },
{
    let mut arr = keep;
    let fv = match Variant::new_string(to_vec(field)) {
        Ok(fv) => fv,
        Err(e) => return Err(e),
    };
    arr.push(fv);
    arr.push(value);
    match Variant::new_object(arr) {
        Ok(v) => Ok((1, v)),
        Err(e) => Err(e),
    }
}

impl Variant {
    /// `sd_json_variant_set_field()`: a new object like this one but with
    /// `field` set to `value`. A blank object (null or empty) becomes the
    /// single pair; an existing `field` is dropped from its place and the
    /// new pair appended at the end (upstream's order); a value that is not
    /// an object gives `EINVAL`, as does a non-string key. The upstream
    /// return of 1 is handed back with the new value. `value` is given
    /// already built, since the owned model holds whole values.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field tested=json_differential
    pub fn set_field(self, field: &[u8], value: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        if self.is_null() {
            return set_field_finish(Vec::new(), field, value);
        }
        match self {
            Variant::Object(e) => {
                if e.len() == 0 {
                    return set_field_finish(Vec::new(), field, value);
                }
                let mut keep: Vec<Variant> = Vec::new();
                let pairs = e.len() / 2;
                let mut p = 0;
                while p < pairs
                    invariant
                        p <= pairs,
                        pairs == e.len() / 2,
                    decreases pairs - p,
                {
                    assert(2 * p + 1 < e.len());
                    let is_str = matches!(&e[2 * p], Variant::String(_));
                    if !is_str {
                        return Err(EINVAL);
                    }
                    let km = as_key(&e[2 * p]);
                    if !bytes_eq(km, field) {
                        keep.push(e[2 * p].clone());
                        keep.push(e[2 * p + 1].clone());
                    }
                    p += 1;
                }
                set_field_finish(keep, field, value)
            },
            _ => Err(EINVAL),
        }
    }

    /// `sd_json_variant_set_field_string()`: [`set_field`](Self::set_field)
    /// with `value` the string `s`, which must be valid UTF-8 as
    /// `sd_json_variant_new_string()` requires.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_string tested=json_differential
    pub fn set_field_string(self, field: &[u8], s: &[u8]) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        let m = match Variant::new_string(to_vec(s)) {
            Ok(m) => m,
            Err(e) => return Err(e),
        };
        self.set_field(field, m)
    }

    /// `sd_json_variant_set_field_integer()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_integer tested=json_differential
    pub fn set_field_integer(self, field: &[u8], value: i64) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        self.set_field(field, Variant::new_integer(value))
    }

    /// `sd_json_variant_set_field_unsigned()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_unsigned tested=json_differential
    pub fn set_field_unsigned(self, field: &[u8], value: u64) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        self.set_field(field, Variant::new_unsigned(value))
    }

    /// `sd_json_variant_set_field_boolean()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_boolean tested=json_differential
    pub fn set_field_boolean(self, field: &[u8], b: bool) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        self.set_field(field, Variant::new_boolean(b))
    }

    /// `sd_json_variant_set_field_strv()`: [`set_field`](Self::set_field)
    /// with `value` an array of the strings `l`, each valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_strv tested=json_differential
    pub fn set_field_strv(self, field: &[u8], l: &[Vec<u8>]) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        let m = match Variant::new_array_strv(l) {
            Ok(m) => m,
            Err(e) => return Err(e),
        };
        self.set_field(field, m)
    }

    /// `sd_json_variant_set_field_id128()`: the field set to the ID as 32
    /// hex digits (`sd_json_variant_new_id128()` builds the same string that
    /// `SD_ID128_TO_STRING` does for the C wrapper).
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_id128 tested=json_differential
    pub fn set_field_id128(self, field: &[u8], id: &[u8; 16]) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        self.set_field(field, Variant::new_id128(id))
    }

    /// `sd_json_variant_set_field_uuid()`: the field set to the ID as a
    /// 36-character UUID string.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_field_uuid tested=json_differential
    pub fn set_field_uuid(self, field: &[u8], id: &[u8; 16]) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        self.set_field(field, Variant::new_uuid(id))
    }

    /// `sd_json_variant_set_fieldb()`: the builder form. The owned model is
    /// given the built `value` directly (the C vararg builder,
    /// `sd_json_buildv()`, is a separate layer; the oracle builds the value
    /// with `SD_JSON_BUILD_VARIANT`), so this is [`set_field`](Self::set_field).
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_set_fieldb tested=json_differential
    pub fn set_fieldb(self, field: &[u8], value: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 1 && v is Object,
                Err(_) => true,
            },
    {
        self.set_field(field, value)
    }

    /// `sd_json_variant_merge_object()`: a new object with the pairs of `m`
    /// merged into this one, `m` winning on a shared key. A blank object on
    /// either side is handled as upstream does: an empty `m` leaves this
    /// value unchanged (status 0); an empty `this` yields `m` (status 1).
    /// A non-object that is not blank gives `EINVAL`. The pairs of this
    /// value whose key also appears in `m` are dropped, the rest kept in
    /// order, then all of `m`'s pairs appended.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_merge_object tested=json_differential
    pub fn merge_object(self, m: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, _)) => code == 0 || code == 1,
                Err(_) => true,
            },
    {
        let v_blank = self.is_blank_object();
        let m_blank = m.is_blank_object();
        if !v_blank && !self.is_object() {
            return Err(EINVAL);
        }
        if !m_blank && !m.is_object() {
            return Err(EINVAL);
        }
        if m_blank {
            return Ok((0, self));
        }
        if v_blank {
            return Ok((1, m));
        }
        let ev = match self {
            Variant::Object(e) => e,
            _ => return Err(EINVAL),
        };
        let em = match m {
            Variant::Object(e) => e,
            _ => return Err(EINVAL),
        };
        let mut out: Vec<Variant> = Vec::new();
        let pairs = ev.len() / 2;
        let mut i = 0;
        while i < pairs
            invariant
                i <= pairs,
                pairs == ev.len() / 2,
            decreases pairs - i,
        {
            assert(2 * i + 1 < ev.len());
            let is_str = matches!(&ev[2 * i], Variant::String(_));
            if !is_str {
                return Err(EINVAL);
            }
            let key = as_key(&ev[2 * i]);
            if find_key(&em, key).is_none() {
                out.push(ev[2 * i].clone());
                out.push(ev[2 * i + 1].clone());
            }
            i += 1;
        }
        let mut j = 0;
        while j < em.len()
            invariant
                j <= em.len(),
            decreases em.len() - j,
        {
            out.push(em[j].clone());
            j += 1;
        }
        match Variant::new_object(out) {
            Ok(v) => Ok((1, v)),
            Err(e) => Err(e),
        }
    }

    /// `sd_json_variant_merge_objectb()`: the builder form of
    /// [`merge_object`](Self::merge_object), given the built object directly.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_merge_objectb tested=json_differential
    pub fn merge_objectb(self, m: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, _)) => code == 0 || code == 1,
                Err(_) => true,
            },
    {
        self.merge_object(m)
    }

    /// `sd_json_variant_append_array()`: a new array with `element` added at
    /// the end. A null or empty array becomes the single-element array; an
    /// existing array keeps its elements; a value that is neither null nor
    /// an array gives `EINVAL`; an `element` nested `DEPTH_MAX` deep gives
    /// `ELNRNG`. The upstream status is 0.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_append_array tested=json_differential
    pub fn append_array(self, element: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 0 && v is Array,
                Err(e) => e == EINVAL || e == ELNRNG,
            },
    {
        let blank = self.is_null() || (self.is_array() && self.elements() == 0);
        if !blank && !self.is_array() {
            return Err(EINVAL);
        }
        // A blank value contributes no elements; an array its own, copied.
        let mut out: Vec<Variant> = Vec::new();
        if !blank {
            let ev = match self {
                Variant::Array(e) => e,
                _ => return Err(EINVAL),
            };
            let mut i = 0;
            while i < ev.len()
                invariant
                    i <= ev.len(),
                decreases ev.len() - i,
            {
                out.push(ev[i].clone());
                i += 1;
            }
        }
        out.push(element);
        match Variant::new_array(out) {
            Ok(v) => Ok((0, v)),
            Err(e) => Err(e),
        }
    }

    /// `sd_json_variant_append_array_nodup()`: like
    /// [`append_array`](Self::append_array), but if an element equal to
    /// `element` is already in the array this value is returned unchanged
    /// (status 0, as `sd_json_variant_find()` short-circuits).
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_append_array_nodup tested=json_differential
    pub fn append_array_nodup(self, element: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, _)) => code == 0,
                Err(e) => e == EINVAL || e == ELNRNG,
            },
    {
        if self.find(&element).is_some() {
            return Ok((0, self));
        }
        self.append_array(element)
    }

    /// `sd_json_variant_append_arrayb()`: the builder form of
    /// [`append_array`](Self::append_array), given the built element.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_append_arrayb tested=json_differential
    pub fn append_arrayb(self, element: Variant) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok((code, v)) => code == 0 && v is Array,
                Err(e) => e == EINVAL || e == ELNRNG,
            },
    {
        self.append_array(element)
    }

    /// `sd_json_variant_filter()`: a new object with every pair whose key is
    /// in `to_remove` dropped. A blank object, a `to_remove` with nothing
    /// in it, or no key matching leaves the value unchanged with status 0;
    /// a non-object gives `EINVAL`; otherwise the status is the number of
    /// pairs removed. A non-string key gives `EINVAL`, as upstream's
    /// `has_type` check does.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_filter tested=json_differential
    pub fn filter(self, to_remove: &[Vec<u8>]) -> (r: Result<(i32, Variant), i32>)
        ensures
            match r {
                Ok(_) => true,
                Err(e) => e == EINVAL || e == ENOTUNIQ,
            },
    {
        if self.is_blank_object() {
            return Ok((0, self));
        }
        if !self.is_object() {
            return Err(EINVAL);
        }
        if to_remove.len() == 0 {
            return Ok((0, self));
        }
        let ev = match self {
            Variant::Object(e) => e,
            _ => return Err(EINVAL),
        };
        let mut kept: Vec<Variant> = Vec::new();
        let mut removed: usize = 0;
        let pairs = ev.len() / 2;
        let mut i = 0;
        while i < pairs
            invariant
                i <= pairs,
                pairs == ev.len() / 2,
                removed <= i,
            decreases pairs - i,
        {
            assert(2 * i + 1 < ev.len());
            let is_str = matches!(&ev[2 * i], Variant::String(_));
            if !is_str {
                return Err(EINVAL);
            }
            let key = as_key(&ev[2 * i]);
            if strv_contains(to_remove, key) {
                removed = removed + 1;
            } else {
                kept.push(ev[2 * i].clone());
                kept.push(ev[2 * i + 1].clone());
            }
            i += 1;
        }
        if removed == 0 {
            return Ok((0, Variant::Object(ev)));
        }
        let n: i32 = removed as i32;
        match Variant::new_object(kept) {
            Ok(v) => Ok((n, v)),
            Err(e) => Err(e),
        }
    }
}

/// `SIZE_MAX`: the "suppress everything" sentinel of the builder's stack.
pub const SIZE_MAX: usize = usize::MAX;

/// What a builder stack frame expects next, following the `JsonStack`
/// `expect` field of `sd_json_buildv()`.
const EXPECT_TOPLEVEL: u8 = 0;

const EXPECT_ARRAY_ELEMENT: u8 = 1;

const EXPECT_OBJECT_KEY: u8 = 2;

const EXPECT_OBJECT_VALUE: u8 = 3;

const EXPECT_END: u8 = 4;

/// One command of the build program handed to [`build`]. These are the
/// `SD_JSON_BUILD_*` commands of `sd-json.h`, read from the `va_list` by
/// `sd_json_buildv()` in upstream; here the whole program is a typed list,
/// so no `va_list` is walked. A coherent subset of the vocabulary is
/// modelled (issue #310, size M); the ones left out
/// (`SD_JSON_BUILD_VARIANT_ARRAY`, `SD_JSON_BUILD_CALLBACK`, and the
/// internal `_JSON_BUILD_*` extensions) are not here yet.
///
/// Where a payload is `Option`, `None` is the NULL pointer the C macro
/// would pass: a NULL string or literal becomes a null value, a NULL key
/// a null variant that [`Variant::new_object`] then rejects, exactly as
/// `sd_json_variant_new_string(NULL)` does.
#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq)]
pub enum BuildCmd {
    /// `SD_JSON_BUILD_LITERAL`: the text is parsed; `None` is a null value.
    Literal(Option<Vec<u8>>),
    /// `SD_JSON_BUILD_STRING`; `None` is `sd_json_variant_new_string(NULL)`.
    String(Option<Vec<u8>>),
    /// `SD_JSON_BUILD_INTEGER`.
    Integer(i64),
    /// `SD_JSON_BUILD_UNSIGNED`.
    Unsigned(u64),
    /// `SD_JSON_BUILD_REAL`.
    Real(f64),
    /// `SD_JSON_BUILD_BOOLEAN`.
    Boolean(bool),
    /// `SD_JSON_BUILD_NULL`.
    Null,
    /// `SD_JSON_BUILD_VARIANT`: an already-built value; `None` is null.
    Variant(Option<Variant>),
    /// `SD_JSON_BUILD_ARRAY_BEGIN`.
    ArrayBegin,
    /// `SD_JSON_BUILD_ARRAY_END`.
    ArrayEnd,
    /// `SD_JSON_BUILD_OBJECT_BEGIN`.
    ObjectBegin,
    /// `SD_JSON_BUILD_OBJECT_END`.
    ObjectEnd,
    /// `SD_JSON_BUILD_PAIR`: an object key, the value follows.
    Pair(Option<Vec<u8>>),
    /// `SD_JSON_BUILD_PAIR_CONDITION`: the key and its value are both
    /// suppressed when the flag is false.
    PairCondition(bool, Option<Vec<u8>>),
    /// `SD_JSON_BUILD_STRV`: an array of strings.
    Strv(Vec<Vec<u8>>),
    /// `SD_JSON_BUILD_BASE64`.
    Base64(Vec<u8>),
    /// `SD_JSON_BUILD_BASE32HEX`.
    Base32hex(Vec<u8>),
    /// `SD_JSON_BUILD_HEX`.
    Hex(Vec<u8>),
    /// `SD_JSON_BUILD_OCTESCAPE`.
    Octescape(Vec<u8>),
    /// `SD_JSON_BUILD_BYTE_ARRAY`: an array of unsigned bytes.
    ByteArray(Vec<u8>),
    /// `SD_JSON_BUILD_ID128`.
    Id128([u8; 16]),
    /// `SD_JSON_BUILD_UUID`.
    Uuid([u8; 16]),
}

/// One level of the builder's stack: what it expects next, the elements
/// gathered so far, and how many still-to-come items to drop
/// (`current->n_suppress`, with [`SIZE_MAX`] meaning all of them).
struct BuildFrame {
    expect: u8,
    elements: Vec<Variant>,
    n_suppress: usize,
}

/// The transition of a frame's `expect` once a value has been placed in
/// it: at the top level nothing more is read, in an object a value is
/// followed by the next key, and in an array by the next element.
fn build_advance(expect: u8) -> (r: u8) {
    if expect == EXPECT_TOPLEVEL {
        EXPECT_END
    } else if expect == EXPECT_OBJECT_VALUE {
        EXPECT_OBJECT_KEY
    } else {
        expect
    }
}

/// The common tail of each command (`sd_json_buildv()`'s loop bottom): a
/// generated value `add` is placed in the current frame when it is not
/// suppressing, and the suppress counter is lowered by the `n_subtract`
/// items the command stands for (saturating, and left alone at
/// [`SIZE_MAX`]).
fn build_finish_item(current: BuildFrame, add: Option<Variant>, n_subtract: usize) -> (r: BuildFrame) {
    let mut current = current;
    if current.n_suppress == 0 {
        if let Some(v) = add {
            current.elements.push(v);
        }
    }
    if current.n_suppress != SIZE_MAX {
        if current.n_suppress <= n_subtract {
            current.n_suppress = 0;
        } else {
            current.n_suppress = current.n_suppress - n_subtract;
        }
    }
    current
}

/// Whether `expect` is a place a value may be put: the top level, an
/// object value, or an array element.
fn build_is_value_slot(expect: u8) -> (r: bool) {
    expect == EXPECT_TOPLEVEL || expect == EXPECT_OBJECT_VALUE || expect == EXPECT_ARRAY_ELEMENT
}

impl Variant {
    /// `sd_json_build()` / `sd_json_buildv()`: interpret a build program
    /// into a value. Upstream reads a `va_list` of `SD_JSON_BUILD_*`
    /// commands; here the program is the typed list `commands`, walked once
    /// from the front. A stack of [`Frame`]s mirrors `JsonStack`: a value
    /// command, a literal, a variant, a string, an array or an object is
    /// placed in the current frame; `ARRAY_BEGIN`/`OBJECT_BEGIN` push a
    /// frame and the matching `END` pops it and folds it into its parent
    /// with [`Variant::new_array`] / [`Variant::new_object`];
    /// `PAIR`/`PAIR_CONDITION` place a key, and a false condition suppresses
    /// the key and the value that follows. Reading stops once a top-level
    /// value is complete (the frame's `expect` reaches `END`), so any
    /// trailing commands are ignored, as upstream ignores the rest of the
    /// `va_list`. The errors are those of the constructors and the parser
    /// it calls (`EINVAL` for a command in the wrong place, `EUCLEAN`,
    /// `ENOTUNIQ`, `ELNRNG`, `ENODATA`, ...).
    ///
    /// A program that runs out before a top-level value is complete is
    /// undefined in upstream (it would read past the `va_list`); here it is
    /// `EINVAL`. Callers build complete programs.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_buildv partial
    // port: src/libsystemd/sd-json/sd-json.c sd_json_build partial
    pub fn build(commands: &[BuildCmd]) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(_) => true,
                Err(e) => e == EINVAL || e == EUCLEAN || e == ENOTUNIQ || e == ELNRNG || e == ENODATA,
            },
    {
        let mut stack: Vec<BuildFrame> = Vec::new();
        stack.push(BuildFrame { expect: EXPECT_TOPLEVEL, elements: Vec::new(), n_suppress: 0 });
        let mut pos: usize = 0;
        loop
            invariant
                stack.len() >= 1,
                pos <= commands.len(),
            decreases commands.len() - pos,
        {
            let top_expect = stack[stack.len() - 1].expect;
            if top_expect == EXPECT_END {
                let mut top = match stack.pop() {
                    Some(t) => t,
                    None => return Err(EINVAL),
                };
                return match top.elements.pop() {
                    Some(v) => Ok(v),
                    None => Err(EINVAL),
                };
            }
            if pos >= commands.len() {
                return Err(EINVAL);
            }
            let cmd = commands[pos].clone();
            pos = pos + 1;
            match cmd {
                BuildCmd::Integer(j) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_integer(j))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Unsigned(u) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_unsigned(u))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Real(d) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_real(d))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Boolean(b) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_boolean(b))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Null => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_null())
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::String(opt) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        match opt {
                            Some(bytes) => match Variant::new_string(bytes) {
                                Ok(v) => Some(v),
                                Err(e) => return Err(e),
                            },
                            None => Some(Variant::new_null()),
                        }
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Literal(opt) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    // The parse runs whether or not the item is suppressed:
                    // upstream raises its errors even inside a suppressed
                    // property.
                    let add = match opt {
                        Some(text) => match parse(text.as_slice(), 0).result {
                            Ok(v) => Some(v),
                            Err(e) => return Err(e),
                        },
                        None => Some(Variant::new_null()),
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Variant(opt) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    // The value is already built, so suppression only keeps
                    // it from being placed (`finish_item`).
                    let add = match opt {
                        Some(v) => Some(v),
                        None => Some(Variant::new_null()),
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Strv(list) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        match Variant::new_array_strv(list.as_slice()) {
                            Ok(v) => Some(v),
                            Err(e) => return Err(e),
                        }
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Base64(bytes) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_base64(bytes.as_slice()))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Base32hex(bytes) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_base32hex(bytes.as_slice()))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Hex(bytes) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_hex(bytes.as_slice()))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Octescape(bytes) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_octescape(bytes.as_slice()))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::ByteArray(bytes) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_array_bytes(bytes.as_slice()))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Id128(id) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_id128(&id))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::Uuid(id) => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        Some(Variant::new_uuid(&id))
                    } else {
                        None
                    };
                    current.expect = build_advance(current.expect);
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::ArrayBegin => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let parent_suppress = current.n_suppress;
                    current.expect = build_advance(current.expect);
                    stack.push(current);
                    let child_suppress = if parent_suppress != 0 {
                        SIZE_MAX
                    } else {
                        0
                    };
                    stack.push(BuildFrame { expect: EXPECT_ARRAY_ELEMENT, elements: Vec::new(), n_suppress: child_suppress });
                },
                BuildCmd::ObjectBegin => {
                    if !build_is_value_slot(top_expect) {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let parent_suppress = current.n_suppress;
                    current.expect = build_advance(current.expect);
                    stack.push(current);
                    let child_suppress = if parent_suppress != 0 {
                        SIZE_MAX
                    } else {
                        0
                    };
                    stack.push(BuildFrame { expect: EXPECT_OBJECT_KEY, elements: Vec::new(), n_suppress: child_suppress });
                },
                BuildCmd::ArrayEnd => {
                    if top_expect != EXPECT_ARRAY_ELEMENT {
                        return Err(EINVAL);
                    }
                    let child = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if child.n_suppress == 0 {
                        match Variant::new_array(child.elements) {
                            Ok(v) => Some(v),
                            Err(e) => return Err(e),
                        }
                    } else {
                        None
                    };
                    let parent = match stack.pop() {
                        Some(p) => p,
                        None => return Err(EINVAL),
                    };
                    let parent = build_finish_item(parent, add, 1);
                    stack.push(parent);
                },
                BuildCmd::ObjectEnd => {
                    if top_expect != EXPECT_OBJECT_KEY {
                        return Err(EINVAL);
                    }
                    let child = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if child.n_suppress == 0 {
                        match Variant::new_object(child.elements) {
                            Ok(v) => Some(v),
                            Err(e) => return Err(e),
                        }
                    } else {
                        None
                    };
                    let parent = match stack.pop() {
                        Some(p) => p,
                        None => return Err(EINVAL),
                    };
                    let parent = build_finish_item(parent, add, 1);
                    stack.push(parent);
                },
                BuildCmd::Pair(opt) => {
                    if top_expect != EXPECT_OBJECT_KEY {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if current.n_suppress == 0 {
                        match opt {
                            Some(name) => match Variant::new_string(name) {
                                Ok(v) => Some(v),
                                Err(e) => return Err(e),
                            },
                            None => Some(Variant::new_null()),
                        }
                    } else {
                        None
                    };
                    current.expect = EXPECT_OBJECT_VALUE;
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
                BuildCmd::PairCondition(b, opt) => {
                    if top_expect != EXPECT_OBJECT_KEY {
                        return Err(EINVAL);
                    }
                    let mut current = match stack.pop() {
                        Some(c) => c,
                        None => return Err(EINVAL),
                    };
                    let add = if b && current.n_suppress == 0 {
                        match opt {
                            Some(name) => match Variant::new_string(name) {
                                Ok(v) => Some(v),
                                Err(e) => return Err(e),
                            },
                            None => Some(Variant::new_null()),
                        }
                    } else {
                        None
                    };
                    if !b && current.n_suppress != SIZE_MAX {
                        if current.n_suppress <= SIZE_MAX - 2 {
                            current.n_suppress = current.n_suppress + 2;
                        } else {
                            current.n_suppress = SIZE_MAX;
                        }
                    }
                    current.expect = EXPECT_OBJECT_VALUE;
                    let current = build_finish_item(current, add, 1);
                    stack.push(current);
                },
            }
        }
    }
}

// --- sd_json_dispatch: a table of fields applied to an object ---
//
// `sd_json_dispatch()` walks an object's fields, matches each against a
// table of `(name, type, callback, flags)` entries and runs the matching
// callback to extract a typed value. Upstream writes each value through a
// `void *userdata` at a byte offset; here the extraction is modelled as a
// typed sink ([`Slot`] per table entry), with no pointer and no offset.
// `dispatch_userdata()` is this structural keying, not a function of its
// own. Flags, order of checks, the return value (the count of handled
// fields, or a negative errno) and which errno is returned all follow
// v263; `json_differential.rs` compares against it.
//
// Not ported yet: the string-to-number fallback
// of `sd_json_dispatch_int*/uint*/double` (upstream's `safe_atoi64()`,
// `safe_atou64()`, `safe_atod()` on a string value, which balloon); the
// `SD_JSON_STRICT` `string_is_safe()` check of `const_string`
// (a glob-allowing variant not ported); `sd_json_dispatch_strv()` and
// `sd_json_dispatch_signal()` (the latter needs `signal_from_string()`);
// the `POINTER_MAX` wildcard field and the `bad` callback of
// `sd_json_dispatch_full()`.

/// `SD_JSON_PERMISSIVE`: a parse error for a field or the whole object is
/// not fatal.
pub const DISPATCH_PERMISSIVE: u32 = 1 << 0;

/// `SD_JSON_MANDATORY`: the field must be present.
pub const DISPATCH_MANDATORY: u32 = 1 << 1;

/// `SD_JSON_STRICT`: stricter validation (here: a `uint*` field may not
/// hold the value reserved for null).
pub const DISPATCH_STRICT: u32 = 1 << 5;

/// `SD_JSON_ALLOW_EXTENSIONS`: allow object fields with no table entry.
pub const DISPATCH_ALLOW_EXTENSIONS: u32 = 1 << 7;

/// `SD_JSON_NULLABLE`: allow both the field's type and null.
pub const DISPATCH_NULLABLE: u32 = 1 << 8;

/// `SD_JSON_REFUSE_NULL`: never allow null, whatever the type.
pub const DISPATCH_REFUSE_NULL: u32 = 1 << 9;

/// `SD_JSON_NULL_TO_ZERO`: a null numeric field maps to zero, not to the
/// all-ones value.
pub const DISPATCH_NULL_TO_ZERO: u32 = 1 << 10;

/// `SD_JSON_RELAX`: slightly more relaxed validation (means different
/// things for different json-util dispatchers: a zero interface index is
/// allowed, `AF_UNSPEC` is allowed for an address family, a negative log
/// level becomes `LOG_NULL`).
pub const DISPATCH_RELAX: u32 = 1 << 6;

// --- json-util dispatchers (L1.7, issue #313) ---
//
// The specialized `json_dispatch_*` callbacks of
// `src/libsystemd/sd-json/json-util.c`, the pure, differential-testable
// subset: each validates or decodes one field's value and writes a typed
// [`Slot`], driven through [`dispatch`] exactly like the base dispatchers.
// They are modelled with new [`Dispatcher`] variants and [`Slot::Iovec`];
// `json_differential.rs` drives the real C ones through
// `tools/oracle/json-oracle.c`'s `dispatch` command and compares every
// byte.
//
// Scope: only the dispatchers whose validation uses primitives already in
// `sd-verified` (the accessors, `unbase64`/`unhex`, `eq_nocase`) plus a
// small local `parse_boolean`. Deferred (they need validators that live in
// `sd-unit-file`, which `sd-verified` may not depend on, or kernel/syscall
// state): `json_dispatch_const_path`/`path`/`strv_path` (`path_is_valid`,
// `path_is_normalized`), `json_dispatch_const_filename`/`filename`
// (`filename_is_valid`, the strict `string_is_safe` glob variant),
// `json_dispatch_const_unit_name` (`unit_name_is_valid`),
// `json_dispatch_const_user_group_name`/`user_group_name`
// (`valid_user_group_name`), `json_dispatch_const_version`/`version`/
// `versions` (`version_is_valid`, not ported anywhere yet),
// `json_dispatch_http_url`/`http_urls` (`http_url_is_valid`),
// `json_dispatch_strv_environment` (`env_assignment_is_valid`),
// `json_dispatch_access_mode` (`parse_mode`, the octal `safe_atou` chain),
// `json_dispatch_in_addr`/`in6_addr`/`in_addr_data` (`in_addr_from_string`,
// an inet_pton port), `json_variant_compare` and `json_seq_extract` (pure
// but each needs its own non-dispatch oracle command), and the
// syscall/kernel-struct ones (`devnum`, `dual_timestamp`, `pidref`, the
// `json_variant_new_*` constructors, `json_variant_write_file_at`).

/// `parse_boolean()`: the boolean a yes/no string stands for, case
/// ignored, or `None`. Ported here (not reachable from `sd-verified`
/// through `sd-unit-file`) so [`run_dispatcher`]'s `YesNoString` arm can
/// use it.
// port: src/basic/parse-util.c parse_boolean tested=json_differential
fn parse_boolean(s: &[u8]) -> (r: Option<bool>) {
    if eq_nocase(s, &[b'1']) || eq_nocase(s, &[b'y', b'e', b's']) || eq_nocase(s, &[b'y'])
        || eq_nocase(s, &[b't', b'r', b'u', b'e']) || eq_nocase(s, &[b't'])
        || eq_nocase(s, &[b'o', b'n']) {
        Some(true)
    } else if eq_nocase(s, &[b'0']) || eq_nocase(s, &[b'n', b'o']) || eq_nocase(s, &[b'n'])
        || eq_nocase(s, &[b'f', b'a', b'l', b's', b'e']) || eq_nocase(s, &[b'f'])
        || eq_nocase(s, &[b'o', b'f', b'f']) {
        Some(false)
    } else {
        None
    }
}

/// `AF_UNSPEC`, `AF_INET`, `AF_INET6` on Linux (the values
/// `json_dispatch_address_family()` accepts).
const AF_UNSPEC: i32 = 0;
const AF_INET: i32 = 2;
const AF_INET6: i32 = 10;

/// `LOG_INFO`, `LOG_NULL` and `LOG_DEBUG` (`log_level_is_valid()` accepts
/// `0..=LOG_DEBUG`).
const LOG_INFO: i32 = 6;
const LOG_NULL: i32 = -1;
const LOG_DEBUG: i32 = 7;

/// The per-type callback a field's value goes through, one for each
/// `sd_json_dispatch_*` dispatcher ported.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dispatcher {
    /// `sd_json_dispatch_string()` / `sd_json_dispatch_const_string()`:
    /// value-identical here (a freshly owned string vs. a borrowed one).
    String,
    ConstString,
    /// `sd_json_dispatch_int8/16/32/64()`.
    Int8,
    Int16,
    Int32,
    Int64,
    /// `sd_json_dispatch_uint8/16/32/64()`.
    Uint8,
    Uint16,
    Uint32,
    Uint64,
    /// `sd_json_dispatch_double()`.
    Double,
    /// `sd_json_dispatch_stdbool()`.
    Stdbool,
    /// `sd_json_dispatch_intbool()`.
    Intbool,
    /// `sd_json_dispatch_tristate()`.
    Tristate,
    /// `sd_json_dispatch_variant()` / `sd_json_dispatch_variant_noref()`:
    /// value-identical here (a ref taken vs. not).
    Variant,
    VariantNoref,
    /// `sd_json_dispatch_id128()`.
    Id128,
    /// `sd_json_dispatch_uid_gid()`.
    UidGid,
    /// `sd_json_dispatch_unsupported()`: always `EINVAL`.
    Unsupported,
    /// `json_dispatch_string_non_empty()`: a string, with the empty string
    /// (and null) mapped to a `NULL` pointer.
    StringNonEmpty,
    /// `json_dispatch_log_level()`.
    LogLevel,
    /// `json_dispatch_address_family()`.
    AddressFamily,
    /// `json_dispatch_ifindex()`.
    Ifindex,
    /// `json_dispatch_job_id()`.
    JobId,
    /// `json_dispatch_yes_no_string()`.
    YesNoString,
    /// `json_dispatch_byte_array_iovec()`.
    ByteArrayIovec,
    /// `json_dispatch_unbase64_iovec()`.
    Unbase64Iovec,
    /// `json_dispatch_unhex_iovec()`.
    UnhexIovec,
    /// `json_dispatch_unhex_iovec32()`.
    UnhexIovec32,
    /// `json_dispatch_in_addr()`.
    InAddr,
    /// `json_dispatch_in6_addr()`.
    In6Addr,
    /// `json_dispatch_in_addr_data()`.
    InAddrData,
}

/// One field of a dispatch table (`sd_json_dispatch_field`): the key name
/// (a NUL-free byte string), the type `sd_json_dispatch()` checks before
/// the callback (`None` is `_SD_JSON_VARIANT_TYPE_INVALID`, no check), the
/// callback (`None` for an entry with no callback — the field is only
/// marked present), and the per-field flags.
#[verifier::external_derive]
#[derive(Clone, Debug)]
pub struct DispatchField {
    pub name: Vec<u8>,
    pub typ: Option<JsonType>,
    pub dispatcher: Option<Dispatcher>,
    pub flags: u32,
}

/// The typed value a dispatcher writes into its slot, and the slot's
/// initial state (`dispatch_userdata()` points each field at a distinct
/// slot). An error or an absent field leaves the slot at its initial
/// value.
#[verifier::external_derive]
#[derive(Clone, Debug)]
pub enum Slot {
    /// string / const_string: the bytes, or null (a `NULL` pointer).
    Str(Option<Vec<u8>>),
    /// int8/16/32/64 (widened).
    I64(i64),
    /// uint8/16/32/64 and uid_gid (widened).
    U64(u64),
    /// double: the real, or `None` for the null-mapped NaN.
    Real(Option<f64>),
    /// stdbool.
    Bool(bool),
    /// intbool / tristate.
    Int(i32),
    /// id128.
    Id128([u8; 16]),
    /// variant / variant_noref: the stored value, or null.
    Var(Option<Variant>),
    /// the iovec dispatchers (`byte_array_iovec`, `unbase64_iovec`,
    /// `unhex_iovec`, `unhex_iovec32`): the decoded bytes. An empty vector
    /// models both a null-mapped `iovec_done()` (base `NULL`, len 0) and an
    /// empty result, which print alike.
    Iovec(Vec<u8>),
    /// `json_dispatch_in_addr()`: the four bytes of an IPv4 address.
    In4([u8; 4]),
    /// `json_dispatch_in6_addr()`: the sixteen bytes of an IPv6 address.
    In6([u8; 16]),
    /// `json_dispatch_in_addr_data()`: the address family and the sixteen
    /// bytes of the `union in_addr_union` (the high bytes zero for IPv4).
    InData(i32, [u8; 16]),
    /// a field with no callback, or `unsupported`: nothing observable.
    Unit,
}

/// The result of [`dispatch`]: the return value (`Ok` the count of handled
/// fields, `Err` a negative errno) and the final state of each table
/// field's slot, in table order.
#[verifier::external_derive]
#[derive(Clone, Debug)]
pub struct Dispatched {
    pub result: Result<i32, i32>,
    pub slots: Vec<Slot>,
}

/// What one dispatcher callback did, as a C `int` return models it: a
/// non-negative return (handled; `Some` writes the slot, `None` leaves it)
/// or a negative return carrying the positive errno.
enum DispResult {
    Done(Option<Slot>),
    Fail(i32),
}

/// `sd_json_dispatch_int64()` without its string-to-decimal fallback: null
/// maps to zero or `-1` by `SD_JSON_NULL_TO_ZERO`, a non-integer is
/// `EINVAL`, otherwise the integer value.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_int64 partial
fn disp_int64(value: &Variant, flags: u32) -> (r: Result<i64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 {
            0
        } else {
            -1
        });
    }
    if !value.is_integer() {
        return Err(EINVAL);
    }
    Ok(value.integer())
}

/// `sd_json_dispatch_uint64()` without its string-to-decimal fallback: null
/// maps to zero or `UINT64_MAX`, a non-unsigned is `EINVAL`; with
/// `SD_JSON_STRICT` the value reserved for null is `ERANGE`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_uint64 partial
fn disp_uint64(value: &Variant, flags: u32) -> (r: Result<u64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 {
            0
        } else {
            u64::MAX
        });
    }
    if !value.is_unsigned() {
        return Err(EINVAL);
    }
    let v = value.unsigned();
    if flags & DISPATCH_STRICT != 0 {
        let reserved = if flags & DISPATCH_NULL_TO_ZERO != 0 {
            0
        } else {
            u64::MAX
        };
        if v == reserved {
            return Err(ERANGE);
        }
    }
    Ok(v)
}

/// `sd_json_dispatch_int32()`: null maps to zero or `-1`, otherwise
/// `int64` range-checked to `[INT32_MIN, INT32_MAX]`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_int32 partial
fn disp_int32(value: &Variant, flags: u32) -> (r: Result<i64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 { 0 } else { -1 });
    }
    match disp_int64(value, flags) {
        Err(e) => Err(e),
        Ok(i) => if i < i32::MIN as i64 || i > i32::MAX as i64 {
            Err(ERANGE)
        } else {
            Ok(i)
        },
    }
}

/// `sd_json_dispatch_int16()`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_int16 partial
fn disp_int16(value: &Variant, flags: u32) -> (r: Result<i64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 { 0 } else { -1 });
    }
    match disp_int64(value, flags) {
        Err(e) => Err(e),
        Ok(i) => if i < i16::MIN as i64 || i > i16::MAX as i64 {
            Err(ERANGE)
        } else {
            Ok(i)
        },
    }
}

/// `sd_json_dispatch_int8()`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_int8 partial
fn disp_int8(value: &Variant, flags: u32) -> (r: Result<i64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 { 0 } else { -1 });
    }
    match disp_int64(value, flags) {
        Err(e) => Err(e),
        Ok(i) => if i < i8::MIN as i64 || i > i8::MAX as i64 {
            Err(ERANGE)
        } else {
            Ok(i)
        },
    }
}

/// `sd_json_dispatch_uint32()`: null maps to zero or `UINT32_MAX`,
/// otherwise `uint64` range-checked to `[0, UINT32_MAX]`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_uint32 partial
fn disp_uint32(value: &Variant, flags: u32) -> (r: Result<u64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 { 0 } else { u32::MAX as u64 });
    }
    match disp_uint64(value, flags) {
        Err(e) => Err(e),
        Ok(u) => if u > u32::MAX as u64 {
            Err(ERANGE)
        } else {
            Ok(u)
        },
    }
}

/// `sd_json_dispatch_uint16()`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_uint16 partial
fn disp_uint16(value: &Variant, flags: u32) -> (r: Result<u64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 { 0 } else { u16::MAX as u64 });
    }
    match disp_uint64(value, flags) {
        Err(e) => Err(e),
        Ok(u) => if u > u16::MAX as u64 {
            Err(ERANGE)
        } else {
            Ok(u)
        },
    }
}

/// `sd_json_dispatch_uint8()`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_uint8 partial
fn disp_uint8(value: &Variant, flags: u32) -> (r: Result<u64, i32>) {
    if value.is_null() {
        return Ok(if flags & DISPATCH_NULL_TO_ZERO != 0 { 0 } else { u8::MAX as u64 });
    }
    match disp_uint64(value, flags) {
        Err(e) => Err(e),
        Ok(u) => if u > u8::MAX as u64 {
            Err(ERANGE)
        } else {
            Ok(u)
        },
    }
}

/// `sd_json_dispatch_const_string()`/`sd_json_dispatch_string()` without
/// the `SD_JSON_STRICT` check: null maps to a `NULL` pointer, a non-string
/// is `EINVAL`, otherwise the string's bytes.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_const_string partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_string partial
fn disp_string(value: &Variant, _flags: u32) -> (r: Result<Slot, i32>) {
    if value.is_null() {
        return Ok(Slot::Str(None));
    }
    match value.string() {
        Some(s) => Ok(Slot::Str(Some(to_vec(s)))),
        None => Err(EINVAL),
    }
}

/// `sd_json_dispatch_id128()`: null is the all-zero ID, a non-string is
/// `EINVAL`, otherwise `sd_id128_from_string()` (`EINVAL` on failure).
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_id128 tested=json_differential
fn disp_id128(value: &Variant, _flags: u32) -> (r: Result<[u8; 16], i32>) {
    if value.is_null() {
        return Ok([0u8; 16]);
    }
    match value.string() {
        None => Err(EINVAL),
        Some(s) =>
            match id128::from_string(s) {
                Some(id) => Ok(id),
                None => Err(EINVAL),
            },
    }
}

/// `sd_json_dispatch_uid_gid()`: null is `UID_INVALID`, otherwise a
/// `uint32` that must satisfy `uid_is_valid()` (not `0xFFFFFFFF` or
/// `0xFFFF`), else `EINVAL`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_uid_gid partial
// port: src/basic/user-util.c uid_is_valid tested=json_differential
fn disp_uid_gid(value: &Variant, flags: u32) -> (r: Result<u64, i32>) {
    if value.is_null() {
        return Ok(0xFFFF_FFFF);
    }
    match disp_uint32(value, flags) {
        Err(e) => Err(e),
        Ok(u) => {
            let k = (u & 0xFFFF_FFFF) as u32;
            if k == 0xFFFF_FFFF || k == 0xFFFF {
                Err(EINVAL)
            } else {
                Ok(k as u64)
            }
        }
    }
}

/// Wrap a dispatcher helper's `Result<value, errno>` as a [`DispResult`].
fn done_or_fail(r: Result<Slot, i32>) -> (o: DispResult) {
    match r {
        Ok(slot) => DispResult::Done(Some(slot)),
        Err(e) => DispResult::Fail(e),
    }
}

/// `json_dispatch_string_non_empty()`: a string (null and non-string as in
/// `sd_json_dispatch_string()`), with the empty string mapped to a `NULL`
/// pointer like a null value.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_string_non_empty tested=json_differential
fn disp_string_non_empty(value: &Variant, _flags: u32) -> (r: Result<Slot, i32>) {
    if value.is_null() {
        return Ok(Slot::Str(None));
    }
    match value.string() {
        None => Err(EINVAL),
        Some(s) => if s.len() == 0 {
            Ok(Slot::Str(None))
        } else {
            Ok(Slot::Str(Some(to_vec(s))))
        },
    }
}

/// `json_dispatch_log_level()`: null is `EINVAL` under `SD_JSON_STRICT`,
/// else `LOG_NULL` (relaxed) or `LOG_INFO`; otherwise an `int` that a
/// relaxed negative maps to `LOG_NULL`, and which must be a valid log
/// level.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_log_level tested=json_differential
// port: src/basic/syslog-util.c log_level_is_valid tested=json_differential
fn disp_log_level(value: &Variant, flags: u32) -> (r: Result<i32, i32>)
    ensures
        r matches Ok(t) ==> t == LOG_NULL || (0 <= t <= LOG_DEBUG),
{
    if value.is_null() {
        if flags & DISPATCH_STRICT != 0 {
            return Err(EINVAL);
        }
        return Ok(if flags & DISPATCH_RELAX != 0 { LOG_NULL } else { LOG_INFO });
    }
    match disp_int32(value, flags) {
        Err(e) => Err(e),
        Ok(i) => {
            let t = i as i32;
            if flags & DISPATCH_RELAX != 0 && t < 0 {
                Ok(LOG_NULL)
            } else if !(t >= 0 && t <= LOG_DEBUG) {
                Err(EINVAL)
            } else {
                Ok(t)
            }
        },
    }
}

/// `json_dispatch_ifindex()`: null is zero; otherwise an `int` that must be
/// at least 1 (or 0 under `SD_JSON_RELAX`).
// port: src/libsystemd/sd-json/json-util.c json_dispatch_ifindex tested=json_differential
fn disp_ifindex(value: &Variant, flags: u32) -> (r: Result<i32, i32>)
    ensures
        r matches Ok(t) ==> t >= 0,
{
    if value.is_null() {
        return Ok(0);
    }
    match disp_int32(value, flags) {
        Err(e) => Err(e),
        Ok(i) => {
            let t = i as i32;
            let min = if flags & DISPATCH_RELAX != 0 { 0 } else { 1 };
            if t < min {
                Err(EINVAL)
            } else {
                Ok(t)
            }
        },
    }
}

/// `json_dispatch_address_family()`: a negative value is `EINVAL`, null is
/// `AF_UNSPEC`; the result must be `AF_INET` or `AF_INET6` (or `AF_UNSPEC`
/// under `SD_JSON_RELAX`), else `ERANGE`.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_address_family tested=json_differential
fn disp_address_family(value: &Variant, flags: u32) -> (r: Result<i32, i32>)
    ensures
        r matches Ok(k) ==> k == AF_INET || k == AF_INET6 || k == AF_UNSPEC,
{
    if value.is_negative() {
        return Err(EINVAL);
    }
    let k = if value.is_null() {
        AF_UNSPEC
    } else {
        match disp_int32(value, flags) {
            Err(e) => return Err(e),
            Ok(i) => i as i32,
        }
    };
    if k == AF_INET || k == AF_INET6 || (flags & DISPATCH_RELAX != 0 && k == AF_UNSPEC) {
        Ok(k)
    } else {
        Err(ERANGE)
    }
}

/// `json_dispatch_job_id()`: null is zero; otherwise a `uint32` that must
/// be non-zero.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_job_id tested=json_differential
fn disp_job_id(value: &Variant, flags: u32) -> (r: Result<u64, i32>) {
    if value.is_null() {
        return Ok(0);
    }
    match disp_uint32(value, flags) {
        Err(e) => Err(e),
        Ok(k) => if k == 0 {
            Err(EINVAL)
        } else {
            Ok(k)
        },
    }
}

/// `json_dispatch_yes_no_string()`: a boolean string as a tristate: null is
/// `-1`, a non-string or an unparseable string is `EINVAL`, otherwise the
/// parsed boolean (1 or 0).
// port: src/libsystemd/sd-json/json-util.c json_dispatch_yes_no_string tested=json_differential
fn disp_yes_no_string(value: &Variant, _flags: u32) -> (r: Result<i32, i32>)
    ensures
        r matches Ok(t) ==> t == -1 || t == 0 || t == 1,
{
    if value.is_null() {
        return Ok(-1);
    }
    match value.string() {
        None => Err(EINVAL),
        Some(s) => match parse_boolean(s) {
            None => Err(EINVAL),
            Some(true) => Ok(1),
            Some(false) => Ok(0),
        },
    }
}

/// `json_dispatch_byte_array_iovec()`: null is an empty iovec; otherwise an
/// array whose every element is an unsigned integer in `0..=255`.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_byte_array_iovec tested=json_differential
fn disp_byte_array_iovec(value: &Variant, _flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if value.is_null() {
        return Ok(Slot::Iovec(Vec::new()));
    }
    match value {
        Variant::Array(e) => {
            let n = e.len();
            let mut out: Vec<u8> = Vec::new();
            let mut i = 0;
            while i < n
                invariant
                    i <= n,
                    n == e.len(),
                decreases n - i,
            {
                if !e[i].is_unsigned() {
                    return Err(EINVAL);
                }
                let b = e[i].unsigned();
                if b > 0xff {
                    return Err(EINVAL);
                }
                out.push(b as u8);
                i += 1;
            }
            Ok(Slot::Iovec(out))
        },
        _ => Err(EINVAL),
    }
}

/// `json_dispatch_unhex_iovec()`: null is an empty iovec; a non-string is
/// `EINVAL`; otherwise the bytes of the hex string
/// (`sd_json_variant_unhex()`).
// port: src/libsystemd/sd-json/json-util.c json_dispatch_unhex_iovec tested=json_differential
fn disp_unhex_iovec(value: &Variant, _flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL || e == EPIPE,
{
    if value.is_null() {
        return Ok(Slot::Iovec(Vec::new()));
    }
    if !value.is_string() {
        return Err(EINVAL);
    }
    match value.unhex() {
        Ok(buf) => Ok(Slot::Iovec(buf)),
        Err(e) => Err(e),
    }
}

/// `json_dispatch_unhex_iovec32()`: like `unhex_iovec`, but the result must
/// be exactly 32 bytes.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_unhex_iovec32 tested=json_differential
fn disp_unhex_iovec32(value: &Variant, flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL || e == EPIPE,
{
    if value.is_null() {
        return Ok(Slot::Iovec(Vec::new()));
    }
    match disp_unhex_iovec(value, flags) {
        Err(e) => Err(e),
        Ok(slot) => match slot {
            Slot::Iovec(buf) => if buf.len() == 32 {
                Ok(Slot::Iovec(buf))
            } else {
                Err(EINVAL)
            },
            _ => Err(EINVAL),
        },
    }
}

/// `json_dispatch_unbase64_iovec()`: null is an empty iovec; a non-string
/// is `EINVAL`; otherwise the bytes of the Base64 string
/// (`sd_json_variant_unbase64()`).
// port: src/libsystemd/sd-json/json-util.c json_dispatch_unbase64_iovec tested=json_differential
fn disp_unbase64_iovec(value: &Variant, _flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL || e == EPIPE || e == ENAMETOOLONG,
{
    if value.is_null() {
        return Ok(Slot::Iovec(Vec::new()));
    }
    if !value.is_string() {
        return Err(EINVAL);
    }
    match value.unbase64() {
        Ok(buf) => Ok(Slot::Iovec(buf)),
        Err(e) => Err(e),
    }
}

/// The value of a hexadecimal digit of either case, or `None`
/// (glibc's `hex_digit_value()`, used by `inet_pton6()`).
fn hex_digit_value(c: u8) -> (r: Option<u8>)
    ensures
        r matches Some(v) ==> v <= 15,
{
    if b'0' <= c && c <= b'9' {
        Some(c - b'0')
    } else if b'a' <= c && c <= b'f' {
        Some(c - b'a' + 10)
    } else if b'A' <= c && c <= b'F' {
        Some(c - b'A' + 10)
    } else {
        None
    }
}

/// glibc's `inet_pton4()` over `s[start..]`: the IPv4 dotted-quad form that
/// `inet_pton(AF_INET, …)` (so `in_addr_from_string(AF_INET, …)`) accepts —
/// exactly four decimal octets `0..=255`, each without a leading zero, and
/// nothing else. `None` for every other string. The four address bytes are
/// returned in network order. `start` lets `inet_pton6()` re-scan the final
/// token for an embedded IPv4 address without a sub-slice.
fn inet_pton4_from(s: &[u8], start: usize) -> (r: Option<[u8; 4]>)
    requires
        start <= s.len(),
{
    let n = s.len();
    let mut tmp: [u8; 4] = [0u8; 4];
    let mut saw_digit = false;
    let mut octets: usize = 0;
    let mut tp: usize = 0;
    let mut i = start;
    while i < n
        invariant
            i <= n,
            n == s.len(),
            octets <= 4,
            tp <= 3,
            saw_digit ==> (octets >= 1 && tp == octets - 1),
            !saw_digit ==> (octets <= 3 && tp == octets),
        decreases n - i,
    {
        let ch = s[i];
        i = i + 1;
        if b'0' <= ch && ch <= b'9' {
            let d = (ch - b'0') as u32;
            if saw_digit && tmp[tp] == 0 {
                return None;
            }
            let newv = tmp[tp] as u32 * 10 + d;
            if newv > 255 {
                return None;
            }
            tmp[tp] = newv as u8;
            if !saw_digit {
                octets = octets + 1;
                if octets > 4 {
                    return None;
                }
                saw_digit = true;
            }
        } else if ch == b'.' && saw_digit {
            if octets == 4 {
                return None;
            }
            tp = tp + 1;
            saw_digit = false;
        } else {
            return None;
        }
    }
    if octets < 4 {
        return None;
    }
    Some(tmp)
}

/// glibc's `inet_pton6()`: the IPv6 string form that `inet_pton(AF_INET6, …)`
/// (so `in_addr_from_string(AF_INET6, …)`) accepts — hex groups separated by
/// colons, at most one `::` run of zero groups, and an optional embedded
/// IPv4 dotted-quad in the final two groups (`::ffff:1.2.3.4`). `None` for
/// every other string. The sixteen address bytes are returned in network
/// order.
fn inet_pton6(s: &[u8]) -> (r: Option<[u8; 16]>) {
    let n = s.len();
    if n == 0 {
        return None;
    }
    let mut i: usize = 0;
    // A leading ":" is only valid as the start of "::".
    if s[0] == b':' {
        i = 1;
        if i >= n || s[i] != b':' {
            return None;
        }
    }
    let mut tmp: [u8; 16] = [0u8; 16];
    let mut tp: usize = 0;
    let mut colonp: Option<usize> = None;
    let mut curtok: usize = i;
    let mut xdigits_seen: usize = 0;
    let mut val: u32 = 0;
    let mut done = false;
    while i < n && !done
        invariant
            i <= n,
            n == s.len(),
            tp <= 16,
            curtok <= n,
            xdigits_seen <= 4,
            xdigits_seen == 0 ==> val == 0,
            xdigits_seen == 1 ==> val <= 15,
            xdigits_seen == 2 ==> val <= 255,
            xdigits_seen == 3 ==> val <= 4095,
            xdigits_seen == 4 ==> val <= 65535,
            colonp matches Some(cp) ==> cp <= tp,
        decreases n - i,
    {
        let ch = s[i];
        i = i + 1;
        match hex_digit_value(ch) {
            Some(d) => {
                if xdigits_seen == 4 {
                    return None;
                }
                val = val * 16 + d as u32;
                xdigits_seen = xdigits_seen + 1;
            }
            None => {
                if ch == b':' {
                    curtok = i;
                    if xdigits_seen == 0 {
                        match colonp {
                            Some(_) => return None,
                            None => {
                                colonp = Some(tp);
                            }
                        }
                    } else {
                        if i >= n {
                            return None;
                        }
                        if tp + 2 > 16 {
                            return None;
                        }
                        tmp[tp] = (val / 256) as u8;
                        tmp[tp + 1] = (val % 256) as u8;
                        tp = tp + 2;
                        xdigits_seen = 0;
                        val = 0;
                    }
                } else if ch == b'.' && tp + 4 <= 16 {
                    match inet_pton4_from(s, curtok) {
                        Some(b4) => {
                            tmp[tp] = b4[0];
                            tmp[tp + 1] = b4[1];
                            tmp[tp + 2] = b4[2];
                            tmp[tp + 3] = b4[3];
                            tp = tp + 4;
                            xdigits_seen = 0;
                            val = 0;
                            done = true;
                        }
                        None => return None,
                    }
                } else {
                    return None;
                }
            }
        }
    }
    // Flush a trailing group (the embedded-IPv4 branch already set it to 0).
    if xdigits_seen > 0 {
        if tp + 2 > 16 {
            return None;
        }
        tmp[tp] = (val / 256) as u8;
        tmp[tp + 1] = (val % 256) as u8;
        tp = tp + 2;
    }
    match colonp {
        Some(cp) => {
            // "::" must stand for at least one zero group.
            if tp >= 16 {
                return None;
            }
            // Move the bytes written after "::" to the end, zeros between.
            let nn = tp - cp;
            let mut out: [u8; 16] = [0u8; 16];
            let mut k: usize = 0;
            while k < cp
                invariant
                    cp <= tp,
                    tp < 16,
                decreases cp - k,
            {
                out[k] = tmp[k];
                k = k + 1;
            }
            let mut j: usize = 0;
            while j < nn
                invariant
                    nn == tp - cp,
                    cp <= tp,
                    tp < 16,
                    j <= nn,
                decreases nn - j,
            {
                out[16 - nn + j] = tmp[cp + j];
                j = j + 1;
            }
            Some(out)
        }
        None => {
            if tp != 16 {
                return None;
            }
            Some(tmp)
        }
    }
}

/// `json_dispatch_in_addr()`: null is the all-zero address; a string is an
/// IPv4 dotted-quad (`in_addr_from_string(AF_INET, …)`, else `EINVAL`);
/// otherwise a 4-byte array (`json_dispatch_byte_array_iovec()` then a
/// length check), else `EINVAL`.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_in_addr tested=json_differential
fn disp_in_addr(value: &Variant, flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if value.is_null() {
        return Ok(Slot::In4([0u8; 4]));
    }
    if value.is_string() {
        match value.string() {
            Some(s) => match inet_pton4_from(s, 0) {
                Some(b) => Ok(Slot::In4(b)),
                None => Err(EINVAL),
            },
            None => Err(EINVAL),
        }
    } else {
        match disp_byte_array_iovec(value, flags) {
            Ok(Slot::Iovec(buf)) =>
                if buf.len() == 4 {
                    Ok(Slot::In4([buf[0], buf[1], buf[2], buf[3]]))
                } else {
                    Err(EINVAL)
                },
            Ok(_) => Err(EINVAL),
            Err(e) => Err(e),
        }
    }
}

/// `json_dispatch_in6_addr()`: like [`disp_in_addr`], but an IPv6 string
/// (`in_addr_from_string(AF_INET6, …)`) or a 16-byte array.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_in6_addr tested=json_differential
fn disp_in6_addr(value: &Variant, flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if value.is_null() {
        return Ok(Slot::In6([0u8; 16]));
    }
    if value.is_string() {
        match value.string() {
            Some(s) => match inet_pton6(s) {
                Some(b) => Ok(Slot::In6(b)),
                None => Err(EINVAL),
            },
            None => Err(EINVAL),
        }
    } else {
        match disp_byte_array_iovec(value, flags) {
            Ok(Slot::Iovec(buf)) =>
                if buf.len() == 16 {
                    let mut a: [u8; 16] = [0u8; 16];
                    let mut k: usize = 0;
                    while k < 16
                        invariant
                            k <= 16,
                            buf.len() == 16,
                        decreases 16 - k,
                    {
                        a[k] = buf[k];
                        k = k + 1;
                    }
                    Ok(Slot::In6(a))
                } else {
                    Err(EINVAL)
                },
            Ok(_) => Err(EINVAL),
            Err(e) => Err(e),
        }
    }
}

/// `json_dispatch_in_addr_data()`: null is `AF_UNSPEC` with the all-zero
/// address; a string is parsed with `in_addr_from_string_auto()` (IPv4
/// first, then IPv6), setting the family; otherwise an array of 4 or 16
/// integer bytes (`0..=255`) fixes the family by its length. Any other
/// shape, or an out-of-range or non-integer element, is `EINVAL`. The
/// address is kept as sixteen bytes (the C `union in_addr_union`), the high
/// bytes left zero for an IPv4 result.
// port: src/libsystemd/sd-json/json-util.c json_dispatch_in_addr_data tested=json_differential
fn disp_in_addr_data(value: &Variant, _flags: u32) -> (r: Result<Slot, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if value.is_null() {
        return Ok(Slot::InData(AF_UNSPEC, [0u8; 16]));
    }
    if value.is_string() {
        match value.string() {
            None => Err(EINVAL),
            Some(s) => match inet_pton4_from(s, 0) {
                Some(b) => {
                    let mut a: [u8; 16] = [0u8; 16];
                    a[0] = b[0];
                    a[1] = b[1];
                    a[2] = b[2];
                    a[3] = b[3];
                    Ok(Slot::InData(AF_INET, a))
                }
                None => match inet_pton6(s) {
                    Some(b) => Ok(Slot::InData(AF_INET6, b)),
                    None => Err(EINVAL),
                },
            },
        }
    } else {
        match value {
            Variant::Array(e) => {
                let nel = e.len();
                let size: usize = if nel == 4 {
                    4
                } else if nel == 16 {
                    16
                } else {
                    return Err(EINVAL);
                };
                let family = if size == 4 { AF_INET } else { AF_INET6 };
                let mut a: [u8; 16] = [0u8; 16];
                let mut k: usize = 0;
                while k < size
                    invariant
                        k <= size,
                        size <= 16,
                        size == e.len(),
                    decreases size - k,
                {
                    if !e[k].is_integer() {
                        return Err(EINVAL);
                    }
                    let b = e[k].integer();
                    if b < 0 || b > 0xff {
                        return Err(EINVAL);
                    }
                    a[k] = b as u8;
                    k = k + 1;
                }
                Ok(Slot::InData(family, a))
            }
            _ => Err(EINVAL),
        }
    }
}

/// Run one dispatcher over a value, as its C callback would, returning the
/// C `int` outcome and the slot it writes. The simple dispatchers are
/// handled inline here.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_double partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_stdbool tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_intbool tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_tristate tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_variant tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_variant_noref tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_unsupported tested=json_differential
fn run_dispatcher(d: Dispatcher, value: &Variant, flags: u32) -> (r: DispResult) {
    match d {
        Dispatcher::String => done_or_fail(disp_string(value, flags)),
        Dispatcher::ConstString => done_or_fail(disp_string(value, flags)),
        Dispatcher::Int8 => done_or_fail(match disp_int8(value, flags) {
            Ok(i) => Ok(Slot::I64(i)),
            Err(e) => Err(e),
        }),
        Dispatcher::Int16 => done_or_fail(match disp_int16(value, flags) {
            Ok(i) => Ok(Slot::I64(i)),
            Err(e) => Err(e),
        }),
        Dispatcher::Int32 => done_or_fail(match disp_int32(value, flags) {
            Ok(i) => Ok(Slot::I64(i)),
            Err(e) => Err(e),
        }),
        Dispatcher::Int64 => done_or_fail(match disp_int64(value, flags) {
            Ok(i) => Ok(Slot::I64(i)),
            Err(e) => Err(e),
        }),
        Dispatcher::Uint8 => done_or_fail(match disp_uint8(value, flags) {
            Ok(u) => Ok(Slot::U64(u)),
            Err(e) => Err(e),
        }),
        Dispatcher::Uint16 => done_or_fail(match disp_uint16(value, flags) {
            Ok(u) => Ok(Slot::U64(u)),
            Err(e) => Err(e),
        }),
        Dispatcher::Uint32 => done_or_fail(match disp_uint32(value, flags) {
            Ok(u) => Ok(Slot::U64(u)),
            Err(e) => Err(e),
        }),
        Dispatcher::Uint64 => done_or_fail(match disp_uint64(value, flags) {
            Ok(u) => Ok(Slot::U64(u)),
            Err(e) => Err(e),
        }),
        Dispatcher::Double => {
            if value.is_null() {
                DispResult::Done(Some(Slot::Real(None)))
            } else if !value.is_real() {
                DispResult::Fail(EINVAL)
            } else {
                DispResult::Done(Some(Slot::Real(Some(value.real()))))
            }
        }
        Dispatcher::Stdbool => {
            if value.is_null() {
                DispResult::Done(Some(Slot::Bool(false)))
            } else if !value.is_boolean() {
                DispResult::Fail(EINVAL)
            } else {
                DispResult::Done(Some(Slot::Bool(value.boolean())))
            }
        }
        Dispatcher::Intbool => {
            if value.is_null() {
                DispResult::Done(Some(Slot::Int(0)))
            } else if !value.is_boolean() {
                DispResult::Fail(EINVAL)
            } else {
                DispResult::Done(Some(Slot::Int(if value.boolean() { 1 } else { 0 })))
            }
        }
        Dispatcher::Tristate => {
            if value.is_null() {
                DispResult::Done(Some(Slot::Int(-1)))
            } else if !value.is_boolean() {
                DispResult::Fail(EINVAL)
            } else {
                DispResult::Done(Some(Slot::Int(if value.boolean() { 1 } else { 0 })))
            }
        }
        Dispatcher::Variant => DispResult::Done(Some(Slot::Var(Some(value.clone())))),
        Dispatcher::VariantNoref => DispResult::Done(Some(Slot::Var(Some(value.clone())))),
        Dispatcher::Id128 => done_or_fail(match disp_id128(value, flags) {
            Ok(id) => Ok(Slot::Id128(id)),
            Err(e) => Err(e),
        }),
        Dispatcher::UidGid => done_or_fail(match disp_uid_gid(value, flags) {
            Ok(u) => Ok(Slot::U64(u)),
            Err(e) => Err(e),
        }),
        Dispatcher::Unsupported => DispResult::Fail(EINVAL),
        Dispatcher::StringNonEmpty => done_or_fail(disp_string_non_empty(value, flags)),
        Dispatcher::LogLevel => done_or_fail(match disp_log_level(value, flags) {
            Ok(t) => Ok(Slot::Int(t)),
            Err(e) => Err(e),
        }),
        Dispatcher::AddressFamily => done_or_fail(match disp_address_family(value, flags) {
            Ok(t) => Ok(Slot::Int(t)),
            Err(e) => Err(e),
        }),
        Dispatcher::Ifindex => done_or_fail(match disp_ifindex(value, flags) {
            Ok(t) => Ok(Slot::Int(t)),
            Err(e) => Err(e),
        }),
        Dispatcher::JobId => done_or_fail(match disp_job_id(value, flags) {
            Ok(k) => Ok(Slot::U64(k)),
            Err(e) => Err(e),
        }),
        Dispatcher::YesNoString => done_or_fail(match disp_yes_no_string(value, flags) {
            Ok(t) => Ok(Slot::Int(t)),
            Err(e) => Err(e),
        }),
        Dispatcher::ByteArrayIovec => done_or_fail(disp_byte_array_iovec(value, flags)),
        Dispatcher::Unbase64Iovec => done_or_fail(disp_unbase64_iovec(value, flags)),
        Dispatcher::UnhexIovec => done_or_fail(disp_unhex_iovec(value, flags)),
        Dispatcher::UnhexIovec32 => done_or_fail(disp_unhex_iovec32(value, flags)),
        Dispatcher::InAddr => done_or_fail(disp_in_addr(value, flags)),
        Dispatcher::In6Addr => done_or_fail(disp_in6_addr(value, flags)),
        Dispatcher::InAddrData => done_or_fail(disp_in_addr_data(value, flags)),
    }
}

/// The initial state of a field's slot, by its dispatcher.
fn init_slot(d: Option<Dispatcher>) -> (r: Slot) {
    match d {
        Some(Dispatcher::String) => Slot::Str(None),
        Some(Dispatcher::ConstString) => Slot::Str(None),
        Some(Dispatcher::Int8) => Slot::I64(0),
        Some(Dispatcher::Int16) => Slot::I64(0),
        Some(Dispatcher::Int32) => Slot::I64(0),
        Some(Dispatcher::Int64) => Slot::I64(0),
        Some(Dispatcher::Uint8) => Slot::U64(0),
        Some(Dispatcher::Uint16) => Slot::U64(0),
        Some(Dispatcher::Uint32) => Slot::U64(0),
        Some(Dispatcher::Uint64) => Slot::U64(0),
        Some(Dispatcher::UidGid) => Slot::U64(0),
        Some(Dispatcher::Double) => Slot::Real(Some(0.0f64)),
        Some(Dispatcher::Stdbool) => Slot::Bool(false),
        Some(Dispatcher::Intbool) => Slot::Int(0),
        Some(Dispatcher::Tristate) => Slot::Int(0),
        Some(Dispatcher::Id128) => Slot::Id128([0u8; 16]),
        Some(Dispatcher::Variant) => Slot::Var(None),
        Some(Dispatcher::VariantNoref) => Slot::Var(None),
        Some(Dispatcher::Unsupported) => Slot::Unit,
        Some(Dispatcher::StringNonEmpty) => Slot::Str(None),
        Some(Dispatcher::LogLevel) => Slot::Int(0),
        Some(Dispatcher::AddressFamily) => Slot::Int(0),
        Some(Dispatcher::Ifindex) => Slot::Int(0),
        Some(Dispatcher::JobId) => Slot::U64(0),
        Some(Dispatcher::YesNoString) => Slot::Int(0),
        Some(Dispatcher::ByteArrayIovec) => Slot::Iovec(Vec::new()),
        Some(Dispatcher::Unbase64Iovec) => Slot::Iovec(Vec::new()),
        Some(Dispatcher::UnhexIovec) => Slot::Iovec(Vec::new()),
        Some(Dispatcher::InAddr) => Slot::In4([0u8; 4]),
        Some(Dispatcher::In6Addr) => Slot::In6([0u8; 16]),
        Some(Dispatcher::InAddrData) => Slot::InData(AF_UNSPEC, [0u8; 16]),
        Some(Dispatcher::UnhexIovec32) => Slot::Iovec(Vec::new()),
        None => Slot::Unit,
    }
}

/// The first table entry whose name equals `key`, if any (`POINTER_MAX`
/// wildcard not modelled). The index is always within the table.
fn find_field(table: &Vec<DispatchField>, key: &[u8]) -> (r: Option<usize>)
    ensures
        match r {
            Some(pi) => pi < table.len(),
            None => true,
        },
{
    let m = table.len();
    let mut p = 0;
    while p < m
        invariant
            p <= m,
            m == table.len(),
        decreases m - p,
    {
        if bytes_eq(table[p].name.as_slice(), key) {
            return Some(p);
        }
        p += 1;
    }
    None
}

/// `sd_json_dispatch()` (with `bad = NULL`): apply `table` to the object
/// `v` under `flags`. A `NULL` object is modelled as an empty object by
/// the caller. Returns the count of handled fields, or the first fatal
/// errno, and the final slot of each field.
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch_full partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_dispatch tested=json_differential
pub fn dispatch(v: &Variant, table: &Vec<DispatchField>, flags: u32) -> (r: Dispatched)
    ensures
        r.slots.len() == table.len(),
{
    let m = table.len();
    // The initial slot of each field, in table order.
    let mut slots: Vec<Slot> = Vec::new();
    let mut j = 0;
    while j < m
        invariant
            j <= m,
            m == table.len(),
            slots.len() == j,
        decreases m - j,
    {
        slots.push(init_slot(table[j].dispatcher));
        j += 1;
    }
    match v {
        Variant::Object(e) => {
            // found[p]: whether table entry p has been matched.
            let mut found: Vec<bool> = Vec::new();
            let mut f = 0;
            while f < m
                invariant
                    f <= m,
                    m == table.len(),
                    found.len() == f,
                decreases m - f,
            {
                found.push(false);
                f += 1;
            }
            let n = e.len();
            let pairs = n / 2;
            let mut done: usize = 0;
            let mut p2 = 0;
            while p2 < pairs
                invariant
                    p2 <= pairs,
                    pairs == n / 2,
                    n == e.len(),
                    done <= p2,
                    slots.len() == m,
                    found.len() == m,
                    m == table.len(),
                decreases pairs - p2,
            {
                let ki = 2 * p2;
                assert(ki + 1 < n);
                let keyslice: Option<&[u8]> = match &e[ki] {
                    Variant::String(s) => Some(s.as_slice()),
                    _ => None,
                };
                let value = &e[ki + 1];
                let matched = match keyslice {
                    Some(ks) => find_field(table, ks),
                    None => None,
                };
                match matched {
                    Some(pi) => {
                        let merged = flags | table[pi].flags;
                        // The type check: an explicit type must match,
                        // unless the value is null and the field is
                        // nullable.
                        let type_ok = match table[pi].typ {
                            Some(t) => value.has_type(t) || (merged & DISPATCH_NULLABLE != 0
                                && value.is_null()),
                            None => true,
                        };
                        // The type check and the refuse-null check both give
                        // EINVAL; a duplicate gives ENOTUNIQ. On any of them,
                        // PERMISSIVE skips the field instead.
                        let type_bad = !type_ok || (merged & DISPATCH_REFUSE_NULL != 0 && value.is_null());
                        if type_bad {
                            if merged & DISPATCH_PERMISSIVE == 0 {
                                return Dispatched { result: Err(EINVAL), slots };
                            }
                        } else if found[pi] {
                            if merged & DISPATCH_PERMISSIVE == 0 {
                                return Dispatched { result: Err(ENOTUNIQ), slots };
                            }
                        } else {
                            found.set(pi, true);
                            let mut failed = false;
                            let mut ecode: i32 = 0;
                            if let Some(d) = table[pi].dispatcher {
                                match run_dispatcher(d, value, merged) {
                                    DispResult::Done(w) =>
                                        if let Some(slot) = w {
                                            slots.set(pi, slot);
                                        },
                                    DispResult::Fail(ec) => {
                                        failed = true;
                                        ecode = ec;
                                    }
                                }
                            }
                            if failed {
                                if merged & DISPATCH_PERMISSIVE == 0 {
                                    return Dispatched { result: Err(ecode), slots };
                                }
                            } else {
                                done = done + 1;
                            }
                        }
                    }
                    None => {
                        // No table entry (`bad` callback not modelled):
                        // skip when extensions or permissive are allowed,
                        // else EADDRNOTAVAIL.
                        if flags & (DISPATCH_ALLOW_EXTENSIONS | DISPATCH_PERMISSIVE) == 0 {
                            return Dispatched { result: Err(EADDRNOTAVAIL), slots };
                        }
                    }
                }
                p2 += 1;
            }
            // Mandatory fields that never matched.
            let mut p = 0;
            while p < m
                invariant
                    p <= m,
                    m == table.len(),
                    found.len() == m,
                    slots.len() == m,
                decreases m - p,
            {
                if table[p].flags & DISPATCH_MANDATORY != 0 && !found[p] {
                    let merged = table[p].flags | flags;
                    if merged & DISPATCH_PERMISSIVE == 0 {
                        return Dispatched { result: Err(ENXIO), slots };
                    }
                }
                p += 1;
            }
            Dispatched { result: Ok(done as i32), slots }
        }
        _ => {
            if flags & DISPATCH_PERMISSIVE != 0 {
                Dispatched { result: Ok(0), slots }
            } else {
                Dispatched { result: Err(EINVAL), slots }
            }
        }
    }
}

/// `json_underscorify()`: `-`, `+` and `_` all become `_`, every other
/// byte is left alone. In place over the bytes before the first NUL (the C
/// string); bytes from a NUL on are left as they are.
// port: src/libsystemd/sd-json/sd-json.c json_underscorify tested=json_differential
pub fn json_underscorify(p: &mut Vec<u8>)
    ensures
        final(p).len() == old(p).len(),
{
    let n = p.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == p.len(),
            p.len() == old(p).len(),
        decreases n - i,
    {
        let c = p[i];
        if c == 0 {
            return ;
        }
        if c == b'_' || c == b'-' || c == b'+' {
            p.set(i, b'_');
        }
        i += 1;
    }
}

/// `json_dashify()`: `-`, `+` and `_` all become `-`, every other byte is
/// left alone. In place over the bytes before the first NUL.
// port: src/libsystemd/sd-json/sd-json.c json_dashify tested=json_differential
pub fn json_dashify(p: &mut Vec<u8>)
    ensures
        final(p).len() == old(p).len(),
{
    let n = p.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == p.len(),
            p.len() == old(p).len(),
        decreases n - i,
    {
        let c = p[i];
        if c == 0 {
            return ;
        }
        if c == b'_' || c == b'-' || c == b'+' {
            p.set(i, b'-');
        }
        i += 1;
    }
}

/// The first index `i` in `from..s.len()` with `s[i] == 0x1E` (ASCII record
/// separator), or `None` (`memchr(q, 0x1E, l)` over the bytes from `from`).
fn find_rs(s: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= s.len(),
    ensures
        r matches Some(i) ==> from <= i < s.len(),
{
    let mut i = from;
    while i < s.len()
        invariant
            from <= i <= s.len(),
        decreases s.len() - i,
    {
        if s[i] == 0x1E {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether any byte of `s[from..to]` is NUL (`memchr(q, 0, m)`).
fn has_nul_in(s: &[u8], from: usize, to: usize) -> (r: bool)
    requires
        from <= to <= s.len(),
{
    let mut i = from;
    while i < to
        invariant
            from <= i <= to <= s.len(),
        decreases to - i,
    {
        if s[i] == 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether every byte of `s[from..to]` is in `WHITESPACE` (`" \t\n\r"`), so
/// that `strstrip()` would leave the record empty and upstream skips it. An
/// empty range is whitespace-only.
fn all_ws_in(s: &[u8], from: usize, to: usize) -> (r: bool)
    requires
        from <= to <= s.len(),
{
    let mut i = from;
    while i < to
        invariant
            from <= i <= to <= s.len(),
        decreases to - i,
    {
        let c = s[i];
        if !(c == b' ' || c == b'\t' || c == b'\n' || c == b'\r') {
            return false;
        }
        i += 1;
    }
    true
}

/// What [`seq_extract`] returns for one call.
#[verifier::external_derive]
#[derive(Debug)]
pub struct SeqExtracted {
    /// Upstream's return value: `Ok(Some(v))` for 1 (a value was read),
    /// `Ok(None)` for 0 (the end of the stream, or — when `eol` is false — a
    /// record not yet terminated by a record separator, so no value yet),
    /// and `Err(e)` for a negative errno.
    pub result: Result<Option<Variant>, i32>,
    /// How far `*p` advanced (upstream's `*left` is `input.len()` minus
    /// this): the leading record separators and whitespace-only records that
    /// were skipped, plus the record that produced a value. Nothing of the
    /// record that stopped the scan (a byte that is not a separator, an
    /// unterminated tail, an embedded NUL, or one that failed to parse).
    pub consumed: usize,
}

/// `json_seq_extract()`: read the next JSON value from the front of a
/// RFC 7464 JSON-SEQ `input`, where each record is introduced by a `0x1E`
/// record separator. `input` stands for the bytes upstream reads through
/// `*p`/`*left`; the amount consumed is returned in [`SeqExtracted`] so the
/// caller can advance past it (upstream moves `*p`/`*left`).
///
/// Whitespace-only records are skipped, as RFC 7464 suggests. When `eol` is
/// true the buffer holds the end of the stream, so a record not terminated
/// by a further separator is taken as the last record; when `eol` is false
/// such a record is incomplete, and `Ok(None)` is returned without consuming
/// it so the caller can read more and try again. A byte where a separator
/// was expected, or an embedded NUL inside a record, gives `EBADMSG`; a
/// record that does not parse gives the parse error, in each case without
/// consuming that record.
///
/// `flags` are passed to [`parse`]; the manager uses `0` here.
// port: src/libsystemd/sd-json/json-util.c json_seq_extract tested=json_differential
pub fn seq_extract(input: &[u8], flags: u32, eol: bool) -> (r: SeqExtracted)
    ensures
        r.consumed <= input.len(),
{
    let mut off: usize = 0;
    loop
        invariant
            off <= input.len(),
        decreases input.len() - off,
    {
        if off >= input.len() {
            // *left <= 0: nothing more, the last item in the stream.
            return SeqExtracted { result: Ok(None), consumed: off };
        }
        if input[off] != 0x1E {
            // A byte where a record separator was expected.
            return SeqExtracted { result: Err(EBADMSG), consumed: off };
        }
        // Consume the record separator; the record runs to the next one, or
        // (only when this is the end of the stream) to the end of the input.
        let q = off + 1;
        let end = match find_rs(input, q) {
            Some(e) => e,
            None =>
                if eol {
                    input.len()
                } else {
                    // Not terminated yet and more data may follow: wait,
                    // without consuming this record.
                    return SeqExtracted { result: Ok(None), consumed: off };
                },
        };
        assert(q <= end <= input.len());
        if has_nul_in(input, q, end) {
            return SeqExtracted { result: Err(EBADMSG), consumed: off };
        }
        if all_ws_in(input, q, end) {
            // An empty (whitespace-only) record: skip it and go on.
            assert(end >= q);
            off = end;
            continue;
        }
        // The record has no embedded NUL, so `parse` reads all of it (it
        // stops at the first NUL, which there is none of); trailing white
        // space, which upstream strips before parsing, `parse` ignores too.
        match parse(slice_subrange(input, q, end), flags).result {
            Ok(v) => {
                off = end;
                return SeqExtracted { result: Ok(Some(v)), consumed: off };
            },
            Err(code) => return SeqExtracted { result: Err(code), consumed: off },
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
    use super::*;

    fn roundtrip(text: &str) -> String {
        let p = parse(text.as_bytes(), 0);
        String::from_utf8(format(&p.result.unwrap(), 0).unwrap()).unwrap()
    }

    #[test]
    fn values() {
        assert_eq!(roundtrip(" [1, -2 ,\"a\\u00e9\\n\", true,null,{ \"k\" : [] }] "), "[1,-2,\"aé\\n\",true,null,{\"k\":[]}]");
        assert_eq!(roundtrip("18446744073709551615"), "18446744073709551615");
        assert_eq!(roundtrip("-9223372036854775808"), "-9223372036854775808");
        assert_eq!(roundtrip("\"\\ud83d\\ude00\""), "\"\u{1f600}\"");
        assert_eq!(roundtrip("1e999"), "null");
    }

    #[test]
    fn errors() {
        assert_eq!(parse(b"", 0), Parsed { result: Err(ENODATA), position: None });
        assert_eq!(parse(b"[1,]", 0).result, Err(EINVAL));
        assert_eq!(parse(b"{\"a\":1,\"a\":2}", 0).result, Err(ENOTUNIQ));
        assert_eq!(parse(b"\"\\uffff\"", 0).result, Err(EUCLEAN));
        assert_eq!(parse(b"[]", PARSE_MUST_BE_OBJECT).result, Err(EINVAL));
        assert_eq!(parse(b"\n\n  x", 0).position, Some((3, 3)));
        assert_eq!(format(&Variant::Null, FORMAT_OFF), Err(ENOEXEC));
    }

    #[test]
    fn pretty() {
        let v = parse(b"{\"a\":[1,{}],\"b\":\"x\"}", 0).result.unwrap();
        assert_eq!(
            String::from_utf8(format(&v, FORMAT_PRETTY).unwrap()).unwrap(),
            "{\n\t\"a\" : [\n\t\t1,\n\t\t{}\n\t],\n\t\"b\" : \"x\"\n}\n"
        );
    }

    /// The json-util dispatchers (L1.7, issue #313) driven through the
    /// public `dispatch()` over a one-field object `{"a": …}`. The oracle
    /// (`json_differential.rs`) is the real comparison; this pins the main
    /// branches without a v263 build.
    #[test]
    fn json_util_dispatchers() {
        // (handled-count-or-errno, Debug of the slot) for field "a".
        let run = |obj: &str, d: Dispatcher, flags: u32| -> (Result<i32, i32>, String) {
            let v = parse(obj.as_bytes(), 0).result.unwrap();
            let table =
                vec![DispatchField { name: b"a".to_vec(), typ: None, dispatcher: Some(d), flags: 0 }];
            let out = dispatch(&v, &table, flags);
            (out.result, format!("{:?}", out.slots[0]))
        };
        let slot = |s: Slot| format!("{s:?}");

        // string_non_empty: non-empty kept; empty and null -> NULL; non-string -> EINVAL.
        assert_eq!(run("{\"a\":\"hi\"}", Dispatcher::StringNonEmpty, 0), (Ok(1), slot(Slot::Str(Some(b"hi".to_vec())))));
        assert_eq!(run("{\"a\":\"\"}", Dispatcher::StringNonEmpty, 0), (Ok(1), slot(Slot::Str(None))));
        assert_eq!(run("{\"a\":null}", Dispatcher::StringNonEmpty, 0), (Ok(1), slot(Slot::Str(None))));
        assert_eq!(run("{\"a\":5}", Dispatcher::StringNonEmpty, 0).0, Err(EINVAL));

        // log_level: valid, out of range, null default/relax/strict.
        assert_eq!(run("{\"a\":5}", Dispatcher::LogLevel, 0), (Ok(1), slot(Slot::Int(5))));
        assert_eq!(run("{\"a\":8}", Dispatcher::LogLevel, 0).0, Err(EINVAL));
        assert_eq!(run("{\"a\":null}", Dispatcher::LogLevel, 0), (Ok(1), slot(Slot::Int(6))));
        assert_eq!(run("{\"a\":null}", Dispatcher::LogLevel, DISPATCH_RELAX), (Ok(1), slot(Slot::Int(-1))));
        assert_eq!(run("{\"a\":-3}", Dispatcher::LogLevel, DISPATCH_RELAX), (Ok(1), slot(Slot::Int(-1))));
        assert_eq!(run("{\"a\":null}", Dispatcher::LogLevel, DISPATCH_STRICT).0, Err(EINVAL));

        // address_family.
        assert_eq!(run("{\"a\":2}", Dispatcher::AddressFamily, 0), (Ok(1), slot(Slot::Int(2))));
        assert_eq!(run("{\"a\":10}", Dispatcher::AddressFamily, 0), (Ok(1), slot(Slot::Int(10))));
        assert_eq!(run("{\"a\":0}", Dispatcher::AddressFamily, 0).0, Err(ERANGE));
        assert_eq!(run("{\"a\":0}", Dispatcher::AddressFamily, DISPATCH_RELAX), (Ok(1), slot(Slot::Int(0))));
        assert_eq!(run("{\"a\":-1}", Dispatcher::AddressFamily, 0).0, Err(EINVAL));

        // ifindex.
        assert_eq!(run("{\"a\":3}", Dispatcher::Ifindex, 0), (Ok(1), slot(Slot::Int(3))));
        assert_eq!(run("{\"a\":0}", Dispatcher::Ifindex, 0).0, Err(EINVAL));
        assert_eq!(run("{\"a\":0}", Dispatcher::Ifindex, DISPATCH_RELAX), (Ok(1), slot(Slot::Int(0))));

        // job_id.
        assert_eq!(run("{\"a\":7}", Dispatcher::JobId, 0), (Ok(1), slot(Slot::U64(7))));
        assert_eq!(run("{\"a\":0}", Dispatcher::JobId, 0).0, Err(EINVAL));
        assert_eq!(run("{\"a\":null}", Dispatcher::JobId, 0), (Ok(1), slot(Slot::U64(0))));

        // yes_no_string.
        assert_eq!(run("{\"a\":\"yes\"}", Dispatcher::YesNoString, 0), (Ok(1), slot(Slot::Int(1))));
        assert_eq!(run("{\"a\":\"off\"}", Dispatcher::YesNoString, 0), (Ok(1), slot(Slot::Int(0))));
        assert_eq!(run("{\"a\":\"maybe\"}", Dispatcher::YesNoString, 0).0, Err(EINVAL));
        assert_eq!(run("{\"a\":null}", Dispatcher::YesNoString, 0), (Ok(1), slot(Slot::Int(-1))));

        // byte_array_iovec.
        assert_eq!(run("{\"a\":[1,2,255]}", Dispatcher::ByteArrayIovec, 0), (Ok(1), slot(Slot::Iovec(vec![1, 2, 255]))));
        assert_eq!(run("{\"a\":[256]}", Dispatcher::ByteArrayIovec, 0).0, Err(EINVAL));
        assert_eq!(run("{\"a\":null}", Dispatcher::ByteArrayIovec, 0), (Ok(1), slot(Slot::Iovec(Vec::new()))));

        // unhex / unbase64 iovecs.
        assert_eq!(
            run("{\"a\":\"deadbeef\"}", Dispatcher::UnhexIovec, 0),
            (Ok(1), slot(Slot::Iovec(vec![0xde, 0xad, 0xbe, 0xef])))
        );
        assert_eq!(run("{\"a\":\"abc\"}", Dispatcher::UnhexIovec, 0).0, Err(EPIPE));
        assert_eq!(run("{\"a\":\"deadbeef\"}", Dispatcher::UnhexIovec32, 0).0, Err(EINVAL));
        assert_eq!(run("{\"a\":\"aGVsbG8=\"}", Dispatcher::Unbase64Iovec, 0), (Ok(1), slot(Slot::Iovec(b"hello".to_vec()))));
        assert_eq!(run("{\"a\":\"!!!!\"}", Dispatcher::Unbase64Iovec, 0).0, Err(EINVAL));
    }

    fn nested(open: &str, close: &str, n: usize) -> Vec<u8> {
        (open.repeat(n) + "0" + &close.repeat(n)).into_bytes()
    }

    /// A value is dropped by a call for each level. Verus says nothing
    /// about the stack that takes; the limit on the levels has to keep it
    /// small. Half a megabyte is a quarter of what Rust gives a thread and
    /// a 16th of the usual main stack; with optimization less than 192 KiB
    /// do. Copying and comparing take more, but fit a thread.
    #[test]
    fn deepest_value_needs_little_stack() {
        for (open, close) in [("[", "]"), ("{\"a\":", "}")] {
            let text = nested(open, close, DEPTH_MAX);
            let run = move || {
                let v = parse(&text, 0).result.unwrap();
                assert_eq!(format(&v, 0).unwrap(), text);
                drop(v);
            };
            std::thread::Builder::new().stack_size(512 * 1024).spawn(run).unwrap().join().unwrap();
            assert_eq!(parse(&nested(open, close, DEPTH_MAX + 1), 0).result, Err(ELNRNG));
            let copy = || {
                let v = parse(&nested(open, close, DEPTH_MAX), 0).result.unwrap();
                assert!(v.clone() == v);
            };
            std::thread::scope(|s| s.spawn(copy).join().unwrap());
        }
        // Refused with the deepest value in hand.
        let mut text = nested("[", "]", DEPTH_MAX);
        text.push(b'x');
        let run = move || assert_eq!(parse(&text, 0).result, Err(EINVAL));
        std::thread::Builder::new().stack_size(512 * 1024).spawn(run).unwrap().join().unwrap();
    }
}
