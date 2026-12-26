// SPDX-License-Identifier: LGPL-2.1-or-later
//! The pure, buffer-level framing core of systemd v263's
//! `src/libsystemd/sd-json/json-stream.c`: cutting a byte stream into
//! length-delimited JSON messages, and turning a value back into the bytes
//! that go on the wire. This is the transport's framing only, with no
//! socket, no file descriptor passing, no peer credentials, no event loop
//! and no timers: everything in `json-stream.c` that needs a system call
//! or `sd-event` (which is not ported) is left to the consumer and is out
//! of this module.
//!
//! What is here, and the upstream function each follows:
//!
//! - [`delimiter_size`] is `json_stream_delimiter_size()`: the length of
//!   the framing delimiter, which is 1 for the default single-NUL
//!   delimiter (an empty slice here, as a NULL `delimiter` in C) and the
//!   delimiter's own length otherwise;
//! - [`phase_is_reading`] is `phase_is_reading()`: the pure predicate over
//!   the consumer's [`Phase`] that the socket/event decisions rest on;
//! - [`cut_messages`] is the message-cutting logic of `json_stream_read()`
//!   feeding `json_stream_parse()`: a complete input buffer in, the JSON
//!   messages it holds out, with whatever trailing bytes are left after the
//!   last delimiter. It cuts at the delimiter exactly as `json_stream_parse()`
//!   does (`memmem()` for the delimiter, then [`json::parse`] of the bytes
//!   before it as a NUL-terminated string, with `PARSE_MUST_BE_OBJECT`),
//!   and, like it, drops the rest of the buffer at the first parse error;
//! - [`serialize_message`] is `json_stream_format_json()`: a value is
//!   formatted with [`json::format`] (flags 0) and the delimiter appended
//!   (or, for the NUL delimiter, the trailing NUL kept), giving the bytes
//!   `json_stream_write()` would send, with the `buffer_max` limit checked.
//!
//! All of it sits in `verus!` and is checked by [Verus]: nothing here
//! panics (every index is in bounds, no arithmetic overflows, every loop
//! ends). Correctness — that the messages, the leftover and the wire bytes
//! are those of v263 — is proved against a real v263 `JsonStream` driven on
//! byte buffers by `crates/libsystemd/tests/json_differential.rs` through
//! `tools/oracle/json-oracle.c`.
//!
//! The delimiter is a C string in `json-stream.c`, so it holds no embedded
//! NUL; an explicit delimiter is given here as a non-empty `&[u8]` without
//! a NUL, the default NUL framing (`delimiter == NULL`, varlink) as the
//! empty slice.
//!
//! Out of scope, needing the parts of `json-stream.c` that are not pure
//! framing: all the socket, fd-passing (SCM_RIGHTS), peer-credential
//! (`SO_PEERCRED`/pidfd), `sd-event` and timer machinery, and the output
//! queue (its reason to exist is fd-to-message boundaries, which only the
//! fd-passing path needs).
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(clippy::indexing_slicing, clippy::len_zero, clippy::needless_return, clippy::question_mark)]

use crate::bytes::to_vec;
use crate::json::{self, Variant};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `ENOBUFS`: the wire bytes would push the output buffer past its limit.
pub const ENOBUFS: i32 = 105;

/// The length of the framing delimiter, in bytes: 1 for the empty slice
/// (the single-NUL varlink delimiter, a NULL `delimiter` in C) and the
/// delimiter's own length otherwise. Mirrors C's `strlen_ptr(s->delimiter)
/// ?: 1`, where a NULL or empty delimiter both give 1.
pub open spec fn delim_size_spec(delim: Seq<u8>) -> int {
    if delim.len() == 0 {
        1
    } else {
        delim.len() as int
    }
}

/// `json_stream_delimiter_size()`: `strlen_ptr(s->delimiter) ?: 1`. The
/// empty slice stands for a NULL delimiter (the single NUL byte of varlink
/// framing).
// port: src/libsystemd/sd-json/json-stream.c json_stream_delimiter_size tested=json_differential
pub fn delimiter_size(delim: &[u8]) -> (r: usize)
    ensures
        r == delim_size_spec(delim@),
        r >= 1,
{
    if delim.len() == 0 {
        1
    } else {
        delim.len()
    }
}

/// What the consumer's high-level state machine is currently doing, as
/// `json-stream.h`'s `JsonStreamPhase`. The stream itself holds no phase;
/// it queries the consumer for it. Only the pure predicate
/// [`phase_is_reading`] over this enum is ported here.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// `JSON_STREAM_PHASE_READING`
    Reading,
    /// `JSON_STREAM_PHASE_AWAITING_REPLY`
    AwaitingReply,
    /// `JSON_STREAM_PHASE_IDLE_CLIENT`
    IdleClient,
    /// `JSON_STREAM_PHASE_PENDING_OUTPUT`
    PendingOutput,
    /// `JSON_STREAM_PHASE_SERVER_IDLE`
    ServerIdle,
    /// `JSON_STREAM_PHASE_SERVER_READING`
    ServerReading,
    /// `JSON_STREAM_PHASE_OTHER`
    Other,
}

/// `phase_is_reading()`: the phases that mean "we want POLLIN and would
/// lose if the read side died" — `READING`, `AWAITING_REPLY`,
/// `SERVER_IDLE` and `SERVER_READING`.
// port: src/libsystemd/sd-json/json-stream.c phase_is_reading
pub fn phase_is_reading(p: Phase) -> (r: bool) {
    matches!(
        p,
        Phase::Reading | Phase::AwaitingReply | Phase::ServerIdle | Phase::ServerReading
    )
}

/// Whether `delim` (the single NUL byte for the empty slice) occurs in
/// `buffer` starting exactly at `i`. The caller guarantees the delimiter
/// fits at `i`.
fn matches_at(buffer: &[u8], i: usize, delim: &[u8]) -> (r: bool)
    requires
        i + delim_size_spec(delim@) <= buffer.len(),
{
    if delim.len() == 0 {
        // The varlink NUL delimiter: a single NUL byte.
        assert(delim_size_spec(delim@) == 1);
        buffer[i] == 0
    } else {
        assert(delim_size_spec(delim@) == delim.len());
        let mut k = 0;
        while k < delim.len()
            invariant
                k <= delim.len(),
                i + delim.len() <= buffer.len(),
            decreases delim.len() - k,
        {
            if buffer[i + k] != delim[k] {
                return false;
            }
            k += 1;
        }
        true
    }
}

/// The index in `buffer`, at or after `start`, where the next delimiter
/// begins, or `None` if there is none — `memmem()` of `json_stream_parse()`,
/// over the single NUL byte for the empty (varlink) delimiter.
fn find_delim(buffer: &[u8], start: usize, delim: &[u8]) -> (r: Option<usize>)
    requires
        start <= buffer.len(),
    ensures
        r matches Some(e) ==> start <= e && e + delim_size_spec(delim@) <= buffer.len(),
{
    let dsz = delimiter_size(delim);
    if buffer.len() < dsz {
        return None;
    }
    let last = buffer.len() - dsz;
    let mut i = start;
    while i <= last
        invariant
            start <= i,
            i <= buffer.len(),
            dsz == delim_size_spec(delim@),
            dsz >= 1,
            last + dsz == buffer.len(),
            last < buffer.len(),
        decreases buffer.len() - i,
    {
        if matches_at(buffer, i, delim) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// What [`cut_messages`] found in a buffer: the JSON messages, in order,
/// and the bytes left after the last delimiter.
///
/// Each message is a parse result. A message is an error exactly where
/// `json_stream_parse()` would return that errno; it ends the cutting, and
/// then `leftover` is empty, because `json_stream_parse()` drops the whole
/// buffer on a parse failure.
#[verifier::external_derive]
#[derive(Debug)]
pub struct Framed {
    /// The messages cut from the buffer, in order. A trailing `Err` is the
    /// parse failure that stopped the cutting.
    pub messages: Vec<Result<Variant, i32>>,
    /// The bytes after the last delimiter, not yet a complete message
    /// (empty after a parse failure).
    pub leftover: Vec<u8>,
}

/// The message-cutting of `json_stream_read()` + `json_stream_parse()` over
/// a complete input buffer: repeatedly find the delimiter, parse the bytes
/// before it as a JSON object (with `PARSE_MUST_BE_OBJECT`, up to the first
/// NUL, as a C string), and continue past it, until no delimiter is left.
/// The bytes after the last delimiter are the leftover. A parse failure
/// ends the cutting and drops the leftover, exactly as `json_stream_parse()`
/// resets the buffer on an unrecoverable parse error.
///
/// `delim` is the delimiter's bytes, or the empty slice for the single-NUL
/// varlink delimiter.
// port: src/libsystemd/sd-json/json-stream.c json_stream_parse partial
pub fn cut_messages(buffer: &[u8], delim: &[u8]) -> (r: Framed)
{
    let dsz = delimiter_size(delim);
    let mut messages: Vec<Result<Variant, i32>> = Vec::new();
    let mut pos: usize = 0;
    while pos <= buffer.len()
        invariant
            pos <= buffer.len(),
            dsz == delim_size_spec(delim@),
            dsz >= 1,
        decreases buffer.len() - pos,
    {
        match find_delim(buffer, pos, delim) {
            None => {
                let leftover = to_vec(slice_subrange(buffer, pos, buffer.len()));
                return Framed { messages, leftover };
            },
            Some(e) => {
                // `json_stream_parse()` hands `begin` to `sd_json_parse()`
                // as a NUL-terminated string; [`json::parse`] likewise stops
                // at the first NUL, so the bytes up to the delimiter are the
                // message. For a non-NUL delimiter C overwrites the first
                // delimiter byte with NUL first; the slice ends there either
                // way.
                let msg = json::parse(slice_subrange(buffer, pos, e), json::PARSE_MUST_BE_OBJECT);
                match msg.result {
                    Ok(v) => {
                        messages.push(Ok(v));
                        pos = e + dsz;
                    },
                    Err(code) => {
                        messages.push(Err(code));
                        return Framed { messages, leftover: Vec::new() };
                    },
                }
            },
        }
    }
    // Unreachable: a buffer with no delimiter returns through the `None`
    // arm above. Return the leftover for totality.
    let leftover = to_vec(slice_subrange(buffer, pos, buffer.len()));
    Framed { messages, leftover }
}

/// `json_stream_format_json()`: the bytes `json_stream_write()` would send
/// for `v`. The value is formatted with [`json::format`] (flags 0) and then
/// the delimiter is appended — for the NUL (varlink) delimiter, the empty
/// slice, the trailing NUL `sd_json_variant_format()` already places is
/// kept, i.e. a single NUL byte is appended. The result is refused with
/// `ENOBUFS` when it would not fit in `buffer_max` (the stream's output
/// buffer being empty here, as on the enqueue fast path).
// port: src/libsystemd/sd-json/json-stream.c json_stream_format_json partial
pub fn serialize_message(v: &Variant, delim: &[u8], buffer_max: usize) -> (r: Result<Vec<u8>, i32>)
{
    let mut text = match json::format(v, 0) {
        Ok(t) => t,
        Err(code) => return Err(code),
    };
    let dsz = delimiter_size(delim);
    // output_buffer_size (0 here) + sz + dsz > buffer_max  ->  -ENOBUFS.
    match text.len().checked_add(dsz) {
        Some(total) => {
            if total > buffer_max {
                return Err(ENOBUFS);
            }
        },
        None => return Err(ENOBUFS),
    }
    if delim.len() == 0 {
        // Keep the trailing NUL of the formatted text (varlink framing).
        text.push(0u8);
    } else {
        text.extend_from_slice(delim);
    }
    Ok(text)
}

} // verus!

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
    use super::*;
    use crate::json::Variant;

    #[test]
    fn delimiter_size_matches_strlen_or_one() {
        assert_eq!(delimiter_size(b""), 1); // NULL / varlink
        assert_eq!(delimiter_size(b"\n"), 1);
        assert_eq!(delimiter_size(b"\r\n"), 2);
        assert_eq!(delimiter_size(b";;;"), 3);
    }

    #[test]
    fn phase_is_reading_truth_table() {
        // Matches the IN_SET() of json-stream.c's phase_is_reading().
        assert!(phase_is_reading(Phase::Reading));
        assert!(phase_is_reading(Phase::AwaitingReply));
        assert!(phase_is_reading(Phase::ServerIdle));
        assert!(phase_is_reading(Phase::ServerReading));
        assert!(!phase_is_reading(Phase::IdleClient));
        assert!(!phase_is_reading(Phase::PendingOutput));
        assert!(!phase_is_reading(Phase::Other));
    }

    #[test]
    fn cut_nul_delimited() {
        // Two varlink messages then a partial third.
        let buf = b"{\"a\":1}\0{\"b\":2}\0{\"c\"";
        let f = cut_messages(buf, b"");
        assert_eq!(f.messages.len(), 2);
        assert!(matches!(f.messages[0], Ok(Variant::Object(_))));
        assert!(matches!(f.messages[1], Ok(Variant::Object(_))));
        assert_eq!(f.leftover, b"{\"c\"");
    }

    #[test]
    fn cut_crlf_delimited() {
        let buf = b"{}\r\n{\"x\":true}\r\n";
        let f = cut_messages(buf, b"\r\n");
        assert_eq!(f.messages.len(), 2);
        assert!(f.leftover.is_empty());
    }

    #[test]
    fn cut_stops_on_parse_error_and_drops_rest() {
        // First message good, second is not an object -> MUST_BE_OBJECT
        // fails, the rest is dropped.
        let buf = b"{}\0[1,2]\0{}\0";
        let f = cut_messages(buf, b"");
        assert_eq!(f.messages.len(), 2);
        assert!(f.messages[0].is_ok());
        assert!(f.messages[1].is_err());
        assert!(f.leftover.is_empty());
    }

    #[test]
    fn cut_empty_message_is_enodata() {
        // Two consecutive NUL delimiters -> empty message -> ENODATA.
        let buf = b"\0";
        let f = cut_messages(buf, b"");
        assert_eq!(f.messages.len(), 1);
        assert_eq!(f.messages[0], Err(json::ENODATA));
    }

    #[test]
    fn cut_no_delimiter_is_all_leftover() {
        let buf = b"{\"a\":1}";
        let f = cut_messages(buf, b"");
        assert!(f.messages.is_empty());
        assert_eq!(f.leftover, buf);
    }

    #[test]
    fn serialize_nul_appends_nul() {
        let v = Variant::Object(vec![Variant::String(b"a".to_vec()), Variant::Unsigned(1)]);
        let wire = serialize_message(&v, b"", 16 * 1024 * 1024).unwrap();
        assert_eq!(&wire[wire.len() - 1..], b"\0");
        assert_eq!(&wire[..wire.len() - 1], b"{\"a\":1}");
    }

    #[test]
    fn serialize_crlf_appends_delimiter() {
        let v = Variant::Object(vec![]);
        let wire = serialize_message(&v, b"\r\n", 16 * 1024 * 1024).unwrap();
        assert_eq!(wire, b"{}\r\n");
    }

    #[test]
    fn serialize_over_limit_is_enobufs() {
        let v = Variant::Object(vec![]);
        // "{}" is 2 bytes + 1 NUL = 3; a max of 2 is too small.
        assert_eq!(serialize_message(&v, b"", 2), Err(ENOBUFS));
    }
}
