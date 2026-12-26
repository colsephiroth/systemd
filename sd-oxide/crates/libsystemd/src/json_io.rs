// SPDX-License-Identifier: LGPL-2.1-or-later
//! The I/O entry points of sd-json that read a file into a buffer and then
//! hand it to the pure parser in `sd_verified::json`. The parsing,
//! formatting and the value type all live there and are checked by Verus;
//! only the reading of a file is here, in safe `std` code, because it
//! touches the file system.
//!
//! Ported: [`parse_file`], which reads a path and parses it, the owned
//! analog of upstream's `sd_json_parse_file(f = NULL, …)` →
//! `sd_json_parse_file_at(AT_FDCWD, …)`. Upstream attaches the path as the
//! value's *source* (`sd_json_parse_with_source`); the pure value type has
//! no per-value source position (that machinery is deferred, see the
//! module docs of `sd_verified::json`), so the source name is dropped and
//! the result is exactly what [`sd_verified::json::parse`] returns for the
//! same bytes. Upstream reads the whole file with `read_full_stream()`
//! asking for no size, which refuses a file that has an embedded NUL byte
//! with `-EBADMSG` (there would be no telling how much was read);
//! [`parse_file`] makes the same check before parsing.
//!
//! Deferred, reported on issue #312:
//!
//! - `sd_json_parse_fd()` and the `dir_fd` form of
//!   `sd_json_parse_file_at()`: reading a file descriptor cleanly (dup,
//!   reopen, `fdopen`) needs `unsafe` that would belong in an edge module;
//!   the path form here needs none.
//! - `json_source_*` reference counting and the per-value source position
//!   (`json_variant_{set,copy,get}_source`, `print_source`): C-object
//!   machinery with no clean owned analog, like the variant reference
//!   count.
//!
//! Compared byte for byte with v263 by
//! `crates/libsystemd/tests/json_differential.rs` (the `parsefile`
//! command of `tools/oracle/json-oracle.c`).

use std::path::Path;

use sd_verified::json::{self, Parsed};

/// `EIO`, the errno reported when a file cannot be read and the operating
/// system gives no more specific one.
const EIO: i32 = 5;

/// `EBADMSG`, returned for a file with an embedded NUL byte, as upstream's
/// `read_full_stream()` does when no size is wanted.
const EBADMSG: i32 = 74;

/// `sd_json_parse_file(f = NULL, path, flags, …)`: read the whole file at
/// `path` and parse it with `flags`. A read error is returned as the
/// positive errno upstream's `read_full_file_full()` would return; a file
/// with an embedded NUL gives `EBADMSG`. The bytes, once read, go through
/// the same parser as [`sd_verified::json::parse`], so the value, the
/// error set and the stop position match it exactly.
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_file tested=json_differential
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_file_at partial
pub fn parse_file(path: &Path, flags: u32) -> Parsed {
    match std::fs::read(path) {
        Ok(bytes) if bytes.contains(&0) => Parsed { result: Err(EBADMSG), position: None },
        Ok(bytes) => json::parse(&bytes, flags),
        Err(e) => Parsed { result: Err(e.raw_os_error().unwrap_or(EIO)), position: None },
    }
}
