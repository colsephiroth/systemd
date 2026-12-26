// SPDX-License-Identifier: LGPL-2.1-or-later
//! Building a D-Bus message: the builder of systemd v263's
//! `src/libsystemd/sd-bus/bus-message.c`, as functions of the bytes it
//! lays out. The counterpart of [`crate::bus_message`], which parses and
//! reads; what this builds, that parses, and the values read back are the
//! ones put in.
//!
//! A [`Builder`] is made with one of [`Builder::new_method_call`],
//! [`Builder::new_method_return`], [`Builder::new_method_error`],
//! [`Builder::new_signal`] and [`Builder::new_signal_to`], which set the
//! header fields each message type carries (`sd_bus_message_new_*`). Then
//! [`Builder::append_basic`] writes a value of a basic type into the body,
//! [`Builder::open_container`] and [`Builder::close_container`] an array,
//! struct, variant or dict entry around values,
//! [`Builder::append_array`] a block of fixed-size values as an array, and
//! [`Builder::append_strv`] an array of strings. [`Builder::seal`] writes
//! the signature field and fixes the sizes, and [`Builder::into_blob`]
//! hands out the bytes, which are what the wire carries: 16-byte header,
//! the header fields padded to 8 bytes, then the body.
//!
//! The byte order is the builder's `big` flag: little-endian as upstream's
//! `BUS_NATIVE_ENDIAN` on a little-endian host, or big-endian (header byte
//! `B`, every integer, length and the padding they imply laid out
//! big-endian). Upstream's append path only ever marshals native-endian (a
//! big-endian message is produced by `bus_message_remarshal()` or received
//! off the wire), so a big-endian build has no native counterpart to
//! compare its bytes against; the reader of [`crate::bus_message`] reads
//! back what `big` wrote, with the matching `big` (the round-trip lemmas
//! `bus_wire::lemma_u*_round_trip`). The body of a message this builds has
//! one contiguous run of bytes; upstream keeps it in parts with zero-fill
//! padding parts, but `bus_message_get_blob()` concatenates them to the
//! same bytes.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! every sequence of calls:
//!
//! - nothing here panics: every index into the buffers is in bounds, no
//!   length or offset arithmetic overflows, and the recursion-free loops
//!   end; a body or header-fields section that would pass `UINT32_MAX` is
//!   refused (`-ENOMEM`, upstream's "poisoned");
//! - the invariant [`Builder::wf`] holds through every call: at most 128
//!   containers are open, each array's 4-byte length and its first element
//!   lie inside the body, and neither the body nor the header fields
//!   exceed `UINT32_MAX`.
//!
//! What follows v263 and not the D-Bus specification is the same as for the
//! reader; see [`crate::bus_message`]. This builder is partial: it writes
//! messages without file descriptors. The errno- and error-formatting
//! constructors are modelled with the error name and the already-formatted
//! message as arguments (upstream's `sd_bus_error_set*` does the `printf`
//! formatting and the errno-to-name translation, both outside
//! `bus-message.c`). `bus_message_remarshal()`, the file-descriptor type
//! and the memfd and iovec array paths are not here.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![forbid(unsafe_code)]
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::nonminimal_bool,
    clippy::needless_return,
    clippy::question_mark,
    clippy::len_zero,
    clippy::manual_map,
    clippy::single_match,
    clippy::byte_char_slices,
    clippy::needless_bool,
    clippy::if_same_then_else,
    clippy::collapsible_match,
    clippy::assign_op_pattern,
    clippy::type_complexity,
    clippy::needless_late_init,
    clippy::vec_init_then_push,
    clippy::manual_unwrap_or_default
)]

use sd_verified::bus_names::{interface_name_is_valid, member_name_is_valid, object_path_is_valid, service_name_is_valid};
use sd_verified::bus_signature::{alignment, element_length_at, is_basic, is_pair, is_single, is_valid, size};
use sd_verified::bus_wire::{align_to, pad_to, push_u16, push_u32, push_u64, set_u32};
#[cfg(verus_keep_ghost)]
use sd_verified::bus_wire::is_align;
use sd_verified::bytes::{append, range_eq, to_vec};
use sd_verified::utf8::utf8_valid;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const EPERM: i32 = 1;

pub const ENXIO: i32 = 6;

pub const ENOMEM: i32 = 12;

pub const EINVAL: i32 = 22;

pub const ERANGE: i32 = 34;

pub const EBADMSG: i32 = 74;

pub const EOPNOTSUPP: i32 = 95;

/// `sizeof(BusMessageHeader)`.
pub const HEADER_SIZE: usize = 16;

/// `BUS_CONTAINER_DEPTH`.
pub const CONTAINER_DEPTH: usize = 128;

/// The largest a body or the header fields may be: `UINT32_MAX`.
pub const U32_MAX: usize = 0xffff_ffff;

pub const METHOD_CALL: u8 = 1;

pub const METHOD_RETURN: u8 = 2;

pub const METHOD_ERROR: u8 = 3;

pub const SIGNAL: u8 = 4;

/// `SD_BUS_TYPE_STRUCT`.
pub const TYPE_STRUCT: u8 = b'r';

/// `SD_BUS_TYPE_DICT_ENTRY`.
pub const TYPE_DICT_ENTRY: u8 = b'e';

pub const TYPE_ARRAY: u8 = b'a';

pub const TYPE_VARIANT: u8 = b'v';

/// `BUS_MESSAGE_NO_REPLY_EXPECTED`.
pub const NO_REPLY_EXPECTED: u8 = 1;

/// A value handed to [`Builder::append_basic`]. For a number it is the
/// bits (a boolean is 0 or not 0, a double its bit pattern); for a string,
/// object path or signature the bytes without their NUL.
pub enum Arg<'a> {
    Num(u64),
    Str(&'a [u8]),
}

/// One basic value an [`append`](Builder::append) by a type string
/// consumes, owning its bytes so it can sit in a [`AppendArgs`] list (the
/// borrowing [`Arg`] cannot). `Num` is a number's bits (a boolean 0 or not
/// 0, a double its bit pattern); `Str` the bytes of a string, object path
/// or signature without their NUL.
pub enum AppendVal {
    Num(u64),
    Str(Vec<u8>),
}

/// The variable arguments an [`append`](Builder::append) by a type string
/// consumes, in place of the C `va_list` that `sd_bus_message_append()` and
/// `_appendv()` take. This is the writing twin of the reader's `ReadArgs`:
/// walking the type string, the writer asks for one `value` where C would
/// `va_arg()` a basic value to append, one `count` where C would
/// `va_arg(ap, unsigned)` the number of elements of an array, and one
/// `variant` where C would `va_arg(ap, const char*)` the contents of a
/// variant. The values are taken in the order the writer meets basic
/// types, the counts in the order it meets arrays, the variants in the
/// order it meets variants — the same order `sd_bus_message_append()`
/// reads its `va_list`.
pub struct AppendArgs {
    pub values: Vec<AppendVal>,
    pub vi: usize,
    pub counts: Vec<u32>,
    pub ci: usize,
    pub variants: Vec<Vec<u8>>,
    pub si: usize,
}

/// A fresh copy of a value in an [`AppendArgs`] list (indexing hands out a
/// reference; a value is owned, so its bytes are copied out).
fn clone_append_val(v: &AppendVal) -> (r: AppendVal) {
    match v {
        AppendVal::Num(n) => AppendVal::Num(*n),
        AppendVal::Str(s) => AppendVal::Str(to_vec(s.as_slice())),
    }
}

impl AppendArgs {
    pub fn new(values: Vec<AppendVal>, counts: Vec<u32>, variants: Vec<Vec<u8>>) -> AppendArgs {
        AppendArgs { values, vi: 0, counts, ci: 0, variants, si: 0 }
    }

    /// The next basic value to append; `EINVAL` if the plan runs out (a C
    /// caller would read undefined bytes off the stack).
    fn next_value(&mut self) -> (r: Result<AppendVal, i32>) {
        if self.vi < self.values.len() {
            let i = self.vi;
            self.vi = self.vi + 1;
            Ok(clone_append_val(&self.values[i]))
        } else {
            Err(EINVAL)
        }
    }

    /// The element count for the next array.
    fn next_count(&mut self) -> (r: Result<u32, i32>) {
        if self.ci < self.counts.len() {
            let v = self.counts[self.ci];
            self.ci = self.ci + 1;
            Ok(v)
        } else {
            Err(EINVAL)
        }
    }

    /// The contents signature for the next variant.
    fn next_variant(&mut self) -> (r: Result<Vec<u8>, i32>) {
        if self.si < self.variants.len() {
            let v = to_vec(self.variants[self.si].as_slice());
            self.si = self.si + 1;
            Ok(v)
        } else {
            Err(EINVAL)
        }
    }
}

/// A container being built: the top level (`enclosing` 0, with the
/// signature grown as values are appended) or one opened with
/// [`Builder::open_container`] (with the contents as its signature,
/// walked by `index`).
pub struct BuildContainer {
    /// 0 for the top level, `a`, `v`, `r` or `e`.
    pub enclosing: u8,
    pub signature: Vec<u8>,
    /// How far in `signature` building is. Stays 0 in an array.
    pub index: usize,
    /// For an array: where in the body its 4-byte length is.
    pub array_at: usize,
    /// For an array: where in the body its first element begins.
    pub element_start: usize,
}

/// A message under construction.
pub struct Builder {
    pub kind: u8,
    pub flags: u8,
    pub version: u8,
    /// The byte order of the integers and lengths on the wire: big-endian
    /// (header byte `B`) if set, else little-endian (`l`).
    pub big: bool,
    /// The serial, set at [`Builder::seal`].
    pub serial: u32,
    /// The header fields, 8-byte aligned field by field; without the
    /// final padding up to the body.
    pub fields: Vec<u8>,
    /// The body.
    pub body: Vec<u8>,
    /// The open containers, the top level first; never empty.
    pub cont: Vec<BuildContainer>,
    pub sealed: bool,
}

impl Builder {
    /// At most 128 containers are open; each array's length word and its
    /// first element lie in the body; the body and the header fields fit
    /// in a `u32`.
    pub open spec fn wf(&self) -> bool {
        &&& self.cont.len() >= 1
        &&& self.cont.len() <= CONTAINER_DEPTH
        &&& self.body.len() <= U32_MAX
        &&& self.fields.len() <= U32_MAX
        &&& forall|i: int|
            0 <= i < self.cont.len() ==> (#[trigger] self.cont[i].enclosing == b'a' ==> self.cont[i].array_at + 4
                <= self.body.len() && self.cont[i].element_start <= self.body.len())
    }

    /// `sd_bus_message_new()`: an empty message of this type, version 1,
    /// with the top-level container open. `big` is its byte order
    /// (upstream always `BUS_NATIVE_ENDIAN`, little-endian here).
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new partial
    fn new(kind: u8, flags: u8, big: bool) -> (r: Builder)
        ensures
            r.wf(),
            r.cont.len() == 1,
            r.kind == kind,
            r.big == big,
            !r.sealed,
    {
        let mut cont = Vec::new();
        cont.push(BuildContainer { enclosing: 0, signature: Vec::new(), index: 0, array_at: 0, element_start: 0 });
        Builder { kind, flags, version: 1, big, serial: 0, fields: Vec::new(), body: Vec::new(), cont, sealed: false }
    }

    /// Pads the header fields to 8 bytes before a field, returning its
    /// start, unless the fields would pass `UINT32_MAX`.
    fn fields_align(&mut self, add: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            final(self).sealed == old(self).sealed,
            r.is_ok() ==> final(self).fields.len() % 8 == 0 && final(self).fields.len() + add <= U32_MAX,
    {
        let base = match align_to(self.fields.len(), 8) {
            Some(v) => v,
            None => {
                return Err(ENOMEM);
            },
        };
        // `base + add` and `16 + base + add` must stay within a u32.
        if base > U32_MAX || add > U32_MAX - base {
            return Err(ENOMEM);
        }
        pad_to(&mut self.fields, 8);
        Ok(())
    }

    /// `message_append_field_string()`: the field `h`, a variant of type
    /// `t` (`s` or `o`) holding `s`.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_field_string partial
    fn append_field_string(&mut self, h: u8, t: u8, s: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            final(self).sealed == old(self).sealed,
    {
        if s.len() > U32_MAX {
            return Err(EINVAL);
        }
        // id byte + sig(1+1+1) + 4-byte length + string + NUL.
        let add = match s.len().checked_add(9) {
            Some(v) => v,
            None => {
                return Err(EINVAL);
            },
        };
        match self.fields_align(add) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let big = self.big;
        self.fields.push(h);
        self.fields.push(1);
        self.fields.push(t);
        self.fields.push(0);
        push_u32(&mut self.fields, s.len() as u32, big);
        append(&mut self.fields, s);
        self.fields.push(0);
        Ok(())
    }

    /// `message_append_field_signature()`: the field `h`, a variant of a
    /// signature holding `s`.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_field_signature partial
    fn append_field_signature(&mut self, h: u8, s: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            final(self).sealed == old(self).sealed,
    {
        if s.len() > 255 {
            return Err(EINVAL);
        }
        // id byte + sig(1+1+1) + 1-byte length + signature + NUL.
        let add = s.len() + 6;
        match self.fields_align(add) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        self.fields.push(h);
        self.fields.push(1);
        self.fields.push(b'g');
        self.fields.push(0);
        self.fields.push(s.len() as u8);
        append(&mut self.fields, s);
        self.fields.push(0);
        Ok(())
    }

    /// `message_append_field_uint32()`: the field `h`, a variant of a
    /// `u` holding `x`.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_field_uint32 tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c message_append_reply_cookie tested=bus_message_differential
    fn append_field_uint32(&mut self, h: u8, x: u32) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            final(self).sealed == old(self).sealed,
    {
        match self.fields_align(8) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let big = self.big;
        self.fields.push(h);
        self.fields.push(1);
        self.fields.push(b'u');
        self.fields.push(0);
        push_u32(&mut self.fields, x, big);
        Ok(())
    }

    /// `message_extend_body()` for a flat body: pads to `align` and
    /// refuses to grow past `UINT32_MAX`. The caller then appends exactly
    /// `sz` bytes. The array lengths are not updated here; they are set
    /// from the body when the array closes.
    fn body_align(&mut self, align: usize, sz: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
            is_align(align),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).fields@ == old(self).fields@,
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            final(self).sealed == old(self).sealed,
            final(self).body.len() >= old(self).body.len(),
            final(self).body@.subrange(0, old(self).body.len() as int) == old(self).body@,
            r.is_ok() ==> final(self).body.len() % align == 0 && final(self).body.len() + sz <= U32_MAX,
    {
        let base = match align_to(self.body.len(), align) {
            Some(v) => v,
            None => {
                return Err(ENOMEM);
            },
        };
        if base > U32_MAX || sz > U32_MAX - base {
            return Err(ENOMEM);
        }
        let ghost before = self.body@;
        pad_to(&mut self.body, align);
        assert(self.body@.subrange(0, before.len() as int) =~= before);
        Ok(())
    }

    /// The last (innermost) open container's index into `cont`.
    fn last(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r < self.cont.len(),
            r == self.cont.len() - 1,
    {
        self.cont.len() - 1
    }

    /// `message_append_basic()`: a value of a basic type. The signature of
    /// the enclosing container is verified, or at the top level grown.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_basic partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_basic partial
    pub fn append_basic(&mut self, t: u8, v: Arg) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            final(self).sealed == old(self).sealed,
            final(self).cont.len() == old(self).cont.len(),
    {
        if self.sealed {
            return Err(EPERM);
        }
        let big = self.big;
        // The type and the enclosing container's signature.
        let li = self.last();
        let in_array = self.cont[li].enclosing == b'a';
        if self.cont[li].index < self.cont[li].signature.len() {
            if self.cont[li].signature[self.cont[li].index] != t {
                return Err(ENXIO);
            }
        } else {
            if self.cont[li].enclosing != 0 {
                return Err(ENXIO);
            }
            self.cont[li].signature.push(t);
        }
        // The alignment, size and bytes of the value.
        match v {
            Arg::Str(s) => {
                if t == b's' {
                    if !utf8_valid(s) {
                        return Err(EINVAL);
                    }
                    let sz = match s.len().checked_add(5) {
                        Some(v) => v,
                        None => {
                            return Err(EINVAL);
                        },
                    };
                    if sz > U32_MAX {
                        return Err(EINVAL);
                    }
                    match self.body_align(4, sz) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, s.len() as u32, big);
                    append(&mut self.body, s);
                    self.body.push(0);
                } else if t == b'o' {
                    if !object_path_is_valid(s) {
                        return Err(EINVAL);
                    }
                    let sz = match s.len().checked_add(5) {
                        Some(v) => v,
                        None => {
                            return Err(EINVAL);
                        },
                    };
                    if sz > U32_MAX {
                        return Err(EINVAL);
                    }
                    match self.body_align(4, sz) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, s.len() as u32, big);
                    append(&mut self.body, s);
                    self.body.push(0);
                } else if t == b'g' {
                    if !is_valid(s, true) {
                        return Err(EINVAL);
                    }
                    if s.len() > 255 {
                        return Err(EINVAL);
                    }
                    match self.body_align(1, s.len() + 2) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    self.body.push(s.len() as u8);
                    append(&mut self.body, s);
                    self.body.push(0);
                } else {
                    return Err(EINVAL);
                }
            },
            Arg::Num(n) => {
                if t == b'y' {
                    match self.body_align(1, 1) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    self.body.push((n & 0xff) as u8);
                } else if t == b'b' {
                    match self.body_align(4, 4) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, if n != 0 {
                        1
                    } else {
                        0
                    }, big);
                } else if t == b'n' || t == b'q' {
                    match self.body_align(2, 2) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u16(&mut self.body, (n & 0xffff) as u16, big);
                } else if t == b'i' || t == b'u' {
                    match self.body_align(4, 4) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, (n & 0xffff_ffff) as u32, big);
                } else if t == b'x' || t == b't' || t == b'd' {
                    match self.body_align(8, 8) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u64(&mut self.body, n, big);
                } else {
                    // `h` (a file descriptor) and any invalid type.
                    return Err(EINVAL);
                }
            },
        }
        if !in_array {
            let li = self.last();
            match self.cont[li].index.checked_add(1) {
                Some(v) => {
                    self.cont[li].index = v;
                },
                None => {
                    return Err(ENOMEM);
                },
            }
        }
        Ok(())
    }

    /// Whether `contents` sits at `at` in `sig`.
    fn starts_with_at(sig: &[u8], at: usize, contents: &[u8]) -> (r: bool)
        ensures
            r ==> at + contents.len() <= sig.len(),
    {
        if at > sig.len() || contents.len() > sig.len() - at {
            return false;
        }
        range_eq(sig, at, contents, 0, contents.len())
    }

    /// `sd_bus_message_open_container()`: an array (`a`), variant (`v`),
    /// struct (`r`) or dict entry (`e`) holding `contents`.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_open_container partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_array partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_variant partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_struct partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_dict_entry partial
    pub fn open_container(&mut self, t: u8, contents: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            r.is_ok() ==> final(self).cont.len() == old(self).cont.len() + 1,
            r.is_err() ==> final(self).cont.len() == old(self).cont.len(),
    {
        if self.sealed {
            return Err(EPERM);
        }
        if self.cont.len() >= CONTAINER_DEPTH {
            return Err(ENOMEM);
        }
        let big = self.big;
        let li = self.last();
        let in_array = self.cont[li].enclosing == b'a';
        let l = contents.len();
        let mut array_at: usize = 0;
        let mut element_start: usize = 0;
        // Verify or grow the enclosing signature, and lay out the body.
        if t == TYPE_ARRAY {
            if !is_single(contents, true) {
                return Err(EINVAL);
            }
            if l == 0 {
                return Err(EINVAL);
            }
            if self.cont[li].index < self.cont[li].signature.len() {
                if self.cont[li].signature[self.cont[li].index] != b'a' {
                    return Err(ENXIO);
                }
                if !Self::starts_with_at(self.cont[li].signature.as_slice(), self.cont[li].index + 1, contents) {
                    return Err(ENXIO);
                }
            } else {
                if self.cont[li].enclosing != 0 {
                    return Err(ENXIO);
                }
                self.cont[li].signature.push(b'a');
                append(&mut self.cont[li].signature, contents);
            }
            let a = match alignment(contents[0]) {
                Some(a) => a,
                None => {
                    return Err(EINVAL);
                },
            };
            // The 4-byte length, then padding to the element alignment.
            match self.body_align(4, 4) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            array_at = self.body.len();
            push_u32(&mut self.body, 0, big);
            match self.body_align(a, 0) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            element_start = self.body.len();
        } else if t == TYPE_VARIANT {
            if !is_single(contents, false) {
                return Err(EINVAL);
            }
            if l > 0 && contents[0] == b'{' {
                return Err(EINVAL);
            }
            if self.cont[li].index < self.cont[li].signature.len() {
                if self.cont[li].signature[self.cont[li].index] != b'v' {
                    return Err(ENXIO);
                }
            } else {
                if self.cont[li].enclosing != 0 {
                    return Err(ENXIO);
                }
                self.cont[li].signature.push(b'v');
            }
            // A length byte, the signature and a NUL.
            if l > 255 {
                return Err(EINVAL);
            }
            match self.body_align(1, l + 2) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            self.body.push(l as u8);
            append(&mut self.body, contents);
            self.body.push(0);
        } else if t == TYPE_STRUCT || t == TYPE_DICT_ENTRY {
            if t == TYPE_STRUCT {
                if !is_valid(contents, false) {
                    return Err(EINVAL);
                }
            } else {
                if !is_pair(contents) {
                    return Err(EINVAL);
                }
                if !in_array {
                    return Err(ENXIO);
                }
            }
            let (open, close) = if t == TYPE_STRUCT {
                (b'(', b')')
            } else {
                (b'{', b'}')
            };
            if self.cont[li].index < self.cont[li].signature.len() {
                if self.cont[li].signature[self.cont[li].index] != open {
                    return Err(ENXIO);
                }
                if !Self::starts_with_at(self.cont[li].signature.as_slice(), self.cont[li].index + 1, contents) {
                    return Err(ENXIO);
                }
                if self.cont[li].index + 1 + l >= self.cont[li].signature.len() || self.cont[li].signature[self.cont[li].index
                    + 1 + l] != close {
                    return Err(ENXIO);
                }
            } else {
                if self.cont[li].enclosing != 0 {
                    return Err(ENXIO);
                }
                self.cont[li].signature.push(open);
                append(&mut self.cont[li].signature, contents);
                self.cont[li].signature.push(close);
            }
            match self.body_align(8, 0) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        } else {
            return Err(EINVAL);
        }
        // Advance the enclosing signature, unless it is an array.
        if !in_array {
            let li = self.last();
            let step = if t == TYPE_ARRAY {
                match 1usize.checked_add(l) {
                    Some(v) => v,
                    None => {
                        return Err(ENOMEM);
                    },
                }
            } else if t == TYPE_VARIANT {
                1
            } else {
                match 2usize.checked_add(l) {
                    Some(v) => v,
                    None => {
                        return Err(ENOMEM);
                    },
                }
            };
            match self.cont[li].index.checked_add(step) {
                Some(v) => {
                    self.cont[li].index = v;
                },
                None => {
                    return Err(ENOMEM);
                },
            }
        }
        let inner = BuildContainer {
            enclosing: t,
            signature: to_vec(contents),
            index: 0,
            array_at,
            element_start,
        };
        self.cont.push(inner);
        Ok(())
    }

    /// `sd_bus_message_close_container()`: the innermost container. For an
    /// array its declared length is written from the body.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_close_container partial
    pub fn close_container(&mut self) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
            r.is_ok() ==> final(self).cont.len() + 1 == old(self).cont.len(),
            r.is_err() ==> final(self).cont.len() == old(self).cont.len(),
    {
        if self.sealed {
            return Err(EPERM);
        }
        if self.cont.len() <= 1 {
            return Err(EINVAL);
        }
        let big = self.big;
        let li = self.last();
        if self.cont[li].enclosing != b'a' {
            if self.cont[li].index < self.cont[li].signature.len() {
                return Err(EINVAL);
            }
        } else {
            // The array's length is the bytes of its elements.
            let at = self.cont[li].array_at;
            let start = self.cont[li].element_start;
            // `wf` gives `at + 4 <= body.len()` and `start <= body.len()`.
            let len = self.body.len() - start;
            if len > U32_MAX {
                return Err(ENOMEM);
            }
            set_u32(&mut self.body, at, len as u32, big);
        }
        let _popped = self.cont.pop();
        Ok(())
    }

    /// `sd_bus_message_append_array()`: a block of fixed-size trivial
    /// values (`y`, `n`, `q`, `i`, `u`, `x`, `t`, `d`), already laid out
    /// in `data`, as an array. `data` must be whole elements.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_array partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_array_space partial
    pub fn append_array(&mut self, t: u8, data: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
    {
        if self.sealed {
            return Err(EPERM);
        }
        // Trivial types but not boolean.
        let k = match size(t) {
            Some(k) => k,
            None => {
                return Err(EINVAL);
            },
        };
        if t == b'b' || t == b's' || t == b'o' || t == b'g' || t == b'h' || t == b'v' {
            return Err(EINVAL);
        }
        if k == 0 || data.len() % k != 0 {
            return Err(EINVAL);
        }
        let one = [t];
        match self.open_container(TYPE_ARRAY, one.as_slice()) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let a = match alignment(t) {
            Some(a) => a,
            None => {
                return Err(EINVAL);
            },
        };
        match self.body_align(a, data.len()) {
            Ok(()) => {},
            Err(e) => {
                // A container is open; leave it so and report.
                return Err(e);
            },
        }
        append(&mut self.body, data);
        self.close_container()
    }

    /// `sd_bus_message_append_strv()`: an array of strings.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_strv partial
    pub fn append_strv(&mut self, list: &[Vec<u8>]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
    {
        if self.sealed {
            return Err(EPERM);
        }
        let s = [b's'];
        match self.open_container(TYPE_ARRAY, s.as_slice()) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let mut i: usize = 0;
        while i < list.len()
            invariant
                self.wf(),
                self.kind == old(self).kind,
                self.big == old(self).big,
                i <= list.len(),
            decreases list.len() - i,
        {
            match self.append_basic(b's', Arg::Str(list[i].as_slice())) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            i += 1;
        }
        self.close_container()
    }

    /// `sd_bus_message_append()`: append the sequence of values described
    /// by the type string `types`, taking each from `args` (see
    /// [`AppendArgs`]). Returns 1 on success (as upstream, for the empty
    /// type string too) or an `errno`. In C this is the variadic wrapper
    /// around `sd_bus_message_appendv()`; with the arguments handed over in
    /// an [`AppendArgs`] rather than a `va_list`, the two are the same call.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append tested=bus_message_differential
    pub fn append(&mut self, types: &[u8], args: &mut AppendArgs) -> (r: Result<i32, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        self.appendv(types, args)
    }

    /// `sd_bus_message_appendv()`: the worker [`append`](Builder::append)
    /// wraps.
    ///
    /// Upstream walks the type string with a home-grown stack (`BusTypeStack
    /// stack[BUS_CONTAINER_DEPTH]`, `type_stack_push`/`type_stack_pop`)
    /// because the state of a `va_list` is undefined once a function it was
    /// passed to returns, so the whole walk must stay in one stack frame.
    /// With the arguments in hand (an [`AppendArgs`], not a `va_list`) there
    /// is no such limit, so this recurses on the complex types, with the
    /// depth bounded as everywhere by the 128 open containers. The calls it
    /// makes on the message — `sd_bus_message_open_container`,
    /// `sd_bus_message_append_basic`, `sd_bus_message_close_container` —
    /// their order and their results are upstream's, so the bytes it lays
    /// out are byte-identical (the mirror image of the reader's `readv`).
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_appendv tested=bus_message_differential
    pub fn appendv(&mut self, types: &[u8], args: &mut AppendArgs) -> (r: Result<i32, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        // Upstream's assert_return(!m->sealed, -EPERM), before the walk.
        if self.sealed {
            return Err(EPERM);
        }
        match self.append_seq(types, args) {
            Ok(()) => Ok(1),
            Err(e) => Err(e),
        }
    }

    /// The body of [`appendv`](Builder::appendv) on one struct-contents
    /// signature: each complete type of `types` appended in turn, a
    /// container opened and closed around its contents. The counterpart of
    /// the reader's `read_seq`.
    fn append_seq(&mut self, types: &[u8], args: &mut AppendArgs) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r.is_ok() ==> final(self).cont.len() == old(self).cont.len(),
        decreases CONTAINER_DEPTH - old(self).cont.len(),
    {
        let mut i: usize = 0;
        while i < types.len()
            invariant
                i <= types.len(),
                self.wf(),
                self.cont.len() == old(self).cont.len(),
            decreases types.len() - i,
        {
            let t = types[i];
            let step: usize;
            if is_basic(t) {
                let v = match args.next_value() {
                    Ok(v) => v,
                    Err(e) => {
                        return Err(e);
                    },
                };
                // A number goes in as its bits, a string as its bytes; a
                // value whose kind does not fit the type is refused by
                // append_basic (-ENXIO/-EINVAL), as a wrong va_arg would be.
                let code = match v {
                    AppendVal::Num(n) => self.append_basic(t, Arg::Num(n)),
                    AppendVal::Str(s) => self.append_basic(t, Arg::Str(s.as_slice())),
                };
                match code {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                step = 1;
            } else if t == b'a' {
                let k = match element_length_at(types, i + 1, true, 0, 0) {
                    Some(k) => k,
                    None => {
                        return Err(EINVAL);
                    },
                };
                let s = slice_subrange(types, i + 1, i + 1 + k);
                // Upstream opens the array, then reads the element count:
                // on an open failure the count va_arg is not consumed.
                match self.open_container(TYPE_ARRAY, s) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                let count = match args.next_count() {
                    Ok(c) => c,
                    Err(e) => {
                        return Err(e);
                    },
                };
                let mut j: u32 = 0;
                while j < count
                    invariant
                        self.wf(),
                        self.cont.len() == old(self).cont.len() + 1,
                    decreases count - j,
                {
                    match self.append_seq(s, args) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    j = j + 1;
                }
                match self.close_container() {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                step = 1 + k;
            } else if t == b'v' {
                // The variant signature is read before the container is
                // opened (upstream's s = va_arg(ap, const char*)).
                let s = match args.next_variant() {
                    Ok(s) => s,
                    Err(e) => {
                        return Err(e);
                    },
                };
                match self.open_container(TYPE_VARIANT, s.as_slice()) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                match self.append_seq(s.as_slice(), args) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                match self.close_container() {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                step = 1;
            } else if t == b'(' || t == b'{' {
                let k = match element_length_at(types, i, true, 0, 0) {
                    Some(k) => k,
                    None => {
                        return Err(EINVAL);
                    },
                };
                if k < 2 {
                    return Err(ERANGE);
                }
                let s = slice_subrange(types, i + 1, i + k - 1);
                let x = if t == b'(' {
                    TYPE_STRUCT
                } else {
                    TYPE_DICT_ENTRY
                };
                match self.open_container(x, s) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                match self.append_seq(s, args) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                match self.close_container() {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
                step = k;
            } else {
                return Err(EINVAL);
            }
            i += step;
        }
        Ok(())
    }

    /// `sd_bus_message_seal()`: write the signature field (and, with file
    /// descriptors, the count — none here), then set the serial. No
    /// container may be open.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_seal partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_close_header partial
    pub fn seal(&mut self, cookie: u32) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).big == old(self).big,
    {
        if self.sealed {
            return Err(EPERM);
        }
        if self.cont.len() != 1 {
            return Err(EBADMSG);
        }
        if cookie == 0 {
            // v263 allows a 0 cookie here; its callers pass non-zero.
        }
        // The root signature, if any, as the signature field.
        if self.cont[0].signature.len() > 0 {
            let sig = to_vec(self.cont[0].signature.as_slice());
            match self.append_field_signature(8, sig.as_slice()) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        }
        self.serial = cookie;
        self.sealed = true;
        Ok(())
    }

    /// `sd_bus_message_new_method_call()`.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_call partial
    pub fn new_method_call(big: bool, dest: Option<&[u8]>, path: &[u8], iface: Option<&[u8]>, member: &[u8]) -> (r: Result<
        Builder,
        i32,
    >)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_CALL && b.big == big && !b.sealed,
    {
        match dest {
            Some(d) => {
                if !service_name_is_valid(d) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if !object_path_is_valid(path) {
            return Err(EINVAL);
        }
        match iface {
            Some(f) => {
                if !interface_name_is_valid(f) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if !member_name_is_valid(member) {
            return Err(EINVAL);
        }
        let mut m = Builder::new(METHOD_CALL, 0, big);
        match m.append_field_string(1, b'o', path) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(3, b's', member) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match iface {
            Some(f) => {
                match m.append_field_string(2, b's', f) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        match dest {
            Some(d) => {
                match m.append_field_string(6, b's', d) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        Ok(m)
    }

    /// `sd_bus_message_new_signal_to()`; `sd_bus_message_new_signal()`
    /// passes no destination.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_signal_to partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_signal partial
    pub fn new_signal_to(big: bool, dest: Option<&[u8]>, path: &[u8], iface: &[u8], member: &[u8]) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == SIGNAL && b.big == big && !b.sealed,
    {
        match dest {
            Some(d) => {
                if !service_name_is_valid(d) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if !object_path_is_valid(path) {
            return Err(EINVAL);
        }
        if !interface_name_is_valid(iface) {
            return Err(EINVAL);
        }
        if !member_name_is_valid(member) {
            return Err(EINVAL);
        }
        let mut m = Builder::new(SIGNAL, NO_REPLY_EXPECTED, big);
        match m.append_field_string(1, b'o', path) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(2, b's', iface) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(3, b's', member) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match dest {
            Some(d) => {
                match m.append_field_string(6, b's', d) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        Ok(m)
    }

    /// `sd_bus_message_new_signal()`.
    pub fn new_signal(big: bool, path: &[u8], iface: &[u8], member: &[u8]) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == SIGNAL && b.big == big && !b.sealed,
    {
        Builder::new_signal_to(big, None, path, iface, member)
    }

    /// `message_new_reply()` with `SD_BUS_MESSAGE_METHOD_RETURN`: the
    /// reply to a call whose cookie is `cookie`. The call's sender is not
    /// modelled, so no destination field is written.
    // port: src/libsystemd/sd-bus/bus-message.c message_new_reply partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_return partial
    pub fn new_method_return(big: bool, cookie: u32) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_RETURN && b.big == big && !b.sealed,
    {
        if cookie == 0 {
            return Err(EOPNOTSUPP);
        }
        let mut m = Builder::new(METHOD_RETURN, NO_REPLY_EXPECTED, big);
        match m.append_field_uint32(5, cookie) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        Ok(m)
    }

    /// The body an error reply shares: a `METHOD_ERROR` message with
    /// `NO_REPLY_EXPECTED` set, the reply-serial field (`message_append_reply_cookie()`,
    /// which casts the cookie to `u32`), an optional destination field
    /// (upstream's `bus->unique_name` for a synthetic error), the
    /// error-name field, and, if given, the message string in the body.
    /// `require_cookie` is the `cookie == 0 ==> -EOPNOTSUPP` of
    /// `message_new_reply()`; a synthetic error has no such check. (A
    /// private helper; the public constructors below carry the `// port:`
    /// lines.)
    fn error_reply(big: bool, cookie: u32, require_cookie: bool, dest: Option<&[u8]>, name: &[u8], message: Option<&[u8]>) -> (r: Result<
        Builder,
        i32,
    >)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && b.big == big && !b.sealed,
    {
        if require_cookie && cookie == 0 {
            return Err(EOPNOTSUPP);
        }
        // sd_bus_error_is_set(): a non-empty name.
        if name.len() == 0 {
            return Err(EINVAL);
        }
        let mut m = Builder::new(METHOD_ERROR, NO_REPLY_EXPECTED, big);
        match m.append_field_uint32(5, cookie) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        // The destination is not validated here: upstream writes
        // `bus->unique_name` (already a valid unique name) as is.
        match dest {
            Some(d) => {
                match m.append_field_string(6, b's', d) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        match m.append_field_string(4, b's', name) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match message {
            Some(msg) => {
                match m.append_basic(b's', Arg::Str(msg)) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        Ok(m)
    }

    /// `sd_bus_message_new_method_error()`: the error reply to a call
    /// whose cookie is `cookie`, with this error name and, if given, this
    /// message (a string written into the body). The call's sender is not
    /// modelled, so no destination field is written.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_error partial
    pub fn new_method_error(big: bool, cookie: u32, name: &[u8], message: Option<&[u8]>) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && b.big == big && !b.sealed,
    {
        Builder::error_reply(big, cookie, true, None, name, message)
    }

    /// `bus_message_new_synthetic_error()`: an error reply built without a
    /// call, for the error name and, if given, the message. `cookie` is
    /// not required to be non-zero. `dest` is upstream's `bus->unique_name`
    /// (written as the destination field when the bus has one); the sender
    /// upstream then sets is not a wire field of the built message.
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_new_synthetic_error partial
    pub fn new_synthetic_error(big: bool, cookie: u32, dest: Option<&[u8]>, name: &[u8], message: Option<&[u8]>) -> (r: Result<
        Builder,
        i32,
    >)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && b.big == big && !b.sealed,
    {
        Builder::error_reply(big, cookie, false, dest, name, message)
    }

    /// `sd_bus_message_new_method_errorf()`: like
    /// [`Builder::new_method_error`], with the `printf`-formatted message
    /// always present. Upstream's `sd_bus_error_setfv()` does the
    /// formatting; the already-formatted message is the argument here.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_errorf partial
    pub fn new_method_errorf(big: bool, cookie: u32, name: &[u8], message: &[u8]) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && b.big == big && !b.sealed,
    {
        Builder::error_reply(big, cookie, true, None, name, Some(message))
    }

    /// `sd_bus_message_new_method_errno()`: the error reply whose name and
    /// message come from an `errno` (or from a set error). The
    /// errno-to-name translation and the message are upstream's
    /// `sd_bus_error_set_errno()`, outside `bus-message.c`; the resulting
    /// name and message are the arguments here.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_errno partial
    pub fn new_method_errno(big: bool, cookie: u32, name: &[u8], message: Option<&[u8]>) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && b.big == big && !b.sealed,
    {
        Builder::error_reply(big, cookie, true, None, name, message)
    }

    /// `sd_bus_message_new_method_errnof()`: like
    /// [`Builder::new_method_errno`] with a `printf`-formatted message.
    /// The name and the formatted message (upstream's
    /// `sd_bus_error_set_errnofv()`) are the arguments here.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_errnof partial
    pub fn new_method_errnof(big: bool, cookie: u32, name: &[u8], message: &[u8]) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && b.big == big && !b.sealed,
    {
        Builder::error_reply(big, cookie, true, None, name, Some(message))
    }
}

} // verus!

// `set_u32_at` was removed: the array length word is now written through
// `bus_wire::set_u32`, which takes the byte order.

// The final assembly only concatenates the buffers the verified code
// built; it decides nothing.
impl Builder {
    /// The bytes on the wire: the 16-byte header, the header fields padded
    /// to 8 bytes, then the body. Call after [`Builder::seal`].
    pub fn into_blob(self) -> Vec<u8> {
        let fields_size = self.fields.len() as u32;
        let body_size = self.body.len() as u32;
        // The 32-bit fields of the header follow the message's byte order,
        // the same order the verified code wrote the fields and the body.
        let u32_bytes = |v: u32| if self.big { v.to_be_bytes() } else { v.to_le_bytes() };
        let mut out = Vec::with_capacity(HEADER_SIZE + self.fields.len() + 8 + self.body.len());
        out.push(if self.big { b'B' } else { b'l' });
        out.push(self.kind);
        out.push(self.flags);
        out.push(self.version);
        out.extend_from_slice(&u32_bytes(body_size));
        out.extend_from_slice(&u32_bytes(self.serial));
        out.extend_from_slice(&u32_bytes(fields_size));
        out.extend_from_slice(&self.fields);
        while out.len() % 8 != 0 {
            out.push(0);
        }
        out.extend_from_slice(&self.body);
        out
    }

    /// The root signature built so far.
    pub fn signature(&self) -> &[u8] {
        match self.cont.first() {
            Some(root) => &root.signature,
            None => &[],
        }
    }

    /// How many containers are open (the top level included).
    pub fn depth(&self) -> usize {
        self.cont.len()
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, clippy::unwrap_used)]
mod tests {
    use super::*;

    fn call() -> Builder {
        Builder::new_method_call(false, None, b"/", None, b"x").expect("base method call")
    }

    #[test]
    fn empty_signature_appends_nothing() {
        // sd_bus_message_append(m, "") returns 1 and lays out no body.
        let mut b = call();
        let mut args = AppendArgs::new(Vec::new(), Vec::new(), Vec::new());
        assert_eq!(b.appendv(b"", &mut args), Ok(1));
        assert_eq!(b.signature(), b"");
    }

    #[test]
    fn append_on_a_sealed_message_is_eperm() {
        let mut b = call();
        b.seal(1).expect("seal");
        let mut args = AppendArgs::new(vec![AppendVal::Num(1)], Vec::new(), Vec::new());
        assert_eq!(b.appendv(b"u", &mut args), Err(EPERM));
    }

    #[test]
    fn running_out_of_values_is_einval() {
        // A C caller would read undefined bytes off the stack; the model
        // refuses instead.
        let mut b = call();
        let mut args = AppendArgs::new(Vec::new(), Vec::new(), Vec::new());
        assert_eq!(b.appendv(b"u", &mut args), Err(EINVAL));
    }

    #[test]
    fn running_out_of_array_counts_is_einval() {
        let mut b = call();
        let mut args = AppendArgs::new(Vec::new(), Vec::new(), Vec::new());
        assert_eq!(b.appendv(b"au", &mut args), Err(EINVAL));
    }

    #[test]
    fn running_out_of_variant_signatures_is_einval() {
        let mut b = call();
        let mut args = AppendArgs::new(Vec::new(), Vec::new(), Vec::new());
        assert_eq!(b.appendv(b"v", &mut args), Err(EINVAL));
    }

    #[test]
    fn a_value_of_the_wrong_kind_is_refused() {
        // A number where a string is wanted (or the reverse) is refused by
        // append_basic, as a wrong va_arg would be.
        let mut b = call();
        let mut args = AppendArgs::new(vec![AppendVal::Num(1)], Vec::new(), Vec::new());
        assert!(b.appendv(b"s", &mut args).is_err());
    }

    #[test]
    fn a_nested_message_matches_piece_by_piece() {
        // Appending by a type string lays out the same bytes as opening the
        // containers and appending the values by hand.
        let mut by_string = call();
        let mut args = AppendArgs::new(
            vec![AppendVal::Num(7), AppendVal::Str(b"hi".to_vec()), AppendVal::Num(9)],
            vec![1],
            Vec::new(),
        );
        assert_eq!(by_string.appendv(b"a(is)u", &mut args), Ok(1));
        by_string.seal(1).expect("seal");

        let mut by_hand = call();
        by_hand.open_container(TYPE_ARRAY, b"(is)").expect("open array");
        by_hand.open_container(TYPE_STRUCT, b"is").expect("open struct");
        by_hand.append_basic(b'i', Arg::Num(7)).expect("i");
        by_hand.append_basic(b's', Arg::Str(b"hi")).expect("s");
        by_hand.close_container().expect("close struct");
        by_hand.close_container().expect("close array");
        by_hand.append_basic(b'u', Arg::Num(9)).expect("u");
        by_hand.seal(1).expect("seal");

        assert_eq!(by_string.into_blob(), by_hand.into_blob());
    }
}
