# Properties of `json_stream`

The columns and the statuses are explained in [README.md](README.md).

This is the pure, buffer-level framing core of `json-stream.c`: cutting a
byte stream into JSON messages at the delimiter (`json_stream::cut_messages`,
the logic of `json_stream_read()` feeding `json_stream_parse()`) and turning
a value into the bytes that go on the wire (`json_stream::serialize_message`,
`json_stream_format_json()`). Verus proves only that neither panics; what
they return — the messages, the leftover and the wire bytes — is compared
with v263, which drives a real `JsonStream` on byte buffers, by
`json_differential.rs`. So there is one row here, for the delimiter length,
which is the single property stated in the code.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The framing delimiter's size is its own length in bytes, or 1 for the default single-NUL (varlink) delimiter — the empty slice here, a NULL `delimiter` in C — so it is never zero | code only | `json_stream::delimiter_size` | `json_stream::delimiter_size` | proved | not recorded |
