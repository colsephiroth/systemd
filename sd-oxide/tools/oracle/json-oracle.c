/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* What systemd v263 answers, for the differential test of the JSON layer
 * (crates/sd-verified/src/json.rs): this program is linked against the
 * libsystemd-shared of a v263 build and prints what the sd-json functions
 * return for each command read from standard input, one line a command.
 * The test computes the same lines from the Rust and compares.
 *
 *   parse FLAGS STRING
 *
 * FLAGS are the sd_json_parse_flags_t as a decimal number. STRING is
 * bytes in hex after an "x", or "-" for NULL. The answer is the return
 * value and what is left in reterr_line and reterr_column, which are set
 * to 4242 before the call; then, for a value, what
 * sd_json_variant_format() returns for each set of flags below, with the
 * text in hex. The flag sets include SD_JSON_FORMAT_COLOR; main() sets
 * SYSTEMD_COLORS=16 so colours are on and fixed.
 *
 *   parsefile FLAGS STRING
 *
 * Like parse, but the bytes are written to a temporary file and read back
 * with sd_json_parse_file(), to exercise the file-reading path.
 *
 *   continue FLAGS STRING
 *
 * Parse one value at a time with sd_json_parse_continue(): for each, the
 * byte offset it started at, the return value, the stop line/column, and
 * the value formatted with flags 0. Stops at the first error or 64 values.
 *
 * The accessor and constructor commands (L1.2, issue #308) build a variant
 * and then print a fixed battery of accessor results with dump_variant():
 *
 *   accparse FLAGS STRING KEY   parse STRING with FLAGS, then the battery
 *   new_null                    sd_json_variant_new_null()
 *   new_bool B                  sd_json_variant_new_boolean(B)
 *   new_int DECIMAL             sd_json_variant_new_integer()
 *   new_uint DECIMAL            sd_json_variant_new_unsigned()
 *   new_real BITS16             sd_json_variant_new_real(), BITS16 the 16
 *                               hex digits of the double's bits
 *   new_hex STRING              sd_json_variant_new_hex() over the bytes
 *   new_id128 STRING            sd_json_variant_new_id128(), 16 bytes
 *   new_uuid STRING             sd_json_variant_new_uuid(), 16 bytes
 *   new_array_bytes STRING      sd_json_variant_new_array_bytes()
 *   new_array_strv N S1..SN     sd_json_variant_new_array_strv(), each Si
 *                               "x" and hex, the NUL-terminated byte string
 *   new_base64 STRING           sd_json_variant_new_base64() over the bytes
 *   new_base32hex STRING        sd_json_variant_new_base32hex()
 *   new_octescape STRING        sd_json_variant_new_octescape()
 *
 * KEY is "x" and hex (a key to look up with sd_json_variant_by_key) or "-".
 *
 * The decoder commands parse a JSON text and run a decoder on the result:
 *
 *   unhex STRING                sd_json_variant_unhex() of the parsed value
 *   unbase64 STRING             sd_json_variant_unbase64() of it
 *
 * STRING is "x" and hex of the JSON text. The answer is "r=N:" and, when
 * N is non-negative, the decoded bytes in hex.
 *
 * The recursive variant operations (L1.2, issue #308), each over parsed
 * JSON texts given as "x" and hex:
 *
 *   norm STRING                 sd_json_variant_is_normalized()
 *   sort STRING                 sd_json_variant_sort(), the status and the
 *                               formatted result
 *   equal STRING_A STRING_B     sd_json_variant_equal()
 *   find STRING_HAY STRING_N    sd_json_variant_find(), found-flag and, if
 *                               found, the formatted element
 *   new_array N S1..SN          sd_json_variant_new_array() over the parsed
 *                               elements, the status and formatted result
 *
 * (sd_json_variant_normalize() is not compared; see do_tree_op().)
 *
 * The variant-changing operations (L1.3, issue #309), each making a new
 * variant. V, VALUE, M and ELEM are "x" and hex of a JSON text; FIELD and
 * each Ki are "x" and hex of a (NUL-free) byte string. The answer is
 * "<cmd> r=<status>" and, when the status is non-negative, the formatted
 * result as "<len>:<hex>".
 *
 *   set_field V FIELD VALUE        sd_json_variant_set_field()
 *   set_fieldb V FIELD VALUE       sd_json_variant_set_fieldb(), VALUE built
 *                                  with SD_JSON_BUILD_VARIANT
 *   set_field_string V FIELD S     sd_json_variant_set_field_string(), S a
 *                                  byte string ("x" and hex)
 *   set_field_int V FIELD DECIMAL  sd_json_variant_set_field_integer()
 *   set_field_uint V FIELD DECIMAL sd_json_variant_set_field_unsigned()
 *   set_field_bool V FIELD B       sd_json_variant_set_field_boolean()
 *   set_field_id128 V FIELD ID     sd_json_variant_set_field_id128(), 16 bytes
 *   set_field_uuid V FIELD ID      sd_json_variant_set_field_uuid(), 16 bytes
 *   set_field_strv V FIELD N S1..  sd_json_variant_set_field_strv()
 *   merge V M                      sd_json_variant_merge_object()
 *   mergeb V M                     sd_json_variant_merge_objectb()
 *   append V ELEM                  sd_json_variant_append_array()
 *   append_nodup V ELEM            sd_json_variant_append_array_nodup()
 *   appendb V ELEM                 sd_json_variant_append_arrayb()
 *   filter V N K1..KN              sd_json_variant_filter(), N keys to remove
 *
 * The json-stream framing commands (L1.8, issue #314) drive a real
 * JsonStream on a byte buffer, with no socket or event loop:
 *
 *   framein DELIM BUFFER   Feed BUFFER into a JsonStream through a memfd
 *                          (read()/json_stream_parse() loop) with the
 *                          framing delimiter DELIM, and print the cut
 *                          messages and the leftover:
 *                            framein r=<term> n=<k> <m1> .. <mk> leftover=<len>:<hex>
 *                          <term> is 0 on a clean cut or the negative errno
 *                          of the parse that stopped it; <k> the number of
 *                          complete messages; each <mi> the message
 *                          formatted with flags 0 as "<len>:<hex>"; the
 *                          leftover is the bytes after the last delimiter
 *                          (empty after a parse error).
 *
 *   frameout DELIM TEXT    Parse TEXT (flags 0) into a variant, enqueue it
 *                          on a JsonStream with delimiter DELIM, and print
 *                          the bytes json_stream_write() would send:
 *                            frameout r=<r> wire=<len>:<hex>
 *                          or "frameout parse=<r>" if TEXT does not parse.
 *
 * DELIM is "x" and hex of the delimiter's bytes (a C string, no NUL), or
 * "-" for the default single-NUL (varlink) delimiter. BUFFER and TEXT are
 * "x" and hex.
 *
 * The json-util.c JSON-SEQ extractor (L1.7, issue #313):
 *
 *   seqextract EOL BUFFER   Extract JSON values from BUFFER, a 0x1E-prefixed
 *                           RFC 7464 (JSON-SEQ) stream, by calling
 *                           json_seq_extract() in a loop until it stops:
 *                             seqextract r=<term> n=<k> <m1> .. <mk> leftover=<len>:<hex>
 *                           EOL is "0" or "1" (whether the buffer holds the
 *                           end of the stream). <term> is 0 when extraction
 *                           stops cleanly (end of stream, or an incomplete
 *                           record when EOL is 0), else the negative errno
 *                           that stopped it; <k> the number of values; each
 *                           <mi> the value formatted with flags 0 as
 *                           "<len>:<hex>"; the leftover is the bytes
 *                           json_seq_extract() did not consume.
 *
 * BUFFER is "x" and hex (it may hold embedded NUL bytes).
 */

#include <errno.h>
#include <ffi.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/uio.h>
#include <unistd.h>

#include "sd-id128.h"
#include "sd-json.h"

#include "in-addr-util.h"
#include "json-stream.h"
#include "json-util.h"
#include "log.h"
#include "log-assert-critical.h"

static int unhex(char c) {
        if (c >= '0' && c <= '9')
                return c - '0';
        if (c >= 'a' && c <= 'f')
                return c - 'a' + 10;
        return -1;
}

/* "x" and hex digits: the bytes, NUL-terminated and the length in *ret_n;
 * "-" or NULL: NULL. */
static char* arg_bytes_n(const char *a, size_t *ret_n) {
        size_t n;
        char *out;

        if (!a || a[0] != 'x')
                return NULL;
        n = strlen(a + 1) / 2;
        out = malloc(n + 1);
        if (!out)
                exit(3);
        for (size_t i = 0; i < n; i++)
                out[i] = (char) (unhex(a[1 + 2*i]) << 4 | unhex(a[2 + 2*i]));
        out[n] = 0;
        if (ret_n)
                *ret_n = n;
        return out;
}

static char* arg_bytes(const char *a) {
        return arg_bytes_n(a, NULL);
}

static const sd_json_format_flags_t format_flags[] = {
        0,
        SD_JSON_FORMAT_NEWLINE,
        SD_JSON_FORMAT_PRETTY,
        SD_JSON_FORMAT_SSE,
        SD_JSON_FORMAT_SEQ,
        SD_JSON_FORMAT_PRETTY|SD_JSON_FORMAT_NEWLINE|SD_JSON_FORMAT_SSE|SD_JSON_FORMAT_SEQ,
        SD_JSON_FORMAT_OFF|SD_JSON_FORMAT_PRETTY,
        /* Colours: main() sets SYSTEMD_COLORS=16, so colors_enabled() is
         * true and ansi_green()/ansi_highlight_blue() emit the base-16
         * sequences. The Rust formats COLOR the same way. */
        SD_JSON_FORMAT_COLOR,
        SD_JSON_FORMAT_COLOR|SD_JSON_FORMAT_PRETTY,
        SD_JSON_FORMAT_COLOR|SD_JSON_FORMAT_NEWLINE,
};

static void do_parse(const char *flags, const char *a) {
        char *s = arg_bytes(a);
        unsigned line = 4242, column = 4242;
        sd_json_variant *v = NULL;
        int r;

        r = sd_json_parse(s, (sd_json_parse_flags_t) strtoul(flags, NULL, 10), &v, &line, &column);
        printf("parse r=%d line=%u col=%u", r, line, column);
        if (r >= 0)
                for (size_t i = 0; i < sizeof(format_flags) / sizeof(format_flags[0]); i++) {
                        char *t = NULL;
                        int k;

                        k = sd_json_variant_format(v, format_flags[i], &t);
                        printf(" %u=%d:", (unsigned) format_flags[i], k);
                        for (int j = 0; j < k; j++)
                                printf("%02x", (unsigned char) t[j]);
                        free(t);
                }
        putchar('\n');
        sd_json_variant_unref(v);
        free(s);
}

/* parsefile FLAGS STRING: write STRING's bytes to a temporary file and
 * parse it with sd_json_parse_file(), then the same battery do_parse
 * prints. Exercises the file-reading path; the source filename is NULL, so
 * the formatted output matches do_parse for the same bytes. */
static void do_parsefile(const char *flags, const char *a) {
        size_t n = 0;
        char *s = arg_bytes_n(a, &n);
        unsigned line = 4242, column = 4242;
        sd_json_variant *v = NULL;
        FILE *f;
        int r;

        f = tmpfile();
        if (!f)
                exit(3);
        if (s && n > 0)
                fwrite(s, 1, n, f);
        rewind(f);

        r = sd_json_parse_file(f, NULL, (sd_json_parse_flags_t) strtoul(flags, NULL, 10), &v, &line, &column);
        printf("parsefile r=%d line=%u col=%u", r, line, column);
        if (r >= 0)
                for (size_t i = 0; i < sizeof(format_flags) / sizeof(format_flags[0]); i++) {
                        char *t = NULL;
                        int k;

                        k = sd_json_variant_format(v, format_flags[i], &t);
                        printf(" %u=%d:", (unsigned) format_flags[i], k);
                        for (int j = 0; j < k; j++)
                                printf("%02x", (unsigned char) t[j]);
                        free(t);
                }
        putchar('\n');
        sd_json_variant_unref(v);
        fclose(f);
        free(s);
}

/* continue FLAGS STRING: parse one value at a time from STRING with
 * sd_json_parse_continue(), reporting for each the byte offset it started
 * at, the return value, the stop line/column and the value formatted with
 * flags 0. Stops at the first error or after 64 values. STRING is expected
 * to be free of NUL bytes (a C string). */
static void do_continue(const char *flags, const char *a) {
        char *s = arg_bytes(a);
        sd_json_parse_flags_t fl = (sd_json_parse_flags_t) strtoul(flags, NULL, 10);
        const char *p = s;

        printf("continue");
        for (int iter = 0; iter < 64 && p; iter++) {
                const char *start = p;
                unsigned line = 4242, column = 4242;
                sd_json_variant *v = NULL;
                int r;

                r = sd_json_parse_continue(&p, fl, &v, &line, &column);
                printf(" |off=%ld r=%d line=%u col=%u", (long) (start - s), r, line, column);
                if (r >= 0) {
                        char *t = NULL;
                        int k = sd_json_variant_format(v, 0, &t);

                        printf(" =%d:", k);
                        for (int j = 0; j < k; j++)
                                printf("%02x", (unsigned char) t[j]);
                        free(t);
                }
                sd_json_variant_unref(v);
                if (r < 0)
                        break;
        }
        putchar('\n');
        free(s);
}

static const char* type_name(sd_json_variant_type_t t) {
        switch (t) {
        case SD_JSON_VARIANT_STRING:   return "string";
        case SD_JSON_VARIANT_INTEGER:  return "integer";
        case SD_JSON_VARIANT_UNSIGNED: return "unsigned";
        case SD_JSON_VARIANT_REAL:     return "real";
        case SD_JSON_VARIANT_NUMBER:   return "number";
        case SD_JSON_VARIANT_BOOLEAN:  return "boolean";
        case SD_JSON_VARIANT_ARRAY:    return "array";
        case SD_JSON_VARIANT_OBJECT:   return "object";
        case SD_JSON_VARIANT_NULL:     return "null";
        default:                       return "invalid";
        }
}

/* Format v with flag 0 as "<len>:<hex>". */
static void print_fmt0(sd_json_variant *v) {
        char *t = NULL;
        int k = sd_json_variant_format(v, 0, &t);
        printf("%d:", k);
        for (int j = 0; j < k && k >= 0; j++)
                printf("%02x", (unsigned char) t[j]);
        free(t);
}

static void print_hex(const char *s) {
        for (; *s; s++)
                printf("%02x", (unsigned char) *s);
}

/* The accessor battery. key is a lookup key ("x"+hex) or NULL. */
static void dump_variant(sd_json_variant *v, const char *key) {
        double dd;
        uint64_t bits;
        const char *s;
        char **l = NULL;
        int sr;

        printf(" type=%s", type_name(sd_json_variant_type(v)));
        printf(" null=%d", !!sd_json_variant_is_null(v));
        printf(" bool=%d", !!sd_json_variant_is_boolean(v));
        printf(" int=%d", !!sd_json_variant_is_integer(v));
        printf(" uint=%d", !!sd_json_variant_is_unsigned(v));
        printf(" real=%d", !!sd_json_variant_is_real(v));
        printf(" num=%d", !!sd_json_variant_is_number(v));
        printf(" str=%d", !!sd_json_variant_is_string(v));
        printf(" arr=%d", !!sd_json_variant_is_array(v));
        printf(" obj=%d", !!sd_json_variant_is_object(v));
        printf(" neg=%d", !!sd_json_variant_is_negative(v));
        printf(" barr=%d", !!sd_json_variant_is_blank_array(v));
        printf(" bobj=%d", !!sd_json_variant_is_blank_object(v));
        printf(" n=%zu", sd_json_variant_elements(v));
        printf(" i=%" PRId64, sd_json_variant_integer(v));
        printf(" u=%" PRIu64, sd_json_variant_unsigned(v));
        dd = sd_json_variant_real(v);
        memcpy(&bits, &dd, sizeof bits);
        printf(" d=%016" PRIx64, bits);
        printf(" b=%d", !!sd_json_variant_boolean(v));
        s = sd_json_variant_string(v);
        if (s) {
                printf(" s=");
                print_hex(s);
        } else
                printf(" s=-");
        printf(" sorted=%d", !!sd_json_variant_is_sorted(v));

        sr = sd_json_variant_strv(v, &l);
        printf(" strv=%d", sr);
        if (sr >= 0) {
                printf(":");
                for (char **i = l; *i; i++) {
                        if (i != l)
                                printf(",");
                        print_hex(*i);
                }
        }
        if (l) {
                for (char **i = l; *i; i++)
                        free(*i);
                free(l);
        }

        printf(" fmt=");
        print_fmt0(v);

        printf(" idx=");
        size_t n = sd_json_variant_elements(v);
        if (n == 0)
                printf("-");
        else
                for (size_t i = 0; i < n; i++) {
                        if (i != 0)
                                printf("|");
                        print_fmt0(sd_json_variant_by_index(v, i));
                }

        printf(" key=");
        if (key && key[0] == 'x') {
                char *k = arg_bytes(key);
                sd_json_variant *w = sd_json_variant_by_key(v, k);
                if (w)
                        print_fmt0(w);
                else
                        printf("-");
                free(k);
        } else
                printf("-");

        putchar('\n');
}

static void do_accparse(const char *flags, const char *a, const char *key) {
        char *s = arg_bytes(a);
        unsigned line = 4242, column = 4242;
        sd_json_variant *v = NULL;
        int r;

        r = sd_json_parse(s, (sd_json_parse_flags_t) strtoul(flags, NULL, 10), &v, &line, &column);
        printf("acc r=%d", r);
        if (r >= 0)
                dump_variant(v, key);
        else
                putchar('\n');
        sd_json_variant_unref(v);
        free(s);
}

/* Build an sd_id128_t from the 16 bytes of a "x"+hex argument. */
static sd_id128_t arg_id128(const char *a) {
        sd_id128_t id = {};
        size_t n = 0;
        char *b = arg_bytes_n(a, &n);
        if (b)
                memcpy(id.bytes, b, n < 16 ? n : 16);
        free(b);
        return id;
}

static void do_ctor(char **argv, int argc) {
        const char *cmd = argv[0];
        sd_json_variant *v = NULL;
        int r = -EINVAL;

        if (strcmp(cmd, "new_null") == 0)
                r = sd_json_variant_new_null(&v);
        else if (strcmp(cmd, "new_bool") == 0 && argc >= 2)
                r = sd_json_variant_new_boolean(&v, (int) strtol(argv[1], NULL, 10));
        else if (strcmp(cmd, "new_int") == 0 && argc >= 2)
                r = sd_json_variant_new_integer(&v, (int64_t) strtoll(argv[1], NULL, 10));
        else if (strcmp(cmd, "new_uint") == 0 && argc >= 2)
                r = sd_json_variant_new_unsigned(&v, (uint64_t) strtoull(argv[1], NULL, 10));
        else if (strcmp(cmd, "new_real") == 0 && argc >= 2) {
                uint64_t bits = strtoull(argv[1], NULL, 16);
                double d;
                memcpy(&d, &bits, sizeof d);
                r = sd_json_variant_new_real(&v, d);
        } else if (strcmp(cmd, "new_hex") == 0 && argc >= 2) {
                size_t n = 0;
                char *b = arg_bytes_n(argv[1], &n);
                r = sd_json_variant_new_hex(&v, b, n);
                free(b);
        } else if (strcmp(cmd, "new_id128") == 0 && argc >= 2) {
                r = sd_json_variant_new_id128(&v, arg_id128(argv[1]));
        } else if (strcmp(cmd, "new_uuid") == 0 && argc >= 2) {
                r = sd_json_variant_new_uuid(&v, arg_id128(argv[1]));
        } else if (strcmp(cmd, "new_array_bytes") == 0 && argc >= 2) {
                size_t n = 0;
                char *b = arg_bytes_n(argv[1], &n);
                r = sd_json_variant_new_array_bytes(&v, b, n);
                free(b);
        } else if (strcmp(cmd, "new_base64") == 0 && argc >= 2) {
                size_t n = 0;
                char *b = arg_bytes_n(argv[1], &n);
                r = sd_json_variant_new_base64(&v, b, n);
                free(b);
        } else if (strcmp(cmd, "new_base32hex") == 0 && argc >= 2) {
                size_t n = 0;
                char *b = arg_bytes_n(argv[1], &n);
                r = sd_json_variant_new_base32hex(&v, b, n);
                free(b);
        } else if (strcmp(cmd, "new_octescape") == 0 && argc >= 2) {
                size_t n = 0;
                char *b = arg_bytes_n(argv[1], &n);
                r = sd_json_variant_new_octescape(&v, b, n);
                free(b);
        } else if (strcmp(cmd, "new_array_strv") == 0 && argc >= 2) {
                int cnt = (int) strtol(argv[1], NULL, 10);
                char **l = calloc((size_t) cnt + 1, sizeof(char*));
                if (!l)
                        exit(3);
                int ok = 1;
                for (int i = 0; i < cnt; i++) {
                        if (2 + i >= argc) { ok = 0; break; }
                        l[i] = arg_bytes(argv[2 + i]);
                        if (!l[i]) { ok = 0; break; }
                }
                if (ok)
                        r = sd_json_variant_new_array_strv(&v, l);
                for (int i = 0; i < cnt; i++)
                        free(l[i]);
                free(l);
        }

        printf("ctor r=%d", r);
        if (r >= 0)
                dump_variant(v, NULL);
        else
                putchar('\n');
        sd_json_variant_unref(v);
}

/* Parse the JSON text in a (flags 0), or NULL on failure. */
static sd_json_variant* parse_arg(const char *a, int *ret_r) {
        char *s = arg_bytes(a);
        sd_json_variant *v = NULL;
        int r = sd_json_parse(s, 0, &v, NULL, NULL);
        free(s);
        if (ret_r)
                *ret_r = r;
        return v;
}

/* is_normalized / sort of a parsed value. (normalize is not compared: its
 * unconditional qsort of m/2 pairs orders non-string array elements by
 * pointer address via json_cmp_strings(), which a pointerless model cannot
 * reproduce.) */
static void do_tree_op(const char *cmd, const char *a) {
        int pr;
        sd_json_variant *v = parse_arg(a, &pr);
        if (pr < 0) {
                printf("%s perr=%d\n", cmd, pr);
                return;
        }
        if (strcmp(cmd, "norm") == 0)
                printf("norm v=%d\n", !!sd_json_variant_is_normalized(v));
        else {
                int r = sd_json_variant_sort(&v);
                printf("sort r=%d ", r);
                print_fmt0(v);
                putchar('\n');
        }
        sd_json_variant_unref(v);
}

/* equal / find over two parsed values. */
static void do_pair_op(const char *cmd, const char *a, const char *b) {
        int ra, rb;
        sd_json_variant *va = parse_arg(a, &ra);
        sd_json_variant *vb = parse_arg(b, &rb);
        if (ra < 0 || rb < 0)
                printf("%s perr\n", cmd);
        else if (strcmp(cmd, "equal") == 0)
                printf("equal r=%d\n", !!sd_json_variant_equal(va, vb));
        else {
                sd_json_variant *w = sd_json_variant_find(va, vb);
                printf("find %d ", !!w);
                if (w)
                        print_fmt0(w);
                putchar('\n');
        }
        sd_json_variant_unref(va);
        sd_json_variant_unref(vb);
}

/* new_array over N parsed values. */
static void do_new_array(char **argv, int argc) {
        int n = argc >= 2 ? (int) strtol(argv[1], NULL, 10) : 0;
        sd_json_variant **a = calloc((size_t) n + 1, sizeof(sd_json_variant*));
        if (!a)
                exit(3);
        int ok = 1;
        for (int i = 0; i < n; i++) {
                int r;
                if (2 + i >= argc) { ok = 0; break; }
                a[i] = parse_arg(argv[2 + i], &r);
                if (r < 0) { ok = 0; break; }
        }
        if (ok) {
                sd_json_variant *v = NULL;
                int r = sd_json_variant_new_array(&v, a, (size_t) n);
                printf("new_array r=%d ", r);
                if (r >= 0)
                        print_fmt0(v);
                putchar('\n');
                sd_json_variant_unref(v);
        } else
                printf("new_array perr\n");
        for (int i = 0; i < n; i++)
                sd_json_variant_unref(a[i]);
        free(a);
}

/* Parse the JSON text in a, then run a decoder on the result. */
static void do_decode(const char *cmd, const char *a) {
        char *s = arg_bytes(a);
        sd_json_variant *v = NULL;
        void *data = NULL;
        size_t size = 0;
        int r;

        r = sd_json_parse(s, 0, &v, NULL, NULL);
        if (r < 0) {
                printf("%s perr=%d\n", cmd, r);
                free(s);
                return;
        }
        if (strcmp(cmd, "unhex") == 0)
                r = sd_json_variant_unhex(v, &data, &size);
        else
                r = sd_json_variant_unbase64(v, &data, &size);
        printf("%s r=%d:", cmd, r);
        if (r >= 0)
                for (size_t i = 0; i < size; i++)
                        printf("%02x", ((const unsigned char*) data)[i]);
        putchar('\n');
        free(data);
        sd_json_variant_unref(v);
        free(s);
}

/* Print the status and, when non-negative, the formatted value of a variant
 * operation: "<cmd> r=<status> <len>:<hex>" on success, "<cmd> r=<status>"
 * on error. Matches op_line() in the Rust test. */
static void print_op_result(const char *cmd, int r, sd_json_variant *v) {
        if (r >= 0) {
                printf("%s r=%d ", cmd, r);
                print_fmt0(v);
        } else
                printf("%s r=%d", cmd, r);
        putchar('\n');
}

/* sd_json_variant_set_field() over a parsed value and a parsed field value. */
static void do_set_field(const char *a_v, const char *a_field, const char *a_val) {
        int rv, rval;
        sd_json_variant *v = parse_arg(a_v, &rv);
        sd_json_variant *val = parse_arg(a_val, &rval);
        char *field = arg_bytes(a_field);
        if (rv < 0 || rval < 0 || !field)
                printf("set_field perr\n");
        else {
                int r = sd_json_variant_set_field(&v, field, val);
                print_op_result("set_field", r, v);
        }
        sd_json_variant_unref(v);
        sd_json_variant_unref(val);
        free(field);
}

/* sd_json_variant_set_fieldb() with the value built from a pre-parsed variant
 * via SD_JSON_BUILD_VARIANT: the vararg builder's variant case. */
static void do_set_fieldb(const char *a_v, const char *a_field, const char *a_val) {
        int rv, rval;
        sd_json_variant *v = parse_arg(a_v, &rv);
        sd_json_variant *val = parse_arg(a_val, &rval);
        char *field = arg_bytes(a_field);
        if (rv < 0 || rval < 0 || !field)
                printf("set_fieldb perr\n");
        else {
                int r = sd_json_variant_set_fieldb(&v, field, SD_JSON_BUILD_VARIANT(val));
                print_op_result("set_fieldb", r, v);
        }
        sd_json_variant_unref(v);
        sd_json_variant_unref(val);
        free(field);
}

/* The typed set_field_* commands: the value is built from a typed argument. */
static void do_set_field_typed(char **argv, int argc) {
        const char *cmd = argv[0];
        int rv;
        sd_json_variant *v = argc >= 2 ? parse_arg(argv[1], &rv) : NULL;
        char *field = argc >= 3 ? arg_bytes(argv[2]) : NULL;
        int r = -EINVAL;

        if (argc < 4 || rv < 0 || !field) {
                printf("%s perr\n", cmd);
                goto done;
        }

        if (strcmp(cmd, "set_field_string") == 0) {
                char *s = arg_bytes(argv[3]);
                r = sd_json_variant_set_field_string(&v, field, s);
                free(s);
        } else if (strcmp(cmd, "set_field_int") == 0)
                r = sd_json_variant_set_field_integer(&v, field, (int64_t) strtoll(argv[3], NULL, 10));
        else if (strcmp(cmd, "set_field_uint") == 0)
                r = sd_json_variant_set_field_unsigned(&v, field, (uint64_t) strtoull(argv[3], NULL, 10));
        else if (strcmp(cmd, "set_field_bool") == 0)
                r = sd_json_variant_set_field_boolean(&v, field, (int) strtol(argv[3], NULL, 10));
        else if (strcmp(cmd, "set_field_id128") == 0)
                r = sd_json_variant_set_field_id128(&v, field, arg_id128(argv[3]));
        else if (strcmp(cmd, "set_field_uuid") == 0)
                r = sd_json_variant_set_field_uuid(&v, field, arg_id128(argv[3]));
        else if (strcmp(cmd, "set_field_strv") == 0) {
                int cnt = (int) strtol(argv[3], NULL, 10);
                char **l = calloc((size_t) cnt + 1, sizeof(char*));
                if (!l)
                        exit(3);
                int ok = 1;
                for (int i = 0; i < cnt; i++) {
                        if (4 + i >= argc) { ok = 0; break; }
                        l[i] = arg_bytes(argv[4 + i]);
                        if (!l[i]) { ok = 0; break; }
                }
                if (ok)
                        r = sd_json_variant_set_field_strv(&v, field, l);
                for (int i = 0; i < cnt; i++)
                        free(l[i]);
                free(l);
                if (!ok) {
                        printf("%s perr\n", cmd);
                        goto done;
                }
        }

        print_op_result(cmd, r, v);
done:
        sd_json_variant_unref(v);
        free(field);
}

/* sd_json_variant_merge_object() / _merge_objectb() over two parsed values. */
static void do_merge(const char *cmd, const char *a_v, const char *a_m) {
        int rv, rm;
        sd_json_variant *v = parse_arg(a_v, &rv);
        sd_json_variant *m = parse_arg(a_m, &rm);
        if (rv < 0 || rm < 0)
                printf("%s perr\n", cmd);
        else if (strcmp(cmd, "mergeb") == 0) {
                int r = sd_json_variant_merge_objectb(&v, SD_JSON_BUILD_VARIANT(m));
                print_op_result(cmd, r, v);
        } else {
                int r = sd_json_variant_merge_object(&v, m);
                print_op_result(cmd, r, v);
        }
        sd_json_variant_unref(v);
        sd_json_variant_unref(m);
}

/* sd_json_variant_append_array() / _nodup() / _appendb() over parsed values. */
static void do_append(const char *cmd, const char *a_v, const char *a_e) {
        int rv, re;
        sd_json_variant *v = parse_arg(a_v, &rv);
        sd_json_variant *e = parse_arg(a_e, &re);
        if (rv < 0 || re < 0)
                printf("%s perr\n", cmd);
        else if (strcmp(cmd, "append_nodup") == 0) {
                int r = sd_json_variant_append_array_nodup(&v, e);
                print_op_result(cmd, r, v);
        } else if (strcmp(cmd, "appendb") == 0) {
                int r = sd_json_variant_append_arrayb(&v, SD_JSON_BUILD_VARIANT(e));
                print_op_result(cmd, r, v);
        } else {
                int r = sd_json_variant_append_array(&v, e);
                print_op_result(cmd, r, v);
        }
        sd_json_variant_unref(v);
        sd_json_variant_unref(e);
}

/* sd_json_variant_filter() over a parsed object and a list of keys. */
static void do_filter(char **argv, int argc) {
        int rv;
        sd_json_variant *v = argc >= 2 ? parse_arg(argv[1], &rv) : NULL;
        int cnt = argc >= 3 ? (int) strtol(argv[2], NULL, 10) : 0;
        char **l = calloc((size_t) cnt + 1, sizeof(char*));
        if (!l)
                exit(3);
        int ok = argc >= 2 && rv >= 0;
        for (int i = 0; i < cnt && ok; i++) {
                if (3 + i >= argc) { ok = 0; break; }
                l[i] = arg_bytes(argv[3 + i]);
                if (!l[i]) { ok = 0; break; }
        }
        if (!ok)
                printf("filter perr\n");
        else {
                int r = sd_json_variant_filter(&v, l);
                print_op_result("filter", r, v);
        }
        for (int i = 0; i < cnt; i++)
                free(l[i]);
        free(l);
        sd_json_variant_unref(v);
}

/* --- sd_json_build() / sd_json_buildv() via a libffi-built va_list ---
 *
 * The build program is given as whitespace-separated tokens after "build",
 * each a SD_JSON_BUILD_* command with its payload inline (no spaces):
 *
 *   l:HEX / l:-     LITERAL (HEX a JSON text; "-" is a NULL pointer)
 *   s:HEX / s:-     STRING  ("-" a NULL pointer)
 *   i:DEC           INTEGER
 *   u:DEC           UNSIGNED
 *   r:BITS16        REAL, the 16 hex digits of the double's bits
 *   b:0 / b:1       BOOLEAN
 *   nul             NULL
 *   v:HEX / v:-     VARIANT, HEX a JSON text parsed into a variant ("-" NULL)
 *   [  ]  {  }      ARRAY_BEGIN / ARRAY_END / OBJECT_BEGIN / OBJECT_END
 *   p:HEX / p:-     PAIR (an object key; "-" a NULL pointer)
 *   c:B:HEX/c:B:-   PAIR_CONDITION, B the 0/1 flag, then the key
 *   V:N:H1:..:HN    STRV, N strings each as hex (empty allowed)
 *   64:HEX 32:HEX   BASE64 / BASE32HEX (HEX length-delimited, NUL ok)
 *   hx:HEX oc:HEX   HEX / OCTESCAPE
 *   ba:HEX          BYTE_ARRAY
 *   id:HEX32        ID128 (16 bytes)
 *   uu:HEX32        UUID (16 bytes)
 *
 * The real C va_list is assembled with ffi_prep_cif_var()/ffi_call() over
 * sd_json_build(ret, ...): each command is passed as the enum int followed
 * by its payload arguments, with the default argument promotions (int,
 * int64_t, uint64_t, double, pointer, size_t) libffi needs for a variadic
 * call. The answer is print_op_result()'s "build r=<status>[ <len>:<hex>]".
 */

#define JB_MAX_ARGS 8192
#define JB_MAX_ID 1024
#define JB_MAX_OWN 4096

typedef union {
        int i;
        int64_t i64;
        uint64_t u64;
        double d;
        void *p;
        size_t sz;
} jb_slot;

typedef struct {
        ffi_type *atypes[JB_MAX_ARGS];
        void *avalues[JB_MAX_ARGS];
        jb_slot slots[JB_MAX_ARGS];
        size_t na;

        sd_id128_t ids[JB_MAX_ID];
        size_t nid;

        void *own[JB_MAX_OWN];       /* malloc'd buffers to free */
        size_t nown;
        char **strvs[JB_MAX_OWN];    /* strv arrays (and their elements) to free */
        size_t nstrv;
        sd_json_variant *vars[JB_MAX_OWN]; /* variant refs to drop */
        size_t nvar;

        int overflow;
} jb_state;

static void jb_push(jb_state *S, ffi_type *t) {
        if (S->na >= JB_MAX_ARGS) { S->overflow = 1; return; }
        S->atypes[S->na] = t;
        S->avalues[S->na] = &S->slots[S->na];
        S->na++;
}
static void jb_int(jb_state *S, int v)      { size_t k = S->na; jb_push(S, &ffi_type_sint);   if (!S->overflow) S->slots[k].i = v; }
static void jb_i64(jb_state *S, int64_t v)  { size_t k = S->na; jb_push(S, &ffi_type_sint64); if (!S->overflow) S->slots[k].i64 = v; }
static void jb_u64(jb_state *S, uint64_t v) { size_t k = S->na; jb_push(S, &ffi_type_uint64); if (!S->overflow) S->slots[k].u64 = v; }
static void jb_dbl(jb_state *S, double v)   { size_t k = S->na; jb_push(S, &ffi_type_double); if (!S->overflow) S->slots[k].d = v; }
static void jb_ptr(jb_state *S, void *v)    { size_t k = S->na; jb_push(S, &ffi_type_pointer);if (!S->overflow) S->slots[k].p = v; }
static void jb_sz(jb_state *S, size_t v)    { size_t k = S->na; jb_push(S, &ffi_type_uint64); if (!S->overflow) S->slots[k].sz = v; }

/* Decode a run of HEX of length len into a malloc'd, NUL-terminated
 * buffer; *ret_n is the byte length. Not tracked. */
static char *jb_hex_raw(const char *hexd, size_t len, size_t *ret_n) {
        size_t n = len / 2;
        char *out = malloc(n + 1);
        if (!out) exit(3);
        for (size_t i = 0; i < n; i++)
                out[i] = (char) (unhex(hexd[2*i]) << 4 | unhex(hexd[2*i + 1]));
        out[n] = 0;
        if (ret_n) *ret_n = n;
        return out;
}

/* Decode HEX into a malloc'd, NUL-terminated buffer; *ret_n is the byte
 * length. "-" (or NULL) returns NULL. Tracked for freeing. */
static char *jb_hex(jb_state *S, const char *hexd, size_t *ret_n) {
        if (!hexd || (hexd[0] == '-' && hexd[1] == 0)) {
                if (ret_n) *ret_n = 0;
                return NULL;
        }
        char *out = jb_hex_raw(hexd, strlen(hexd), ret_n);
        if (S->nown < JB_MAX_OWN) S->own[S->nown++] = out; else S->overflow = 1;
        return out;
}

/* Append the ffi arguments for one build token. Returns 0 on success, -1 on
 * a token that cannot be parsed. */
static int jb_token(jb_state *S, char *tok) {
        if (strcmp(tok, "[") == 0) { jb_int(S, _SD_JSON_BUILD_ARRAY_BEGIN);  return 0; }
        if (strcmp(tok, "]") == 0) { jb_int(S, _SD_JSON_BUILD_ARRAY_END);    return 0; }
        if (strcmp(tok, "{") == 0) { jb_int(S, _SD_JSON_BUILD_OBJECT_BEGIN); return 0; }
        if (strcmp(tok, "}") == 0) { jb_int(S, _SD_JSON_BUILD_OBJECT_END);   return 0; }
        if (strcmp(tok, "nul") == 0) { jb_int(S, _SD_JSON_BUILD_NULL);       return 0; }

        char *colon = strchr(tok, ':');
        if (!colon)
                return -1;
        *colon = 0;
        char *rest = colon + 1;

        if (strcmp(tok, "i") == 0) {
                jb_int(S, _SD_JSON_BUILD_INTEGER);
                jb_i64(S, (int64_t) strtoll(rest, NULL, 10));
        } else if (strcmp(tok, "u") == 0) {
                jb_int(S, _SD_JSON_BUILD_UNSIGNED);
                jb_u64(S, (uint64_t) strtoull(rest, NULL, 10));
        } else if (strcmp(tok, "r") == 0) {
                uint64_t bits = strtoull(rest, NULL, 16);
                double d;
                memcpy(&d, &bits, sizeof d);
                jb_int(S, _SD_JSON_BUILD_REAL);
                jb_dbl(S, d);
        } else if (strcmp(tok, "b") == 0) {
                jb_int(S, _SD_JSON_BUILD_BOOLEAN);
                jb_int(S, (int) strtol(rest, NULL, 10));
        } else if (strcmp(tok, "s") == 0) {
                jb_int(S, _SD_JSON_BUILD_STRING);
                jb_ptr(S, jb_hex(S, rest, NULL));
        } else if (strcmp(tok, "l") == 0) {
                jb_int(S, _SD_JSON_BUILD_LITERAL);
                jb_ptr(S, jb_hex(S, rest, NULL));
        } else if (strcmp(tok, "p") == 0) {
                jb_int(S, _SD_JSON_BUILD_PAIR);
                jb_ptr(S, jb_hex(S, rest, NULL));
        } else if (strcmp(tok, "v") == 0) {
                sd_json_variant *w = NULL;
                if (!(rest[0] == '-' && rest[1] == 0)) {
                        size_t n = 0;
                        char *b = jb_hex(S, rest, &n);
                        int r = sd_json_parse(b, 0, &w, NULL, NULL);
                        if (r < 0)
                                return -1; /* generator only emits parseable variants */
                        if (S->nvar < JB_MAX_OWN) S->vars[S->nvar++] = w; else S->overflow = 1;
                }
                jb_int(S, _SD_JSON_BUILD_VARIANT);
                jb_ptr(S, w);
        } else if (strcmp(tok, "c") == 0) {
                /* rest is "B:KEY" */
                char *c2 = strchr(rest, ':');
                if (!c2) return -1;
                *c2 = 0;
                int flag = (int) strtol(rest, NULL, 10);
                char *key = c2 + 1;
                jb_int(S, _SD_JSON_BUILD_PAIR_CONDITION);
                jb_int(S, flag);
                jb_ptr(S, jb_hex(S, key, NULL));
        } else if (strcmp(tok, "V") == 0) {
                /* rest is "N:H1:..:HN"; fields may be empty, so walk by hand
                 * (strtok would collapse empty gaps). */
                char *p = rest;
                char *c2 = strchr(p, ':');
                int cnt;
                if (c2) { *c2 = 0; cnt = (int) strtol(p, NULL, 10); p = c2 + 1; }
                else    { cnt = (int) strtol(p, NULL, 10); p = NULL; }
                char **l = calloc((size_t) cnt + 1, sizeof(char*));
                if (!l) exit(3);
                for (int i = 0; i < cnt; i++) {
                        size_t flen;
                        char *end;
                        if (!p) { l[i] = jb_hex_raw("", 0, NULL); continue; }
                        end = strchr(p, ':');
                        flen = end ? (size_t) (end - p) : strlen(p);
                        l[i] = jb_hex_raw(p, flen, NULL);
                        p = end ? end + 1 : NULL;
                }
                if (S->nstrv < JB_MAX_OWN) S->strvs[S->nstrv++] = l; else S->overflow = 1;
                jb_int(S, _SD_JSON_BUILD_STRV);
                jb_ptr(S, l);
        } else if (strcmp(tok, "64") == 0 || strcmp(tok, "32") == 0 ||
                   strcmp(tok, "hx") == 0 || strcmp(tok, "oc") == 0 || strcmp(tok, "ba") == 0) {
                size_t n = 0;
                char *b = jb_hex(S, rest, &n);
                int cmd = strcmp(tok, "64") == 0 ? _SD_JSON_BUILD_BASE64 :
                          strcmp(tok, "32") == 0 ? _SD_JSON_BUILD_BASE32HEX :
                          strcmp(tok, "hx") == 0 ? _SD_JSON_BUILD_HEX :
                          strcmp(tok, "oc") == 0 ? _SD_JSON_BUILD_OCTESCAPE :
                                                   _SD_JSON_BUILD_BYTE_ARRAY;
                jb_int(S, cmd);
                jb_ptr(S, b);
                jb_sz(S, n);
        } else if (strcmp(tok, "id") == 0 || strcmp(tok, "uu") == 0) {
                if (S->nid >= JB_MAX_ID) { S->overflow = 1; return 0; }
                sd_id128_t *id = &S->ids[S->nid++];
                *id = (sd_id128_t) {};
                size_t n = 0;
                char *b = jb_hex(S, rest, &n);
                if (b) memcpy(id->bytes, b, n < 16 ? n : 16);
                jb_int(S, strcmp(tok, "id") == 0 ? _SD_JSON_BUILD_ID128 : _SD_JSON_BUILD_UUID);
                jb_ptr(S, id);
        } else
                return -1;

        return 0;
}

static void do_build(char **argv, int argc) {
        jb_state *S = calloc(1, sizeof(jb_state));
        if (!S) exit(3);

        sd_json_variant *out = NULL;

        /* The fixed argument: sd_json_variant **ret. */
        jb_ptr(S, &out);

        int ok = 1;
        for (int k = 1; k < argc && ok; k++)
                if (jb_token(S, argv[k]) < 0)
                        ok = 0;

        if (!ok || S->overflow) {
                printf("build perr\n");
                goto cleanup;
        }

        ffi_cif cif;
        if (ffi_prep_cif_var(&cif, FFI_DEFAULT_ABI, 1, (unsigned) S->na, &ffi_type_sint, S->atypes) != FFI_OK) {
                printf("build perr\n");
                goto cleanup;
        }
        ffi_arg rc = 0;
        ffi_call(&cif, FFI_FN(sd_json_build), &rc, S->avalues);
        int r = (int) rc;
        print_op_result("build", r, out);
        sd_json_variant_unref(out);

cleanup:
        for (size_t i = 0; i < S->nvar; i++)
                sd_json_variant_unref(S->vars[i]);
        for (size_t i = 0; i < S->nstrv; i++) {
                for (char **p = S->strvs[i]; p && *p; p++)
                        free(*p);
                free(S->strvs[i]);
        }
        for (size_t i = 0; i < S->nown; i++)
                free(S->own[i]);
        free(S);
}

/* --- sd_json_dispatch: a field table applied to an object ---
 *
 * The real C sd_json_dispatch() is driven through a fixed struct+table
 * driver (no va_list is needed; dispatch is not variadic). Each field is
 *
 *   NAMEHEX:TYPECODE:DISPCODE:FIELDFLAGS
 *
 * NAMEHEX is the key's bytes as hex (empty for the empty key). TYPECODE is
 * the sd_json_dispatch_field .type checked before the callback (inv =
 * _SD_JSON_VARIANT_TYPE_INVALID). DISPCODE selects the .callback. FIELDFLAGS
 * are the per-field flags (decimal). The command is
 *
 *   dispatch GFLAGS OBJ N  FIELD1 .. FIELDN
 *
 * GFLAGS the global flags (decimal), OBJ the object JSON text ("x"+hex, or
 * "-" for a NULL variant, which dispatch treats as an empty object), N the
 * field count. A userdata buffer of N slots is zeroed, each field's .offset
 * points at its slot, sd_json_dispatch() is called, and the answer is
 *
 *   dispatch r=<ret> <slot0> .. <slotN-1>
 *
 * where <ret> is the return value and each slot is formatted by its DISPCODE,
 * matching json_differential.rs.
 *
 * The json-util.c dispatchers (L1.7, issue #313) add DISPCODEs: sne
 * (string_non_empty, formatted like a string), lvl (log_level), af
 * (address_family), ifi (ifindex) and yn (yes_no_string), each an int; jid
 * (job_id), a uint32; and ba (byte_array_iovec), ub64 (unbase64_iovec),
 * uhex (unhex_iovec) and uhex32 (unhex_iovec32), each an iovec formatted as
 * "<len>:<hex of the bytes>". */

typedef union {
        char *str;
        int64_t i64;
        uint64_t u64;
        int32_t i32;
        uint32_t u32;
        int16_t i16;
        uint16_t u16;
        int8_t i8;
        uint8_t u8;
        double d;
        sd_json_variant *var;
        sd_id128_t id;
        bool b;
        int in;
        uid_t uid;
        struct iovec iov;
        struct in_addr ina;
        struct in6_addr in6a;
        struct in_addr_data inad;
} disp_slot;

/* The callback for a DISPCODE, or NULL for "none"; *is_unsup / *is_var /
 * *is_varn classify it for printing and cleanup. Returns 0 if DISPCODE is
 * unknown (and sets *bad). */
static sd_json_dispatch_callback_t disp_callback(const char *code, int *bad) {
        *bad = 0;
        if (strcmp(code, "cs") == 0)    return sd_json_dispatch_const_string;
        if (strcmp(code, "s") == 0)     return sd_json_dispatch_string;
        if (strcmp(code, "i8") == 0)    return sd_json_dispatch_int8;
        if (strcmp(code, "i16") == 0)   return sd_json_dispatch_int16;
        if (strcmp(code, "i32") == 0)   return sd_json_dispatch_int32;
        if (strcmp(code, "i64") == 0)   return sd_json_dispatch_int64;
        if (strcmp(code, "u8") == 0)    return sd_json_dispatch_uint8;
        if (strcmp(code, "u16") == 0)   return sd_json_dispatch_uint16;
        if (strcmp(code, "u32") == 0)   return sd_json_dispatch_uint32;
        if (strcmp(code, "u64") == 0)   return sd_json_dispatch_uint64;
        if (strcmp(code, "dbl") == 0)   return sd_json_dispatch_double;
        if (strcmp(code, "bool") == 0)  return sd_json_dispatch_stdbool;
        if (strcmp(code, "ibool") == 0) return sd_json_dispatch_intbool;
        if (strcmp(code, "tri") == 0)   return sd_json_dispatch_tristate;
        if (strcmp(code, "var") == 0)   return sd_json_dispatch_variant;
        if (strcmp(code, "varn") == 0)  return sd_json_dispatch_variant_noref;
        if (strcmp(code, "id128") == 0) return sd_json_dispatch_id128;
        if (strcmp(code, "uid") == 0)   return sd_json_dispatch_uid_gid;
        if (strcmp(code, "unsup") == 0) return sd_json_dispatch_unsupported;
        /* json-util.c dispatchers (L1.7, issue #313). */
        if (strcmp(code, "sne") == 0)    return json_dispatch_string_non_empty;
        if (strcmp(code, "lvl") == 0)    return json_dispatch_log_level;
        if (strcmp(code, "af") == 0)     return json_dispatch_address_family;
        if (strcmp(code, "ifi") == 0)    return json_dispatch_ifindex;
        if (strcmp(code, "jid") == 0)    return json_dispatch_job_id;
        if (strcmp(code, "yn") == 0)     return json_dispatch_yes_no_string;
        if (strcmp(code, "ba") == 0)     return json_dispatch_byte_array_iovec;
        if (strcmp(code, "ub64") == 0)   return json_dispatch_unbase64_iovec;
        if (strcmp(code, "uhex") == 0)   return json_dispatch_unhex_iovec;
        if (strcmp(code, "uhex32") == 0) return json_dispatch_unhex_iovec32;
        if (strcmp(code, "ina") == 0)    return json_dispatch_in_addr;
        if (strcmp(code, "in6a") == 0)   return json_dispatch_in6_addr;
        if (strcmp(code, "inad") == 0)   return json_dispatch_in_addr_data;
        if (strcmp(code, "none") == 0)  return NULL;
        *bad = 1;
        return NULL;
}

static sd_json_variant_type_t disp_type(const char *code, int *bad) {
        *bad = 0;
        if (strcmp(code, "inv") == 0)  return _SD_JSON_VARIANT_TYPE_INVALID;
        if (strcmp(code, "str") == 0)  return SD_JSON_VARIANT_STRING;
        if (strcmp(code, "int") == 0)  return SD_JSON_VARIANT_INTEGER;
        if (strcmp(code, "uint") == 0) return SD_JSON_VARIANT_UNSIGNED;
        if (strcmp(code, "real") == 0) return SD_JSON_VARIANT_REAL;
        if (strcmp(code, "num") == 0)  return SD_JSON_VARIANT_NUMBER;
        if (strcmp(code, "bool") == 0) return SD_JSON_VARIANT_BOOLEAN;
        if (strcmp(code, "arr") == 0)  return SD_JSON_VARIANT_ARRAY;
        if (strcmp(code, "obj") == 0)  return SD_JSON_VARIANT_OBJECT;
        if (strcmp(code, "null") == 0) return SD_JSON_VARIANT_NULL;
        *bad = 1;
        return _SD_JSON_VARIANT_TYPE_INVALID;
}

static void print_slot(const char *code, const disp_slot *s) {
        if (strcmp(code, "cs") == 0 || strcmp(code, "s") == 0) {
                if (s->str) { putchar('x'); print_hex(s->str); }
                else putchar('-');
        } else if (strcmp(code, "i8") == 0)    printf("%d", (int) s->i8);
        else if (strcmp(code, "i16") == 0)     printf("%d", (int) s->i16);
        else if (strcmp(code, "i32") == 0)     printf("%" PRId32, s->i32);
        else if (strcmp(code, "i64") == 0)     printf("%" PRId64, s->i64);
        else if (strcmp(code, "u8") == 0)      printf("%u", (unsigned) s->u8);
        else if (strcmp(code, "u16") == 0)     printf("%u", (unsigned) s->u16);
        else if (strcmp(code, "u32") == 0)     printf("%" PRIu32, s->u32);
        else if (strcmp(code, "u64") == 0)     printf("%" PRIu64, s->u64);
        else if (strcmp(code, "dbl") == 0) {
                uint64_t bits;
                memcpy(&bits, &s->d, sizeof bits);
                printf("%016" PRIx64, bits);
        } else if (strcmp(code, "bool") == 0)  printf("%d", (int) !!s->b);
        else if (strcmp(code, "ibool") == 0 || strcmp(code, "tri") == 0) printf("%d", s->in);
        else if (strcmp(code, "var") == 0 || strcmp(code, "varn") == 0) {
                if (s->var) print_fmt0(s->var);
                else putchar('-');
        } else if (strcmp(code, "id128") == 0) {
                for (int i = 0; i < 16; i++)
                        printf("%02x", s->id.bytes[i]);
        } else if (strcmp(code, "uid") == 0)   printf("%u", (unsigned) s->uid);
        else if (strcmp(code, "sne") == 0) {
                if (s->str) { putchar('x'); print_hex(s->str); }
                else putchar('-');
        } else if (strcmp(code, "lvl") == 0 || strcmp(code, "af") == 0 ||
                   strcmp(code, "ifi") == 0 || strcmp(code, "yn") == 0)
                printf("%d", s->in);
        else if (strcmp(code, "jid") == 0)     printf("%" PRIu32, s->u32);
        else if (strcmp(code, "ba") == 0 || strcmp(code, "ub64") == 0 ||
                 strcmp(code, "uhex") == 0 || strcmp(code, "uhex32") == 0) {
                printf("%zu:", s->iov.iov_len);
                for (size_t i = 0; i < s->iov.iov_len; i++)
                        printf("%02x", ((const unsigned char*) s->iov.iov_base)[i]);
        } else if (strcmp(code, "ina") == 0) {
                const unsigned char *p = (const unsigned char*) &s->ina;
                for (size_t i = 0; i < sizeof(struct in_addr); i++)
                        printf("%02x", p[i]);
        } else if (strcmp(code, "in6a") == 0) {
                const unsigned char *p = (const unsigned char*) &s->in6a;
                for (size_t i = 0; i < sizeof(struct in6_addr); i++)
                        printf("%02x", p[i]);
        } else if (strcmp(code, "inad") == 0) {
                /* family, then the 16 bytes of the union in_addr_union. */
                printf("%d:", s->inad.family);
                const unsigned char *p = (const unsigned char*) &s->inad.address;
                for (size_t i = 0; i < sizeof(union in_addr_union); i++)
                        printf("%02x", p[i]);
        } else putchar('-'); /* none / unsupported */
}

#define DISP_MAX 64

static void do_dispatch(char **argv, int argc) {
        if (argc < 4) { printf("dispatch perr\n"); return; }
        sd_json_dispatch_flags_t gflags = (sd_json_dispatch_flags_t) strtoul(argv[1], NULL, 10);
        int n = (int) strtol(argv[3], NULL, 10);
        if (n < 0 || n > DISP_MAX || 4 + n > argc) { printf("dispatch perr\n"); return; }

        /* The object: parse OBJ, or NULL for "-". */
        sd_json_variant *v = NULL;
        int parsed_ok = 1;
        if (!(argv[2][0] == '-' && argv[2][1] == 0)) {
                char *s = arg_bytes(argv[2]);
                int r = sd_json_parse(s, 0, &v, NULL, NULL);
                free(s);
                if (r < 0) parsed_ok = 0;
        }
        if (!parsed_ok) { printf("dispatch perr\n"); sd_json_variant_unref(v); return; }

        sd_json_dispatch_field table[DISP_MAX + 1];
        char *names[DISP_MAX];
        const char *codes[DISP_MAX];
        disp_slot slots[DISP_MAX];
        memset(table, 0, sizeof table);
        memset(slots, 0, sizeof slots);

        int ok = 1;
        for (int i = 0; i < n && ok; i++) {
                /* FIELD = NAMEHEX:TYPECODE:DISPCODE:FIELDFLAGS, walked by
                 * hand (NAMEHEX may be empty). */
                char *fld = argv[4 + i];
                char *c1 = strchr(fld, ':');
                if (!c1) { ok = 0; break; }
                *c1 = 0;
                char *tcode = c1 + 1;
                char *c2 = strchr(tcode, ':');
                if (!c2) { ok = 0; break; }
                *c2 = 0;
                char *dcode = c2 + 1;
                char *c3 = strchr(dcode, ':');
                if (!c3) { ok = 0; break; }
                *c3 = 0;
                char *fflags = c3 + 1;

                /* NAMEHEX (possibly empty) -> NUL-terminated bytes. */
                size_t nn = strlen(fld) / 2;
                char *name = malloc(nn + 1);
                if (!name) exit(3);
                for (size_t k = 0; k < nn; k++)
                        name[k] = (char) (unhex(fld[2*k]) << 4 | unhex(fld[2*k + 1]));
                name[nn] = 0;
                names[i] = name;
                codes[i] = dcode;

                int bad = 0;
                sd_json_variant_type_t ty = disp_type(tcode, &bad);
                if (bad) { ok = 0; break; }
                sd_json_dispatch_callback_t cb = disp_callback(dcode, &bad);
                if (bad) { ok = 0; break; }

                table[i] = (sd_json_dispatch_field) {
                        .name = name,
                        .type = ty,
                        .callback = cb,
                        .flags = (sd_json_dispatch_flags_t) strtoul(fflags, NULL, 10),
                        .offset = (size_t) ((char*) &slots[i] - (char*) slots),
                };
        }

        if (!ok) {
                printf("dispatch perr\n");
                for (int i = 0; i < n; i++)
                        free(names[i]);
                sd_json_variant_unref(v);
                return;
        }
        /* table[n] is the zeroed terminator (name == NULL). */

        int r = sd_json_dispatch(v, table, gflags, slots);

        printf("dispatch r=%d", r);
        for (int i = 0; i < n; i++) {
                putchar(' ');
                print_slot(codes[i], &slots[i]);
        }
        putchar('\n');

        /* Cleanup: const_string/variant_noref hold borrowed pointers;
         * string/variant own what they wrote. */
        for (int i = 0; i < n; i++) {
                if (strcmp(codes[i], "s") == 0 || strcmp(codes[i], "sne") == 0)
                        free(slots[i].str);
                else if (strcmp(codes[i], "var") == 0)
                        sd_json_variant_unref(slots[i].var);
                else if (strcmp(codes[i], "ba") == 0 || strcmp(codes[i], "ub64") == 0 ||
                         strcmp(codes[i], "uhex") == 0 || strcmp(codes[i], "uhex32") == 0)
                        free(slots[i].iov.iov_base);
                free(names[i]);
        }
        sd_json_variant_unref(v);
}

/* json_dashify() / json_underscorify() over a NUL-free byte string ("x"+hex).
 * The answer is "<cmd> <len>:<hex>" of the transformed string. */
static void do_dashify(const char *cmd, const char *a) {
        char *s = arg_bytes(a);
        if (!s) { printf("%s perr\n", cmd); return; }
        char *r = strcmp(cmd, "dashify") == 0 ? json_dashify(s) : json_underscorify(s);
        size_t len = strlen(r);
        printf("%s %zu:", cmd, len);
        for (size_t i = 0; i < len; i++)
                printf("%02x", (unsigned char) r[i]);
        putchar('\n');
        free(s);
}

/* The consumer hooks JsonStream asserts on at construction. The framing
 * commands never reach a code path that calls them, but they must be
 * non-NULL. */
static JsonStreamPhase ora_phase(void *userdata) {
        return JSON_STREAM_PHASE_READING;
}
static int ora_dispatch(void *userdata) {
        return 0;
}

/* framein DELIM BUFFER: feed BUFFER into a real JsonStream via a memfd and
 * cut it into messages, printing them and the leftover. */
static void do_framein(const char *delim_arg, const char *buf_arg) {
        char *delim = arg_bytes(delim_arg);   /* NULL for "-" (varlink) */
        size_t buf_n = 0;
        char *buf = arg_bytes_n(buf_arg, &buf_n);
        if (!buf) {
                buf = calloc(1, 1);
                if (!buf)
                        exit(3);
                buf_n = 0;
        }

        int fd = memfd_create("framein", MFD_CLOEXEC);
        if (fd < 0)
                exit(3);
        for (size_t off = 0; off < buf_n; ) {
                ssize_t w = write(fd, buf + off, buf_n - off);
                if (w < 0)
                        exit(3);
                off += (size_t) w;
        }
        if (lseek(fd, 0, SEEK_SET) < 0)
                exit(3);

        JsonStream s;
        JsonStreamParams params = {
                .delimiter = delim,
                .phase = ora_phase,
                .dispatch = ora_dispatch,
        };
        if (json_stream_init(&s, &params) < 0)
                exit(3);
        /* Same memfd for input and output: we only read. */
        if (json_stream_attach_fds(&s, fd, fd) < 0)
                exit(3);

        char *msgbuf = NULL;
        size_t msglen = 0;
        FILE *ms = open_memstream(&msgbuf, &msglen);
        if (!ms)
                exit(3);

        int term = 0;
        size_t nok = 0;
        for (;;) {
                int r = json_stream_read(&s);
                if (r < 0) {
                        term = r;
                        break;
                }

                for (;;) {
                        sd_json_variant *v = NULL;
                        int pr = json_stream_parse(&s, &v);
                        if (pr < 0) {
                                term = pr;
                                sd_json_variant_unref(v);
                                goto done;
                        }
                        if (pr == 0) {
                                sd_json_variant_unref(v);
                                break;
                        }

                        nok++;
                        fputc(' ', ms);
                        char *t = NULL;
                        int k = sd_json_variant_format(v, 0, &t);
                        fprintf(ms, "%d:", k);
                        for (int j = 0; j < k && k >= 0; j++)
                                fprintf(ms, "%02x", (unsigned char) t[j]);
                        free(t);
                        sd_json_variant_unref(v);
                }

                if (s.flags & JSON_STREAM_READ_DISCONNECTED)
                        break;
                if (r == 0)
                        break;
        }
done:
        fclose(ms);

        printf("framein r=%d n=%zu%s leftover=", term, nok, msgbuf ?: "");
        if (term == 0) {
                printf("%zu:", s.input_buffer_size);
                for (size_t j = 0; j < s.input_buffer_size; j++)
                        printf("%02x", (unsigned char) s.input_buffer[s.input_buffer_index + j]);
        } else
                printf("0:");
        putchar('\n');

        json_stream_done(&s);   /* closes fd */
        free(msgbuf);
        free(delim);
        free(buf);
}

/* frameout DELIM TEXT: enqueue the parsed TEXT on a JsonStream and print
 * the bytes json_stream_write() would send. */
static void do_frameout(const char *delim_arg, const char *text_arg) {
        char *delim = arg_bytes(delim_arg);   /* NULL for "-" (varlink) */
        char *text = arg_bytes(text_arg);

        sd_json_variant *m = NULL;
        int r = sd_json_parse(text, 0, &m, NULL, NULL);
        if (r < 0) {
                printf("frameout parse=%d\n", r);
                sd_json_variant_unref(m);
                free(delim);
                free(text);
                return;
        }

        JsonStream s;
        JsonStreamParams params = {
                .delimiter = delim,
                .phase = ora_phase,
                .dispatch = ora_dispatch,
        };
        if (json_stream_init(&s, &params) < 0)
                exit(3);

        r = json_stream_enqueue(&s, m);
        printf("frameout r=%d wire=", r);
        if (r >= 0) {
                printf("%zu:", s.output_buffer_size);
                for (size_t j = 0; j < s.output_buffer_size; j++)
                        printf("%02x", (unsigned char) s.output_buffer[s.output_buffer_index + j]);
        } else
                printf("0:");
        putchar('\n');

        json_stream_done(&s);
        sd_json_variant_unref(m);
        free(delim);
        free(text);
}

/* seqextract EOL BUFFER: extract JSON-SEQ values from BUFFER with
 * json_seq_extract() in a loop, printing each value, the terminating return
 * value and the bytes left unconsumed. */
static void do_seqextract(const char *eol_arg, const char *buf_arg) {
        bool eol = strtol(eol_arg, NULL, 10) != 0;
        size_t buf_n = 0;
        char *buf = arg_bytes_n(buf_arg, &buf_n);
        if (!buf) {
                buf = calloc(1, 1);
                if (!buf)
                        exit(3);
                buf_n = 0;
        }

        const char *p = buf;
        size_t left = buf_n;

        char *msgbuf = NULL;
        size_t msglen = 0;
        FILE *ms = open_memstream(&msgbuf, &msglen);
        if (!ms)
                exit(3);

        int term = 0;
        size_t nok = 0;
        for (;;) {
                sd_json_variant *v = NULL;
                int r = json_seq_extract(&p, &left, 0, eol, &v);
                if (r <= 0) {
                        term = r;
                        sd_json_variant_unref(v);
                        break;
                }

                nok++;
                fputc(' ', ms);
                char *t = NULL;
                int k = sd_json_variant_format(v, 0, &t);
                fprintf(ms, "%d:", k);
                for (int j = 0; j < k && k >= 0; j++)
                        fprintf(ms, "%02x", (unsigned char) t[j]);
                free(t);
                sd_json_variant_unref(v);
        }
        fclose(ms);

        printf("seqextract r=%d n=%zu%s leftover=%zu:", term, nok, msgbuf ?: "", left);
        for (size_t j = 0; j < left; j++)
                printf("%02x", (unsigned char) p[j]);
        putchar('\n');

        free(msgbuf);
        free(buf);
}

int main(void) {
        char *line = NULL;
        size_t cap = 0;
        ssize_t n;

        /* Force colours on and to the base-16 palette, so that
         * sd_json_variant_format() with SD_JSON_FORMAT_COLOR emits a fixed
         * set of ANSI sequences regardless of whether stdout is a tty. The
         * Rust formatter treats SD_JSON_FORMAT_COLOR the same way. */
        setenv("SYSTEMD_COLORS", "16", 1);

        /* A developer build aborts where assert_return() fails; the error
         * it returns in a release build is what is compared. */
        log_set_assert_return_is_critical(false);
        log_set_max_level(LOG_CRIT);

        while ((n = getline(&line, &cap, stdin)) >= 0) {
                char *argv[64];
                int argc = 0;
                char *save = NULL, *tok;

                if (n > 0 && line[n-1] == '\n')
                        line[n-1] = 0;
                for (tok = strtok_r(line, " ", &save); tok && argc < 64; tok = strtok_r(NULL, " ", &save))
                        argv[argc++] = tok;
                if (argc == 0)
                        continue;

                if (strcmp(argv[0], "parse") == 0 && argc >= 2)
                        do_parse(argv[1], argc >= 3 ? argv[2] : NULL);
                else if (strcmp(argv[0], "parsefile") == 0 && argc >= 2)
                        do_parsefile(argv[1], argc >= 3 ? argv[2] : NULL);
                else if (strcmp(argv[0], "continue") == 0 && argc >= 3)
                        do_continue(argv[1], argv[2]);
                else if (strcmp(argv[0], "acc") == 0 && argc >= 3)
                        do_accparse(argv[1], argv[2], argc >= 4 ? argv[3] : NULL);
                else if (strcmp(argv[0], "new_array") == 0)
                        do_new_array(argv, argc);
                else if (strncmp(argv[0], "new_", 4) == 0)
                        do_ctor(argv, argc);
                else if ((strcmp(argv[0], "unhex") == 0 || strcmp(argv[0], "unbase64") == 0) && argc >= 2)
                        do_decode(argv[0], argv[1]);
                else if ((strcmp(argv[0], "norm") == 0 || strcmp(argv[0], "sort") == 0) && argc >= 2)
                        do_tree_op(argv[0], argv[1]);
                else if ((strcmp(argv[0], "equal") == 0 || strcmp(argv[0], "find") == 0) && argc >= 3)
                        do_pair_op(argv[0], argv[1], argv[2]);
                else if (strcmp(argv[0], "set_field") == 0 && argc >= 4)
                        do_set_field(argv[1], argv[2], argv[3]);
                else if (strcmp(argv[0], "set_fieldb") == 0 && argc >= 4)
                        do_set_fieldb(argv[1], argv[2], argv[3]);
                else if (strncmp(argv[0], "set_field_", 10) == 0)
                        do_set_field_typed(argv, argc);
                else if ((strcmp(argv[0], "merge") == 0 || strcmp(argv[0], "mergeb") == 0) && argc >= 3)
                        do_merge(argv[0], argv[1], argv[2]);
                else if ((strcmp(argv[0], "append") == 0 || strcmp(argv[0], "append_nodup") == 0 || strcmp(argv[0], "appendb") == 0) && argc >= 3)
                        do_append(argv[0], argv[1], argv[2]);
                else if (strcmp(argv[0], "filter") == 0)
                        do_filter(argv, argc);
                else if (strcmp(argv[0], "build") == 0)
                        do_build(argv, argc);
                else if (strcmp(argv[0], "dispatch") == 0)
                        do_dispatch(argv, argc);
                else if ((strcmp(argv[0], "dashify") == 0 || strcmp(argv[0], "underscorify") == 0) && argc >= 2)
                        do_dashify(argv[0], argv[1]);
                else if (strcmp(argv[0], "framein") == 0 && argc >= 3)
                        do_framein(argv[1], argv[2]);
                else if (strcmp(argv[0], "frameout") == 0 && argc >= 3)
                        do_frameout(argv[1], argv[2]);
                else if (strcmp(argv[0], "seqextract") == 0 && argc >= 3)
                        do_seqextract(argv[1], argv[2]);
                else {
                        fprintf(stderr, "unknown command %s\n", argv[0]);
                        return 2;
                }
        }
        free(line);
        return 0;
}
