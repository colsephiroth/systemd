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
 * text in hex.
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
 */

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sd-id128.h"
#include "sd-json.h"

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

int main(void) {
        char *line = NULL;
        size_t cap = 0;
        ssize_t n;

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
                else {
                        fprintf(stderr, "unknown command %s\n", argv[0]);
                        return 2;
                }
        }
        free(line);
        return 0;
}
