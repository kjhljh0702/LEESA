"""Unit and adversarial tests for the typed integer-overflow checker (typed_intover).

Every snippet is compiled exactly like the harness does (clang-10 -O0
-disable-O0-optnone -gline-tables-only, opt -mem2reg) and analysed by
build/typed-intover.  A line carrying ``/*MUST*/`` must receive a must-tier
finding; every other line must receive none.  ``/*POT*/`` marks lines that must
be reported at tier potential only.
"""
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "build/typed-intover"

HEAD = """#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <stdint.h>
#include <assert.h>
#include <math.h>
#include <unistd.h>
extern void use(long);
extern int opaque(int);
"""


def analyse(body, suffix=".c", open_program=False, head=None):
    head = HEAD if head is None else head
    env = dict(os.environ)
    env.pop("LEESA_OPEN_PROGRAM", None)
    if open_program:
        env["LEESA_OPEN_PROGRAM"] = "1"
    with tempfile.TemporaryDirectory(prefix="leesa-typed-test-") as tmp:
        src = Path(tmp) / ("t" + suffix)
        src.write_text(head + body)
        cc = "clang-10" if suffix == ".c" else "clang++-10"
        subprocess.run([cc, "-w", "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only", "-emit-llvm", "-c",
                        str(src), "-o", tmp + "/t.bc"], check=True, capture_output=True)
        subprocess.run(["opt-10", "-mem2reg", tmp + "/t.bc", "-o", tmp + "/s.bc"], check=True, capture_output=True)
        run = subprocess.run([str(BINARY), tmp + "/s.bc"], check=True, capture_output=True, env=env)
        found = [json.loads(l) for l in run.stdout.decode().splitlines() if l.startswith("{")]
        lines = (head + body).splitlines()
        return found, lines


@unittest.skipUnless(BINARY.exists(), "build/typed-intover is not built")
class TypedIntover(unittest.TestCase):
    def check(self, body, suffix=".c", open_program=False, head=None):
        found, lines = analyse(body, suffix, open_program, head)
        want_must = {i + 1 for i, l in enumerate(lines) if "/*MUST*/" in l}
        want_pot = {i + 1 for i, l in enumerate(lines) if "/*POT*/" in l}
        got_must = {f["line"] for f in found if f["tier"] == "must"}
        got_pot = {f["line"] for f in found if f["tier"] == "potential"}
        self.assertEqual(got_must, want_must, "must-tier lines\n" + "\n".join(
            "%d: %s" % (n, lines[n - 1]) for n in sorted(got_must ^ want_must)))
        self.assertTrue(want_pot <= got_pot, "missing potential lines %r" % sorted(want_pot - got_pot))
        return found

    # ------------------------------------------------------------------ positive controls
    def test_constant_extremes(self):
        f = self.check("""
void a(void) { int x = INT_MAX; int y = x + 1; /*MUST*/
  use(y); }
void b(void) { int x = INT_MIN; x--; /*MUST*/
  use(x); }
void c(void) { long long x = LLONG_MAX; use(x * x); /*MUST*/
}
void d(void) { int x = INT_MAX; if (x > 0) { int y = x * 2; /*MUST*/
  use(y); } }
void ok(void) { int x = 2; use(x + 1); use(x * x); x--; use(x); }
""")
        self.assertEqual({x["kind"] for x in f}, {"signed_overflow_const"})

    def test_input_sources(self):
        self.check("""
void a(void) { int x = 0; fscanf(stdin, "%d", &x); use(x + 1); /*MUST*/
}
void b(void) { int x = rand(); int y = rand(); use(x * y); /*MUST*/
}
void c(void) { char buf[32] = ""; int x = 0; if (fgets(buf, sizeof buf, stdin) != NULL) x = atoi(buf); use(x - 1); /*MUST*/
}
void d(FILE *f) { int c = getc(f); use(c * 0x01010101); /*MUST*/
}
void e(FILE *f) { struct { int w, h; } hdr; if (fread(&hdr, sizeof hdr, 1, f) != 1) return; use(hdr.w * hdr.h); /*MUST*/
}
void g(void) { char buf[64]; if (!fgets(buf, sizeof buf, stdin)) return; long v = strtol(buf, NULL, 10); use(v + 1); /*MUST*/
}
void h(int fd) { char buf[32]; long n = read(fd, buf, 31); if (n <= 0) return; buf[n] = 0; use(atoi(buf) * 2); /*MUST*/
}
""")

    def test_short_buffer_cannot_hold_every_int(self):
        self.check("""
void a(void) { char buf[6]; if (!fgets(buf, sizeof buf, stdin)) return; use(atoi(buf) * 1000); }
void b(int fd) { char buf[32]; long n = read(fd, buf, 31); if (n != 3) return; buf[n] = 0; use(atoi(buf) * 100000000); }
""")

    def test_guard_leaves_overflowing_values(self):
        self.check("""
void a(void) { int x = 0; scanf("%d", &x); if (x < 100) { use(x * 100000000); /*MUST*/
} }
void b(void) { int x = 0; scanf("%d", &x); if (x > 1000) x = 1000; use(x * 1000); /*MUST*/
}
void c(void) { int x = 0; scanf("%d", &x); if (x > 0) use(x * 2); /*MUST*/
}
""")

    def test_narrow_types(self):
        f = self.check("""
extern void usec(char); extern void uses(short); extern void useu(unsigned char);
void a(void) { char c = CHAR_MAX; c++; /*MUST*/
  usec(c); }
void b(void) { char c = 0; fscanf(stdin, "%c", &c); char r = c + 1; /*MUST*/
  usec(r); }
void d(void) { short s = (short)rand(); if (s > 0) { short r = s * 2; /*MUST*/
  uses(r); } }
void e(void) { char c = CHAR_MAX; char r = c * c; /*MUST*/
  usec(r); }
void ok1(void) { char c = 2; c++; usec(c); char r = c * c; usec(r); }
void ok2(void) { char c = 0; fscanf(stdin, "%c", &c); if (c < CHAR_MAX) { char r = c + 1; usec(r); } }
void ok3(void) { char c = 0; fscanf(stdin, "%c", &c); int r = c + 1; use(r); }
void pot(void) { unsigned char c = 127; c++; /*POT*/
  useu(c); }
""")
        self.assertTrue(all(x["kind"].startswith("narrow_signed_overflow") for x in f))

    def test_unsigned_wrap(self):
        self.check("""
void a(void) { unsigned n = 0; fscanf(stdin, "%u", &n); char *p = malloc(n + 1); /*MUST*/
  use((long)p); }
void b(void) { unsigned w = 0, h = 0; if (fread(&w, 4, 1, stdin) != 1 || fread(&h, 4, 1, stdin) != 1) return; char *p = malloc(w * h); /*MUST*/
  use((long)p); }
void sgn(void) { int n = 0; fscanf(stdin, "%d", &n); int *p = malloc(n * sizeof(int)); /* negative n: a sign conversion, not a wrap */
  use((long)p); unsigned m = (unsigned)n + 1; use(m); }
void hash(FILE *f) { unsigned h = 2166136261u; int c = getc(f); if (c == EOF) return; h ^= (unsigned)c; h *= 16777619u; /*POT*/
  use(h); }
void c(void) { unsigned x = UINT_MAX; use(x + 1); /*POT*/
}
void d(void) { unsigned x = 0; x--; /*POT*/
  use(x); }
void loop1(void) { unsigned n = 0; fscanf(stdin, "%u", &n); while (n--) /*POT*/
  use(1); }
void loop2(void) { unsigned n = 0; fscanf(stdin, "%u", &n); while (--n) /*POT*/
  use(1); }
void unused(void) { unsigned n = 0; fscanf(stdin, "%u", &n); unsigned m = n * 4; /*POT*/
  if (n < 1000) use(m); }
void ok1(void) { unsigned n = 0; fscanf(stdin, "%u", &n); if (n < UINT_MAX) use(n + 1); }
void ok2(void) { unsigned n = 0; fscanf(stdin, "%u", &n); unsigned m = -n; use(m); use(-n - 1); }
void ok3(void) { unsigned x = 5; use(x - 1); use(x + 1); use(x * 2); }
""")

    def test_interprocedural_flows(self):
        self.check("""
static int src(void) { int x = 0; fscanf(stdin, "%d", &x); return x; }
static void sink(int v) { use(v + 1); /*MUST*/
}
void a(void) { sink(src()); }
struct box { int pad; int v; };
static void sink2(struct box *b) { use(b->v * 2); /*MUST*/
}
void b(void) { struct box b; b.pad = 0; b.v = rand(); sink2(&b); }
static int g;
static void sink3(void) { use(g - 1); /*MUST*/
}
void c(void) { g = INT_MIN; sink3(); }
static void sink4(int *arr) { int d = arr[2]; d++; /*MUST*/
  use(d); }
void d(void) { int arr[5]; arr[2] = INT_MAX; sink4(arr); }
static void (*fp)(int) = sink;
static int flag;
static void sink5(int v) { if (flag) use(v + 2); /*MUST*/
}
void e(void) { flag = 1; sink5(INT_MAX); }
void ok(void) { flag = 0; sink5(INT_MAX); sink(2); }
""")

    def test_control_flow_constructs(self):
        self.check("""
static const int T = 1; static int five = 5;
static int yes(void) { return 1; }
void a(void) { int x = 0, i; for (i = 0; i < 1; i++) x = INT_MAX; for (i = 0; i < 1; i++) use(x + 1); /*MUST*/
}
void b(void) { int x = 0; if (T) x = INT_MAX; if (five == 5) use(x + 1); /*MUST*/
}
void c(void) { int x = 0; switch (6) { case 6: x = INT_MAX; break; default: x = 1; } while (1) { use(x + 1); /*MUST*/
  break; } }
void d(void) { int x = 0; if (yes()) x = INT_MAX; else x = 1; goto l; l: use(x + 1); /*MUST*/
}
void ok1(void) { int x = 0; if (!T) x = INT_MAX; use(x + 1); }
void ok2(void) { int x = 0; if (opaque(1)) x = INT_MAX; else x = 1; use(x + 1); }
void ok3(void) { int x = INT_MAX; if (five != 5) use(x + 1); }
""")

    def test_alternative_outcomes_of_input_apis(self):
        self.check("""
void a(void) { int x = 0; if (rand() % 2) fscanf(stdin, "%d", &x); else x = 2; if (rand() % 2) use(x + 1); /*MUST*/
  else if (x < INT_MAX) use(x + 1); }
void ok(void) { int x = 0; if (rand() % 2) fscanf(stdin, "%d", &x); else x = 2; if (x < INT_MAX) use(x + 1); }
""")

    # ------------------------------------------------------------------ adversarial correct code
    def test_dominating_range_checks(self):
        self.check("""
void a(void) { int x = 0; scanf("%d", &x); if (x < INT_MAX) use(x + 1); }
void b(void) { int x = 0; scanf("%d", &x); if (x >= INT_MAX) return; use(x + 1); }
void c(void) { int x = 0; scanf("%d", &x); if (x == INT_MAX) abort(); use(x + 1); }
void d(void) { int x = 0; scanf("%d", &x); if (x > 1000 || x < -1000) return; use(x * 1000); }
void e(void) { int x = 0; scanf("%d", &x); if (x > 0 && x < 1000) use(x * 1000); }
void f(void) { int x = 0; scanf("%d", &x); if ((unsigned)x > 1000u) return; use(x * 1000); }
void g(void) { int x = 0; scanf("%d", &x); if ((long)x + 1 > INT_MAX) return; use(x + 1); }
void h(void) { int x = 0; scanf("%d", &x); assert(x < 1000 && x > -1000); use(x * 1000); }
void i(void) { int x = 0; scanf("%d", &x); if (x > 1000) x = 1000; if (x < -1000) x = -1000; use(x * 1000); }
void j(void) { int x = 0; scanf("%d", &x); int y = x > 1000 ? 1000 : x < -1000 ? -1000 : x; use(y * 1000); }
""")

    def test_checks_through_copies_and_flags(self):
        self.check("""
struct s { int v; };
void a(void) { int x = 0; scanf("%d", &x); int y = x; if (y > 1000 || y < -1000) return; use(x * 1000); }
void b(void) { int x = 0; scanf("%d", &x); int ok = x < INT_MAX; if (ok) use(x + 1); }
void c(void) { int x = 0; scanf("%d", &x); int bad = 0; if (x == INT_MAX) bad = 1; if (!bad) use(x + 1); }
void d(void) { struct s p; p.v = 0; scanf("%d", &p.v); struct s q = p; if (q.v > 100 || q.v < -100) return; use(p.v * 1000); }
void e(void) { int x = 0; scanf("%d", &x); long w = x; if (w * 2 > INT_MAX || w * 2 < INT_MIN) return; use(x * 2); }
void f(void) { int x = 0, lim = 0; scanf("%d %d", &x, &lim); if (x >= lim) return; use(x + 1); }
void g(void) { int a = 0, b = 0; scanf("%d %d", &a, &b); if (b > 0 && a > INT_MAX - b) return; if (b < 0 && a < INT_MIN - b) return; use(a + b); }
""")

    def test_checks_in_helpers(self):
        self.check("""
extern int valid(int); extern void sanitize(int *); extern void die(const char *) __attribute__((noreturn));
static int in_range(int v) { return v > -1000 && v < 1000; }
static int in_range2(int v) { if (v > 1000) return 0; if (v < -1000) return 0; return 1; }
static void require(int v) { if (v >= 1000 || v <= -1000) exit(1); }
static void clampp(int *p) { if (*p > 100) *p = 100; if (*p < -100) *p = -100; }
void a(void) { int x = 0; scanf("%d", &x); if (!in_range(x)) return; use(x * 1000); }
void b(void) { int x = 0; scanf("%d", &x); if (in_range2(x)) use(x * 1000); }
void c(void) { int x = 0; scanf("%d", &x); require(x); use(x * 1000); }
void d(void) { int x = 0; scanf("%d", &x); clampp(&x); use(x * 1000); }
void e(void) { int x = 0; scanf("%d", &x); if (!valid(x)) return; use(x + 1); }
void f(void) { int x = 0; scanf("%d", &x); sanitize(&x); use(x + 1); }
void g(void) { int x = 0; scanf("%d", &x); if (x == INT_MAX) die("too big"); use(x + 1); }
void h(void) { int x = 0; scanf("%d", &x); if (abs(x) < 1000) use(x * 1000); }
void i(void) { int x = 0; scanf("%d", &x); if (labs((long)x) <= (long)sqrt((double)INT_MAX)) use(x * x); }
""")

    def test_constant_under_undetermined_check_is_not_must(self):
        self.check("""
#include <inttypes.h>
void a(void) { int x = INT_MAX; if (labs((long)x) <= (long)sqrt((double)INT_MAX)) use(x * x); /*POT*/
}
void b(void) { int x = INT_MAX; if (opaque(x)) use(x + 1); /*POT*/
}
void c(void) { long long x = LLONG_MAX; if (imaxabs((intmax_t)x) <= sqrtl((long double)LLONG_MAX)) use(x * x); /*POT*/
}
""")

    def test_string_and_stream_state_checks(self):
        self.check("""
void a(void) { char buf[32]; if (!fgets(buf, sizeof buf, stdin)) return; if (strlen(buf) > 5) return; use(atoi(buf) * 1000); }
void b(void) { char buf[32]; if (!fgets(buf, sizeof buf, stdin)) return; int x = atoi(buf); if (strcmp(buf, "7") != 0) return; use(x * 1000000000); }
void c(FILE *f) { unsigned u = getc(f); if (feof(f) || ferror(f)) return; use(u * 0x01000000u); }
void d(FILE *f) { int c = getc(f); if (c == EOF) return; use(c * 0x00800000); }
void e(FILE *f) { unsigned char h[8]; if (fread(h, 1, 8, f) != 8) return; if (memcmp(h, "RIFF", 4)) return; int n = h[4] | h[5] << 8; use(n * 30000); }
void g(FILE *f) { int x = 0; if (fscanf(f, "%d", &x) != 1) return; if (x < 0 || x > 9) return; use(x * 100000000); }
void h(void) { int x = 0; sscanf("12", "%d", &x); use(x + 1); }
void i(FILE *f) { int x = 0; if (fscanf(f, "%3d", &x) != 1) return; use(x * 1000000); }
""")

    def test_arithmetic_that_cannot_overflow(self):
        self.check("""
void a(void) { int x = 0; scanf("%d", &x); use((long long)x * 2); use((long)x + 1); }
void b(void) { int x = rand() % 100; use(x * 1000); use((rand() & 0xff) * 1000); }
void c(void) { int x = 0; scanf("%d", &x); use((x & 0xffff) * 30000); use((x >> 16) + 1); }
void d(void) { unsigned char c = 0; scanf("%c", &c); int v = c * 256 + c; use(v); c++; use(c); }
void e(void) { int r; int x = 0, y = 0; scanf("%d %d", &x, &y); if (__builtin_add_overflow(x, y, &r)) return; use(r); }
void f(void) { int x = 0; scanf("%d", &x); use(x / 2 + 1); use(x % 7 + 1); }
void g(void) { short s = 0; scanf("%hd", &s); int v = s * s; use(v); use(s + 1); }
""")

    def test_aliases_and_partial_views(self):
        self.check("""
void a(int k) { int x = 0, y = 0; scanf("%d", &x); int *p = k ? &x : &y; if (*p > 100 || *p < -100) return; use(x * 1000); }
void b(void) { union { int i; unsigned char c[4]; } u; u.i = 0; scanf("%d", &u.i); if (u.c[3] != 0 || u.c[2] != 0) return; use(u.i * 30000); }
void c(void) { int x = 0; scanf("%d", &x); ((char *)&x)[3] = 0; ((char *)&x)[2] = 0; use(x * 30000); }
void d(void) { int x = 0; scanf("%d", &x); switch (x) { case 1: case 2: use(x * 1000000000); break; default: break; } }
void e(FILE *f) { int a = 1, b = 1; if (fscanf(f, "%d %d", &a, &b) == 1) use(b + INT_MAX - 1); }
void g(void) { int x = 0; scanf("%d", &x); if ((short)x != x) return; use(x * 60000); }
void h(void) { int x = 0; scanf("%d", &x); if (x & 0xffff0000) return; use(x * 30000); }
void i(void) { int x = 0; scanf("%d", &x); long y = (long)x * 4; if (y > 1000 || y < -1000) return; use(x * 1000000); }
void j(void) { int x = 0; scanf("%d", &x); int y = x; scanf("%d", &x); if (x > 10 || x < -10) return; use(x * 1000); use((long)y); }
static int *keep; static void remember(int *p) { keep = p; }
void k(void) { int x = 0; scanf("%d", &x); remember(&x); *keep = 3; use(x * 1000000); }
""")

    def test_loops(self):
        self.check("""
void a(void) { int n = 0, i, sum = 0; scanf("%d", &n); for (i = 0; i < n; i++) sum += i; use(sum); }
void b(void) { int x = 0; do { scanf("%d", &x); } while (x < 0 || x > 100); use(x * 1000); }
void c(void) { int x = 0; scanf("%d", &x); while (x > 1000 || x < -1000) x /= 2; use(x * 1000); }
void d(void) { int x = 0, i; scanf("%d", &x); for (i = 0; i < 100; i++) if (i == x) return; use(x + 1); }
void e(void) { int x = 0, i; scanf("%d", &x); for (i = 0; i < 5; i++) { if (x > 100) x = 100; } use(x + 1); }
void f(void) { int i; unsigned h = 5381; for (i = 0; i < 64; i++) h = h * 33 + (unsigned)getchar(); use(h); }
""")

    def test_cpp_reference_and_object(self):
        self.check("""
struct holder { int v; holder(int x) : v(x) {} ~holder() { use(v + 1); /*MUST*/
} };
static void fill(int &r) { r = INT_MAX; }
void a() { int x = 0; fill(x); holder h(x); }
struct base { virtual void act(int v) const = 0; virtual ~base() {} };
struct impl : base { void act(int v) const { use(v * 2); /*MUST*/
} };
void b() { const base &o = impl(); o.act(INT_MAX); }
void ok() { holder h(2); const base &o = impl(); o.act(3); }
""", ".cpp")

    def test_cpp_containers(self):
        self.check("""
#include <vector>
#include <list>
static void sinkv(std::vector<int> v) { int d = v[2]; use(d + 1); /*MUST*/
}
static void sinkl(std::list<int> l) { int d = l.back(); use(d * 2); /*MUST*/
}
static void okv(std::vector<int> v) { int d = v[2]; if (d < INT_MAX) use(d + 1); }
static void okl(std::list<int> l) { int d = l.back(); if (d > -1000 && d < 1000) use(d * 2); }
void a() { int x = 0; fscanf(stdin, "%d", &x); std::vector<int> v;
  v.insert(v.end(), 1, x); v.insert(v.end(), 1, x); v.insert(v.end(), 1, x); sinkv(v); okv(v); }
void b() { int x = 0; fscanf(stdin, "%d", &x); std::list<int> l;
  l.push_back(x); l.push_back(x); l.push_back(x); sinkl(l); okl(l); }
void c() { std::vector<int> v; v.insert(v.end(), 1, 2); v.insert(v.end(), 1, 2); v.insert(v.end(), 1, 2); sinkv(v); }
extern void usec(char);
static void sinkc(std::vector<char> v) { char d = v[2]; char r = d + 1; /*MUST*/
  usec(r); }
static void okc(std::vector<char> v) { char d = v[2]; if (d < CHAR_MAX) { char r = d + 1; usec(r); } }
void d() { char x = 0; fscanf(stdin, "%c", &x); std::vector<char> v;
  v.insert(v.end(), 1, x); v.insert(v.end(), 1, x); v.insert(v.end(), 1, x); sinkc(v); okc(v); }
void e() { char buf[8]; char x = 0; fscanf(stdin, "%c", &x); memset(buf, x, 4); if (buf[1] < 100) return; char r = buf[3] + 100; /*MUST*/
  usec(r); }
""", ".cpp")

    # ------------------------------------------------------------------ repair round 1 (verifier defects 1-6)
    def test_call_that_may_not_return_does_not_merge_rejected_values(self):
        # defect 1: error handlers are ordinary functions (extern, through a pointer, variadic); the world that
        # called one must not contribute values after the 'if'
        self.check("""
#include <stdarg.h>
#include <error.h>
#include <err.h>
#include <signal.h>
extern void fatal(const char *msg); extern void usage(void); extern void trace(const char *); extern int verbose;
struct err_mgr { void (*error_exit)(struct err_mgr *); };
static void die(const char *fmt, ...) { va_list ap; va_start(ap, fmt); vfprintf(stderr, fmt, ap); va_end(ap); exit(1); }
static void check_all(int count, ...) { va_list ap; va_start(ap, count);
  for (int i = 0; i < count; i++) { int v = va_arg(ap, int); if (v < 0 || v > 1000) exit(1); } va_end(ap); }
static void check_range(int n) { if (n < 0 || n > 1000) fatal("range"); }
#define CHECK(c) do { if (!(c)) fatal(#c); } while (0)
int *a(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) fatal("read error"); if (n < 0 || n > 1000) fatal("count out of range"); return malloc(n * 4); }
int b(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) die("bad header\\n"); if (n < 0 || n > 4096) die("bad size\\n"); return n * 1024; }
int c(FILE *f, struct err_mgr *err) { int width = 0; if (fscanf(f, "%d", &width) != 1) (*err->error_exit)(err);
  if (width <= 0 || width > 65500) (*err->error_exit)(err); return width * 3; }
int d(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) error(EXIT_FAILURE, 0, "cannot read count"); if (n > 100000 || n < 0) usage(); return n * 1000; }
int e(FILE *f) { int w, h; if (fscanf(f, "%d %d", &w, &h) != 2) die("bad header\\n"); if (w < 1 || w > 4096 || h < 1 || h > 4096) die("bad size %dx%d\\n", w, h); return w * h; }
int g(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0) fatal("neg"); if (n > 1000) fatal("big"); return n * 4000; }
int h(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; CHECK(n >= 0 && n < 1000); return n * 1000000; }
int i(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; check_range(n); return n * 1000000; }
int j(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) fatal("big"); else trace("ok"); return n * 1000000; }
int k(FILE *f) { int n; for (;;) { if (fscanf(f, "%d", &n) != 1) return 0; if (n >= 0 && n < 100) break; trace("again"); } return n * 20000000; }
int l(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) raise(SIGABRT); return n * 1000000; }
int m(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) err(1, "read"); if (n < 0 || n > 1000) errx(1, "range"); return n * 1000000; }
int o(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) { if (verbose) trace("range"); else exit(2); } return n * 1000000; }
int p(FILE *f) { int x, y; if (fscanf(f, "%d %d", &x, &y) != 2) return 0; check_all(2, x, y); return x * y * 3000; }
int q(FILE *f) { int n, r = -1; if (fscanf(f, "%d", &n) != 1) goto fail; if (n < 0 || n > 1000) { trace("range"); goto fail; } r = n * 4000; fail: return r; }
""")

    def test_call_that_may_not_return_keeps_true_findings(self):
        # the unchecked side of a too-weak guard still overflows; an unconditional unknown call changes nothing
        f = self.check("""
#include <error.h>
extern void fatal(const char *msg); extern void trace(const char *);
int a(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 1000) fatal("big"); return n * 4; /*MUST*/
}
int b(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; trace("read count"); return n * 4; /*MUST*/
}
int c(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 1000) error(0, 0, "large value"); return n * 4; /*MUST*/
}
int d(FILE *f) { int n, m = INT_MAX; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 10) { trace("big"); m = 0; } return m + 1; /*MUST*/
}
int ok(FILE *f) { int n, m = 0; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 10) { trace("big"); m = INT_MAX; } return m + 1; }
int e(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 1000) return -1; trace("accepted"); return n * 4; /*MUST*/
}
int g(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 1000) { trace("large"); return n * 4; /*MUST*/
  } return 0; }
""")
        wit = [x["detail"]["witness"]["lhs"] for x in f if x["tier"] == "must" and x["detail"]["context"] == "a"]
        self.assertEqual(wit, ["-2147483648"])  # the only overflowing values left are the negative ones

    def test_input_used_as_index_or_pointer_offset(self):
        # defect 2: a table lookup or a pointer comparison that depends on the input is a check of the input
        self.check("""
static const unsigned char accepted[256] = { [0 ... 99] = 1 };
static const char grid[4][4] = { {1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1} };
int a(FILE *f) { int c = getc(f); if (c == EOF) return 0; if (!accepted[c]) return 0; return c * 20000000; }
char *b(FILE *f) { unsigned char data[4096]; uint32_t len; if (fread(&len, sizeof len, 1, f) != 1) return NULL;
  unsigned char *p = data + 4, *end = data + sizeof data; if (p + len > end) return NULL; return malloc(len + 1); }
int c(FILE *f, const char *valid) { int c = getc(f); if (c == EOF) return 0; if (!valid[c]) return 0; return c * 20000000; }
void *d(FILE *f) { static char pool[1 << 16]; unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; char *q = pool + n; if (q - pool > 100) return 0; return malloc(n + 4294967290u); }
void *e(FILE *f) { static int arr[64]; unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; if (&arr[n] >= &arr[64]) return 0; return malloc(n + 4294967290u); }
int g(FILE *f) { char seen[256] = {0}; int c = getc(f); if (c == EOF) return 0; seen[c] = 1; int k = 0;
  if (seen[200] || seen[255] || seen[150] || seen[130]) k = 1; if (k) return 0; return c * 20000000; }
void *h(FILE *f) { unsigned r, c; if (fscanf(f, "%u %u", &r, &c) != 2) return 0; if (r > 3 || c > 3) return 0; if (!grid[r][c]) return 0; return malloc(r - c); }
int i(FILE *f, char *tab) { int c = getc(f); if (c == EOF) return 0; tab[c] = 1; if (tab[255] || tab[254]) return 0; return c * 8421505; }
int j(FILE *f) { int c = getc(f); if (c == EOF) return 0; if (!strchr("0123456789", c)) return 0; return c * 20000000; }
""")
        self.check("""
#include <ctype.h>
int a(FILE *f) { int c = getc(f); if (c == EOF) return 0; if (!isdigit(c)) return 0; return (c - '0') * 200000000; }
int b(FILE *f) { int c = getc(f); if (c == EOF) return 0; return c * 20000000; /*MUST*/
}
static int tab[100];
int c(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; if (n > 100) return 0; return tab[n - 1]; /*MUST*/
}
""")

    def test_strtol_end_pointer_checks(self):
        # defect 3: the end pointer is correlated with the text and with the converted value
        self.check("""
struct pv { char *end; long v; };
int a(FILE *fp) { char buf[32], *end; if (!fgets(buf, sizeof buf, fp)) return 0; long v = strtol(buf, &end, 10);
  if (end == buf || end - buf > 4) return 0; int x = (int)v; return x * 1000; }
int b(FILE *fp) { char buf[32], *end; if (!fgets(buf, sizeof buf, fp)) return 0; long v = strtol(buf, &end, 10); if (end - buf != 3) return 0; return (int)v * 1000000; }
int c(FILE *fp) { char buf[32], *end; if (!fgets(buf, sizeof buf, fp)) return 0; long v = strtol(buf, &end, 10);
  size_t len = (size_t)(end - buf); if (len == 0 || len > 3) return 0; return (int)v * 1000000; }
int d(FILE *fp) { char buf[32]; struct pv s; if (!fgets(buf, sizeof buf, fp)) return 0; s.v = strtol(buf, &s.end, 10); if (s.end > buf + 3) return 0; return (int)s.v * 1000000; }
int e(FILE *fp) { char buf[32], *end; if (!fgets(buf, sizeof buf, fp)) return 0; long v = strtol(buf, &end, 10); if (*end != '%') return -1; if (end[-4] != ' ') return -1; return (int)v * 1000000; }
int g(FILE *fp) { char buf[32], *end; if (!fgets(buf, sizeof buf, fp)) return 0; long v = strtol(buf, &end, 10); int x = (int)v; return x * 1000; /*MUST*/
}
int h(FILE *fp) { char buf[32]; if (!fgets(buf, sizeof buf, fp)) return 0; long v = strtol(buf, NULL, 10); int x = (int)v; return x * 1000; /*MUST*/
}
""")

    def test_buffer_changed_between_read_and_conversion(self):
        # defect 4: only the terminator at the reported length (buf[n] = 0, n = return value of the read) keeps the contract
        self.check("""
#include <sys/socket.h>
static int field(FILE *fp, unsigned width) { char buf[16]; if (width > 4) width = 4; if (!fgets(buf, sizeof buf, fp)) return 0; buf[width] = '\\0'; return atoi(buf); }
int a(FILE *fp, unsigned w) { return field(fp, w) * 1000; }
int b(FILE *fp) { char buf[32]; if (!fgets(buf, sizeof buf, fp)) return 0; buf[4] = 0; return atoi(buf) * 100000; }
int c(int fd) { char buf[32]; ssize_t n = recv(fd, buf, sizeof buf - 1, 0); if (n < 2 || n > 5) return 0; buf[n - 1] = 0; return atoi(buf) * 100000; }
int d(FILE *fp) { char buf[32]; if (!fgets(buf, sizeof buf, fp)) return 0; char *p = strchr(buf, '.'); if (!p || p - buf > 4) return 0; *p = 0; return atoi(buf) * 100000; }
int e(int fd) { char buf[32]; ssize_t n = recv(fd, buf, sizeof buf - 1, 0); if (n != 4) return 0; buf[n] = 0; return atoi(buf) * 100000; }
int g(int fd, size_t keep) { char buf[32]; ssize_t n = recv(fd, buf, sizeof buf - 1, 0); if (n <= 0) return 0; if (keep > 3) keep = 3; buf[keep] = 0; return atoi(buf) * 1000000; }
int h(int fd) { char buf[32]; ssize_t n = recv(fd, buf, sizeof buf - 1, 0); if (n <= 0) return 0; buf[n] = 0; buf[n > 3 ? 3 : n] = 0; return atoi(buf) * 1000000; }
int i(FILE *fp) { char buf[32]; if (!fgets(buf, sizeof buf, fp)) return 0; buf[strcspn(buf, "\\n")] = 0; if (strlen(buf) > 4) return 0; return atoi(buf) * 100000; }
int j(int fd) { char buf[32]; ssize_t n = recv(fd, buf, sizeof buf - 1, 0); if (n <= 0) return 0; buf[n] = 0; return atoi(buf) * 1000; /*MUST*/
}
int k(int fd) { char buf[32]; int n = recv(fd, buf, sizeof buf - 1, 0); if (n == -1 || n == 0) return 0; buf[n] = '\\0'; int v = atoi(buf); return v + 1; /*MUST*/
}
""")

    def test_unsigned_wrap_checked_or_reduced_is_not_must(self):
        # defect 5: a comparison of the wrapped result is a check; masks, shifts, modulo and truncation reduce it
        self.check("""
struct ring { uint32_t head, tail, size; };
static unsigned buckets[1024]; static int ringbuf[64];
extern int lookup(unsigned); extern void put8(unsigned char); extern void lag(int); extern void visit(unsigned);
static int add_ok(unsigned a, unsigned b) { return a + b >= a; }
static int too_big(unsigned v) { return v > 4096; }
void *a(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return NULL; unsigned total = n + 16u; /*POT*/
  if (total < n) return NULL; return malloc(total); }
size_t b(FILE *f) { size_t size; if (fscanf(f, "%zu", &size) != 1) return 0; size_t rest = size - 12; if (rest > size) return 0; use(rest); return rest; }
size_t c(FILE *f) { size_t n; if (fscanf(f, "%zu", &n) != 1) return 0; size_t r = (n + 7) & ~(size_t)7; if (r < n) return 0; use(r); return r; }
int d(FILE *f) { uint32_t x, y; if (fread(&x, sizeof x, 1, f) != 1 || fread(&y, sizeof y, 1, f) != 1) return 0; return (int32_t)(x - y) > 0; }
int e(FILE *f) { uint32_t w[4]; if (fread(w, sizeof w[0], 4, f) != 4) return 0; uint32_t sum = w[0] + w[1] + w[2]; return sum == w[3]; }
int g(FILE *f, struct ring *r) { uint32_t head, tail; if (fread(&head, 4, 1, f) != 1 || fread(&tail, 4, 1, f) != 1) return -1;
  uint32_t used = head - tail; if (used > r->size) return -1; return (int)(r->size - used); }
unsigned h(FILE *f) { unsigned i; if (fscanf(f, "%u", &i) != 1) return 0; use(ringbuf[(i + 1) % 64]); return (i - 1) & 15; }
void i(FILE *f) { uint32_t key; if (fread(&key, sizeof key, 1, f) != 1) return; uint32_t hh = (2166136261u ^ (key & 0xff)) * 16777619u; buckets[hh % 1024]++; }
uint32_t j(FILE *f) { uint32_t seed; if (fscanf(f, "%u", &seed) != 1) return 0; seed = seed * 1103515245u + 12345u; use((seed >> 16) & 0x7fff); return (seed >> 16) & 0x7fff; }
int k(FILE *f) { unsigned key; if (fscanf(f, "%u", &key) != 1) return 0; return lookup(key * 2654435761u) + lookup(key * 1103515245u); }
void *l(FILE *f) { unsigned x, y; if (fscanf(f, "%u %u", &x, &y) != 2) return 0; unsigned s = x + y; if (s < y) return 0; return malloc(s); }
void *m(FILE *f) { size_t n; if (fscanf(f, "%zu", &n) != 1) return 0; size_t sz = n * 24; if (sz / 24 != n) return 0; return malloc(sz); }
void *o(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; if (!add_ok(n, 16)) return 0; return malloc(n + 16); }
void *p(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; unsigned t = n + 16; if (t < n) t = UINT_MAX; return malloc(t); }
void q(FILE *f) { uint32_t x, y; if (fread(&x, 4, 1, f) != 1 || fread(&y, 4, 1, f) != 1) return; uint32_t dd = x - y; if ((int32_t)dd < 0) return; if (dd > 1000) return; lag((int)dd); }
void *r(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; if (n > 4000) return 0; if (too_big(n + 16)) return 0; return malloc(n + 16); }
void s(FILE *f) { unsigned x, y; if (fscanf(f, "%u %u", &x, &y) != 2) return; put8((unsigned char)(x + y)); }
void t(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return; if (n == 0 || n > 100) return; for (unsigned i = 0; i < n - 1; i++) visit(i); }
void *u(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; unsigned tt = n + 16; if (tt < 16) return 0; return malloc(tt); }
struct sink { unsigned size, off; }; static unsigned g_total;
int w(FILE *f, struct sink *sk) { unsigned len; if (fscanf(f, "%u", &len) != 1) return -1; sk->size = len + 64; if (sk->size < len) return -1; return 0; }
int x(FILE *f) { unsigned len; if (fscanf(f, "%u", &len) != 1) return -1; g_total = len + 64; if (g_total < len) { g_total = 0; return -1; } use(g_total); return 0; }
unsigned v(FILE *f) { unsigned x; if (fscanf(f, "%u", &x) != 1) return 0; unsigned df = x - 10; return x >= 10 ? df : 0; }
""")

    def test_unsigned_wrap_used_unchecked_is_must(self):
        self.check("""
static int tab[100]; unsigned g_size;
void *a(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; if (n + 16 > 4096) return 0; return malloc(n + 16); /*MUST*/
}
int b(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return 0; if (n > 100) return 0; return tab[n - 1]; /*MUST*/
}
void c(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return; g_size = n * 4; /*POT*/
}
void c2(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return; g_size = n * 4; /*MUST*/
  use(g_size); }
void *d(FILE *f) { uint32_t w, h; if (fread(&w, 4, 1, f) != 1 || fread(&h, 4, 1, f) != 1) return NULL; uint32_t n = w * h; /*MUST*/
  return malloc(n); }
void e(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return; unsigned long total = (unsigned long)(n + 1) * 8; /*MUST*/
  use((long)total); }
""")

    def test_narrow_result_checked_before_use(self):
        # defect 6: the converted char/short value is range-checked before any use
        self.check("""
extern void put(int);
static const int pw[10] = {1,10,100,1000,10000,100000,1000000,10000000,100000000,1000000000};
int a(FILE *f) { char c; if (fscanf(f, "%c", &c) != 1) return -1; c -= '0'; /*POT*/
  if (c < 0 || c > 9) return -1; return c; }
int b(FILE *f) { char c; if (fscanf(f, "%c", &c) != 1) return -1; c -= '0'; if (c < 0 || c > 9) return -1; return pw[(int)c]; }
int c(FILE *f) { char c; if (fscanf(f, "%c", &c) != 1) return -1; c -= 'A'; if ((unsigned char)c > 25) return -1; put(c); return c * 4; }
void d(FILE *f) { short x, y; if (fscanf(f, "%hd %hd", &x, &y) != 2) return; short s = x + y; if ((x > 0 && y > 0 && s < 0) || (x < 0 && y < 0 && s >= 0)) return; put(s); }
int e(FILE *f) { char c; if (fscanf(f, "%c", &c) != 1) return 0; char dd = c + 1; return dd > c; }
void g(FILE *f) { char c; if (fscanf(f, "%c", &c) != 1) return; c++; /*MUST*/
  put(c); }
void h(FILE *f) { short x; if (fscanf(f, "%hd", &x) != 1) return; short r = x * 2; /*MUST*/
  put(r); }
""")

    def test_repositioned_stream_and_volatile(self):
        self.check("""
int a(FILE *f) { int c = getc(f); if (c == '-' || c == EOF) return 0; ungetc(c, f); int n; if (fscanf(f, "%d", &n) != 1) return 0; return n - 1; }
int b(FILE *f) { int x, y; if (fscanf(f, "%d", &x) != 1) return 0; if (x < 0 || x > 100) return 0; rewind(f); if (fscanf(f, "%d", &y) != 1) return 0; return y * 1000000; }
int c(FILE *f) { static volatile int mode = 0; int n = 5; if (mode) n = 1; else n = INT_MAX; return n + 1; }
""")


    def test_scanf_count_text_lines_and_seeks(self):
        self.check("""
#include <sys/socket.h>
int a(FILE *fp) { int v, pos; if (fscanf(fp, "%d%n", &v, &pos) != 2) return 0; return v * 4; }
int b(FILE *fp) { int v, pos; if (fscanf(fp, "%d%n", &v, &pos) != 1) return 0; return v * 4; /*MUST*/
}
int c(FILE *fp) { char buf[32]; if (!fgets(buf, sizeof buf, fp)) return 0; int v; memcpy(&v, buf, 4); if (v != 0x0a0a0a0a) return 0; return v * 16; }
int d(FILE *fp) { union { char b[32]; int w[8]; } u; if (!fgets(u.b, sizeof u.b, fp)) return 0; if (u.w[0] != 0x7f0a7f7f) return 0; return u.w[0] * 16; }
int e(FILE *fp) { union { char b[32]; int w[8]; } u; if (fread(u.b, 1, 32, fp) != 32) return 0; return u.w[0] * 16; /*MUST*/
}
int g(FILE *fp) { int x; if (fread(&x, 4, 1, fp) != 1) return 0; if (x < 0 || x > 100) return 0; if (fseek(fp, 0, SEEK_SET)) return 0; int y; if (fread(&y, 4, 1, fp) != 1) return 0; return y * 1000000; }
int h(FILE *fp) { int x; if (fread(&x, 4, 1, fp) != 1) return 0; if (x < 0 || x > 100) return 0; if (fseek(fp, -4, SEEK_CUR)) return 0; int y; if (fread(&y, 4, 1, fp) != 1) return 0; return y * 1000000; }
int i(FILE *fp) { long pos = ftell(fp); int x; if (fread(&x, 4, 1, fp) != 1) return 0; if (x < 0 || x > 100) return 0; fseek(fp, pos, SEEK_SET); int y; if (fread(&y, 4, 1, fp) != 1) return 0; return y * 1000000; }
int j(FILE *fp) { int x; if (fread(&x, 4, 1, fp) != 1) return 0; if (x != 0x1234) return 0; fseek(fp, 12, SEEK_CUR); int y; if (fread(&y, 4, 1, fp) != 1) return 0; return y * 16; /*MUST*/
}
int k(FILE *fp) { int c = getc(fp); if (c == EOF) return 0; if (c < '0' || c > '9') return 0; ungetc(c, fp); c = getc(fp); return (c - '0') * 300000000; }
extern int next_nonspace(FILE *);
int k2(FILE *fp) { int c = next_nonspace(fp); if (c == '-' || c == EOF) return 0; ungetc(c, fp); int n; if (fscanf(fp, "%d", &n) != 1) return 0; return n - 10; }
int l(const char *path) { FILE *fp = fopen(path, "r"); if (!fp) return 0; int x; if (fscanf(fp, "%d", &x) != 1 || x < 0 || x > 100) { fclose(fp); return 0; }
  fclose(fp); fp = fopen(path, "r"); if (!fp) return 0; int y = 0; if (fscanf(fp, "%d", &y) != 1) y = 0; fclose(fp); return y * 1000000; }
int m(int fd) { int x; if (recv(fd, &x, sizeof x, MSG_PEEK) != sizeof x) return 0; if (x < 0 || x > 100) return 0; int y; if (recv(fd, &y, sizeof y, 0) != sizeof y) return 0; return y * 1000000; }
int o(int fd) { int x; if (recv(fd, &x, sizeof x, 0) != sizeof x) return 0; if (x != 7) return 0; int y; if (recv(fd, &y, sizeof y, 0) != sizeof y) return 0; return y * 16; /*MUST*/
}
""")

    def test_more_unsigned_and_guard_idioms(self):
        self.check("""
extern int probe(unsigned);
#define CLAMP(v, lo, hi) ((v) < (lo) ? (lo) : (v) > (hi) ? (hi) : (v))
static const int allowed[3] = { 1, 2, 4 };
struct rec { int id; int qty; };
static int get(FILE *fp, int *out) { int v; if (fscanf(fp, "%d", &v) != 1) return -1; if (v < -100 || v > 100) return -1; *out = v; return 0; }
void *a(FILE *fp) { uint32_t w, h; if (fread(&w, 4, 1, fp) != 1 || fread(&h, 4, 1, fp) != 1) return 0; return calloc(w * h, 8); /*MUST*/
}
int b(FILE *fp) { unsigned lo, hi; if (fscanf(fp, "%u %u", &lo, &hi) != 2) return 0; return probe((lo + hi) / 2); /*POT*/
}
void c(FILE *fp, int *arr) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; if (n > 100) return; for (unsigned i = n - 1; i < n; i--) arr[i] = 0; }
void d(FILE *fp, int *arr) { size_t n; if (fscanf(fp, "%zu", &n) != 1) return; if (n > 100) return; size_t i = n; while (i-- > 0) arr[i] = 0; }
int e(FILE *fp) { int ch = getc(fp); if (ch == EOF) return -1; unsigned dg = (unsigned)ch - '0'; if (dg > 9) return -1; use(dg); return (int)dg; }
unsigned g(FILE *fp) { unsigned x, y; if (fscanf(fp, "%u %u", &x, &y) != 2) return 0; unsigned df = x > y ? x - y : y - x; use(df); return df; }
int h(FILE *fp, size_t size) { size_t start, len; if (fscanf(fp, "%zu %zu", &start, &len) != 2) return 0; size_t end = start + len; if (end < start || end > size) return 0; use(end); return 1; }
int i(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return 0; int df = (int)(n - 5); if (df < 0) return 0; use(n - 5); return df; }
int j(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return 0; if (n < 8) return 0; use(n - 8); if (n == UINT_MAX) return 0; use(n + 1); return 1; }
int k(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n > INT_MAX / 12 || n < INT_MIN / 12) return 0; return n * 12; }
int l(FILE *fp) { int n, ok = 1; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0) ok = 0; if (n > 1000) ok = 0; if (!ok) return 0; return n * 1000000; }
int m(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; n = CLAMP(n, 0, 255); return n * 8000000; }
int o(FILE *fp) { int ch = getc(fp); switch (ch) { case '0': case '1': case '2': return (ch - '0') * 1000000000; default: return 0; } }
int p(FILE *fp) { int n, t; if (fscanf(fp, "%d", &n) != 1) return 0; for (t = 0; t < 3; t++) if (n == allowed[t]) break; if (t == 3) return 0; return n * 500000000; }
int q(FILE *fp) { int x, y; if (get(fp, &x) || get(fp, &y)) return 0; return x * y * 100000; }
int r(FILE *fp) { char buf[64]; int v, used; if (!fgets(buf, sizeof buf, fp)) return 0; if (sscanf(buf, "%d%n", &v, &used) != 1 || used > 3) return 0; return v * 1000000; }
int s(FILE *fp) { struct rec rr[2]; if (fread(rr, sizeof rr[0], 2, fp) != 2) return 0; for (int t = 0; t < 2; t++) if (rr[t].qty < 0 || rr[t].qty > 1000) return 0; return rr[0].qty * rr[1].qty * 1000; }
int t(FILE *fp) { int n, total = 0; for (int z = 0; z < 3; z++) { if (fscanf(fp, "%d", &n) != 1) break; if (n < 0 || n > 1000) continue; total += n * 100000; } return total; }
int u(FILE *fp) { unsigned short x, y; if (fread(&x, 2, 1, fp) != 1 || fread(&y, 2, 1, fp) != 1) return 0; if (x > 1000 || y > 1000) return 0; return x * y; }
int v(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0) n = -n; /*MUST*/
  return n; }
""")
        self.check("""
#include <stdexcept>
int a(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; try { if (n < 0 || n > 1000) throw std::out_of_range("n"); } catch (const std::exception &) { return 0; } return n * 1000000; }
int b(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; try { if (n < 0 || n > 1000) throw 1; } catch (int) { n = 0; } return n * 1000000; }
""", ".cpp")


    def test_wraps_that_cancel_and_allocation_bounds(self):
        self.check("""
extern void put(int);
void a(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; use(n - 1 + 1); unsigned m = n - 8; m += 8; use(m); }
void b(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; unsigned m = n - 8; /*MUST*/
  m += 4; use(m); }
void c(FILE *fp) { unsigned x, y; if (fscanf(fp, "%u %u", &x, &y) != 2) return; if (y == 0 || y > 100 || x > 100) return; use(x - 1 + y); }
void d(FILE *fp) { unsigned st, en; if (fscanf(fp, "%u %u", &st, &en) != 2) return; if (en > 1000 || st > en + 1) return; use(en - st + 1); }
void e(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; if (n == 0 || n > 0x80000000u) return; use(n * 2 - 2); }
void g(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; use(n * 4 + 16); /*MUST*/
}
void h(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; use((n + 1) * 8ul); /*MUST*/
}
void i(FILE *fp) { char ch; if (fscanf(fp, "%c", &ch) != 1) return; ch++; ch--; put(ch); }
void j(FILE *fp) { char ch; if (fscanf(fp, "%c", &ch) != 1) return; ch = ch + 1; ch = ch - 1; put(ch); }
void k(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return; unsigned m = n + 1; /*MUST*/
  m += 1; use(m); }
void *l(FILE *fp) { size_t n; if (fscanf(fp, "%zu", &n) != 1) return 0; char *p = malloc(n); if (!p) return 0; return realloc(p, n + 1); }
void *m(FILE *fp, void *src) { size_t n; if (fread(&n, sizeof n, 1, fp) != 1) return 0; long *p = calloc(n, sizeof *p); if (!p) return 0; memcpy(p, src, n * sizeof *p); return p; }
void *o(FILE *fp) { unsigned n; if (fscanf(fp, "%u", &n) != 1) return 0; char *p = malloc(n); if (!p) return 0; use(n + 1); /*MUST*/
  return p; }
void *p(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; char *q = malloc(n); if (!q) return 0; use(n + 1); /*MUST*/
  return q; }
void *q(FILE *fp) { size_t n; if (fscanf(fp, "%zu", &n) != 1) return 0; return malloc(n + 16); /*MUST*/
}
""")
        self.check("""
char *a(FILE *fp) { size_t n; if (fscanf(fp, "%zu", &n) != 1) return 0; char *p = new char[n]; use((long)(n + 1)); return p; }
struct V { float x, y; };
V *b(FILE *fp) { uint32_t w, h; if (fread(&w, 4, 1, fp) != 1 || fread(&h, 4, 1, fp) != 1) return 0; return new V[w * h]; /*MUST*/
}
""", ".cpp")


    def test_handler_idioms_with_results_and_wrappers(self):
        self.check("""
#include <errno.h>
extern void logmsg(const char *); extern void fatal(const char *); extern void *xmalloc(size_t);
extern int fail(const char *); extern void clamp_or_die(int *); extern int die_int(const char *);
static void require(int ok, const char *msg) { if (!ok) fatal(msg); }
static int in_range(int v) { return v >= 0 && v <= 1000; }
static void bad(const char *m) { logmsg(m); fatal(m); }
int a(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n >= 0 && n <= 1000) { logmsg("ok"); } else { n = 0; } return n * 2000000; }
int b(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n >= 0 && n <= 1000) { logmsg("ok"); } return n * 2000000; /*MUST*/
}
int c(FILE *fp) { int n, status = 0; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) status = fail("range"); if (status) return -1; return n * 2000000; }
int d(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) clamp_or_die(&n); return n * 2000000; }
int e(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; n = (n < 0 || n > 1000) ? die_int("range") : n; return n * 2000000; }
int g(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; (n >= 0 && n <= 1000) || die_int("range"); return n * 2000000; }
int h(FILE *fp) { int n; retry: if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 100) { logmsg("again"); goto retry; } return n * 20000000; }
void *i(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) return 0; int *p = xmalloc(16); p[0] = n * 2000000; return p; }
void *j(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0) return 0; int *p = xmalloc(16); p[0] = n * 2; /*MUST*/
  return p; }
int k(FILE *fp) { int n, kind; if (fscanf(fp, "%d %d", &n, &kind) != 2) return 0; switch (kind) { case 1: break; case 2: break; default: fatal("kind"); }
  if (n < 0 || n > 1000) fatal("range"); return n * 2000000; }
int l(FILE *fp) { int v[3]; for (int t = 0; t < 3; t++) { if (fscanf(fp, "%d", &v[t]) != 1) return 0; if (v[t] < 0 || v[t] > 100) fatal("range"); } return v[0] * v[1] * v[2] * 2000; }
int m(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; require(n >= 0 && n <= 1000, "range"); return n * 2000000; }
int o(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (!in_range(n)) fatal("range"); return n * 2000000; }
int p(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) { errno = ERANGE; perror("n"); exit(1); } return n * 2000000; }
int q(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) bad("range"); return n * 2000000; }
""")
        self.check("""
#include <stdexcept>
extern void logmsg(const char *); extern void throw_range(const char *);
struct Guard { ~Guard() { logmsg("done"); } };
int a(FILE *fp) { Guard g; int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) throw_range("n"); return n * 2000000; }
int b(FILE *fp) { int n; if (fscanf(fp, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) throw std::invalid_argument("n"); return n * 2000000; }
""", ".cpp")


    # ------------------------------------------------------------------ repair round 2
    def test_values_of_any_type_merged_after_a_check_carry_the_check(self):
        """A pointer, a floating value, an unknown value or a memory cell that differs between the outcomes of a range
        check is a record of that check: testing it later validates the input (all correct code, no must)."""
        self.check("""
#include <errno.h>
struct slot { int used; }; static struct slot table[16];
struct parser { const char *error; int value; unsigned len; };
struct ctx { int err; const char *msg; int n; };
static const char *check(int n) { if (n < 0 || n > 1000) return "out of range"; return NULL; }
int g_default_error = 22;
int a01(FILE *f) { int n; const char *err = NULL; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0) err = "negative"; else if (n > 1000) err = "too big";
  if (err) { fprintf(stderr, "%s\\n", err); return -1; } return n * 1000; }
int a02(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (check(n) != NULL) return -1; return n * 1000; }
int a03(FILE *f) { int n; char errbuf[64]; errbuf[0] = 0; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) strcpy(errbuf, "out of range"); if (errbuf[0] != 0) return -1; return n * 1000; }
int a04(FILE *f, int errcode) { int n; int rc = 0; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) rc = errcode; if (rc != 0) return rc; return n * 1000; }
int a05(FILE *f) { int n; int rc = 0; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) rc = g_default_error; if (rc != 0) return -rc; return n * 1000; }
int a06(FILE *f) { int n; double weight = 1.0; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) weight = 0.0; if (weight == 0.0) return -1; return n * 1000; }
int a07(FILE *f) { int n; struct slot *s = NULL; if (fscanf(f, "%d", &n) != 1) return -1; if (n >= 0 && n < 16) s = &table[0]; if (s == NULL) return -1; return n * 100000000; }
int h18(FILE *f) { int n; int *res = NULL; static int cell; if (fscanf(f, "%d", &n) != 1) return 0; if (n >= 0 && n <= 1000) res = &cell; if (!res) return 0; *res = n * 1000; return *res; }
int m2(FILE *f, struct parser *out) { struct parser p; p.error = NULL; if (fscanf(f, "%d", &p.value) != 1) return 0; if (p.value < 0 || p.value > 1000) p.error = "range"; if (p.error) { *out = p; return 0; } return p.value * 1000; }
void m3(FILE *f) { unsigned n; const char *why = NULL; if (fscanf(f, "%u", &n) != 1) return; if (n == 0 || n > 4096) why = "size"; if (why != NULL) { fputs(why, stderr); return; } free(malloc(n - 1)); }
int m4(FILE *f, int *small, int *big) { int n; int *dst; if (fscanf(f, "%d", &n) != 1) return 0; if (n >= 0 && n <= 1000) dst = small; else dst = NULL; if (dst == NULL) return 0; *dst = n * 1000; return 1; }
int m5(FILE *f) { int n; FILE *errs = NULL; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) errs = stderr; if (errs) { fputs("range\\n", errs); return 0; } return n * 1000; }
void m6(FILE *f) { char c; const char *e = NULL; if (fscanf(f, "%c", &c) != 1) return; if (c == 127) e = "max"; if (e) return; c++; printf("%d\\n", c); }
/* the record lives in memory the state does not represent cell by cell */
int b1(FILE *f) { int n; char errbuf[64] = ""; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) strcpy(errbuf, "range"); if (errbuf[0]) return -1; return n * 1000; }
int b2(FILE *f) { int n; char errbuf[64] = ""; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) snprintf(errbuf, sizeof errbuf, "range"); if (strlen(errbuf) > 0) return -1; return n * 1000; }
int b3(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return -1; errno = 0; if (n < 0 || n > 1000) errno = ERANGE; if (errno) return -1; return n * 1000; }
int b4(FILE *f, int *perr) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) *perr = 1; if (*perr) return -1; return n * 1000; }
int b5(FILE *f, struct ctx *c) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) c->msg = "range"; if (c->msg) return -1; return n * 1000; }
static int failed; static void fail(void) { failed = 1; }
int b6(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) fail(); if (failed) return -1; return n * 1000; }
static int nerr; int b7(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) nerr++; if (nerr) return -1; return n * 1000; }
int b8(FILE *f) { int n; char buf[8]; const char *p = buf; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) p++; if (p != buf) return -1; return n * 1000; }
int b9(FILE *f) { int n; char state[40]; memset(state, 0, sizeof state); if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) memset(state, 1, sizeof state); if (state[2]) return -1; return n * 1000; }
int b10(FILE *f) { int n; struct ctx c; memset(&c, 0, sizeof c); if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) { struct ctx e = { 1, "range", 0 }; c = e; } if (c.err) return -1; return n * 1000; }
int b11(FILE *f) { int n; float w = 1.0f; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) w = 2.0f; if (w > 1.5f) return -1; return n * 1000; }
int b12(FILE *f, char *out) { int n; if (fscanf(f, "%d", &n) != 1) return -1; out[0] = 0; if (n < 0 || n > 1000) strcpy(out, "bad"); if (strcmp(out, "bad") == 0) return -1; return n * 1000; }
int b13(FILE *f) { int n; char *e = NULL; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) e = strdup("range"); if (e) { free(e); return -1; } return n * 1000; }
int b14(FILE *f) { int n; int *slot = malloc(64); if (!slot) return -1; if (fscanf(f, "%d", &n) != 1) { free(slot); return -1; } memset(slot, 0, 64); if (n < 0 || n > 1000) memset(slot, 0xff, 64);
  int bad = *slot; free(slot); if (bad) return -1; return n * 1000; }
unsigned b15(FILE *f) { unsigned n; char why[16] = ""; if (fscanf(f, "%u", &n) != 1) return 0; if (n == 0) strcpy(why, "zero"); if (why[0]) return 0; char *p = malloc(n - 1); free(p); return n; }
typedef int (*handler)(int); static int ok_h(int v) { return v * 1000; } static int bad_h(int v) { return -1; }
int b17(FILE *f) { int n; handler h = ok_h; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) h = bad_h; return h(n); }
int b18(FILE *f) { int n; int errs[2] = {0, 0}; int i = 0; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) i = 1; errs[i] = 1; if (errs[1]) return -1; return n * 1000; }
int b20(FILE *f) { int n; FILE *log = NULL; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0 || n > 1000) log = fopen("/tmp/err", "w"); if (log) { fclose(log); return -1; } return n * 1000; }
/* precision controls: the merged value says nothing about the input, or nothing is tested */
int p1(FILE *f, struct ctx *c) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (n < 0) n = 0; if (c->err) return 0; return n * 1000; /*MUST*/
}
int p2(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return -1; if (n > 1000) fprintf(stderr, "large\\n"); return n * 1000; /*MUST*/
}
int p3(FILE *f) { int n; const char *note = "small"; if (fscanf(f, "%d", &n) != 1) return -1; if (n > 1000) note = "large"; puts(note); return n * 1000; /*MUST*/
}
int p4(FILE *f) { int n, ok = 1; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) ok = 0; if (!ok) return 0; return n * 1000; }
""")

    def test_external_globals_of_an_open_program(self):
        """A never-written external global is a constant only in a closed program: not when the harness declares the
        program open, and not when a call through a pointer can reach code outside the module."""
        b01 = """
int max_items = INT_MAX; extern void (*init_hook)(void);
int main(void) { int n; if (init_hook) init_hook(); if (scanf("%d", &n) != 1) return 1; if (n < 0 || n > max_items - 1) return 1; printf("%d\\n", max_items + 1); return 0; }
"""
        b02 = """
int max_len = INT_MAX;
int main(void) { int n; if (scanf("%d", &n) != 1) return 1; if (n < 0 || n > max_len) return 1; printf("%d\\n", n + 1); @
  return 0; }
"""
        self.check(b01)
        self.check(b01, open_program=True)
        self.check(b02.replace("@", ""), open_program=True)
        self.check(b02.replace("@", "/*MUST*/"))  # closed program (assumption A2): max_len is INT_MAX whenever it is read
        # internal globals that are never written are constants in any program
        self.check("""
static int limit = INT_MAX;
int main(void) { int n; if (scanf("%d", &n) != 1) return 1; if (n < 0 || n > limit) return 1; printf("%d\\n", n + 1); /*MUST*/
  return 0; }
""", open_program=True)

    def test_internal_functions_exist_only_in_their_callers_contexts(self):
        self.check("""
static int unit_scale(int idx) { int s = 1; while (idx-- > 0) s *= 1024; return s; }
int kilo(void) { return unit_scale(1); }
int mega(void) { return unit_scale(2); }
static int twice(int v) { return v * 2; }
int fine(void) { return twice(1000); }
static int sq(int v) { return v * v; /*MUST*/
}
int big(void) { return sq(100000); }
static int incr(int v) { return v + 1; }
int from_input(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 100) return 0; return incr(n); }
static int orphan(int v) { int m = INT_MAX; return v ? m + 1 : 0; /*POT*/
}
static int enabled;  /* never written: the call below is in a context the analysis does not reach */
int dead_caller(int v) { if (enabled) return orphan(v); return 0; }
""")
        # an internal function whose address is taken can be called from anywhere: it stays a root
        self.check("""
static int cb(int v) { int m = INT_MAX; return m + 1 + v; /*MUST*/
}
int (*get_cb(void))(int) { return cb; }
""")

    def test_modelled_names_require_the_library_prototype(self):
        """A project function that merely shares the name of a modelled library function is an unknown function: it
        may not return and may write memory."""
        self.check("""
extern void log(int level, const char *fmt, ...);   /* project logger: level 0 aborts */
extern int send(const char *msg);                   /* project: reports and exits */
extern void remove(int *value);                     /* project: clamps the value */
extern int round(int *v, int unit);                 /* project: rounds *v in place */
extern long write(int *slot);                       /* project */
extern void close(const char *why);                 /* project: fatal error */
int m1(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) log(0, "bad value"); return n * 1000; }
int m2(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) send("bad value"); return n * 1000; }
int m3(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; remove(&n); return n * 1000; }
int m4(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; round(&n, 10); return n * 1000; }
int m5(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; write(&n); return n * 1000; }
int m6(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 1000) close("range"); return n * 1000; }
""", head="typedef struct _IO_FILE FILE; extern int fscanf(FILE *, const char *, ...);\n")
        # the real library functions keep their models
        self.check("""
int a(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0) fputs("negative\\n", stderr); printf("%f\\n", log(2.0)); return n * 1000; /*MUST*/
}
int b(int fd, FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 100) close(fd); return n * 1000; /*MUST*/
}
""")

    def test_api_table_has_prototypes(self):
        src = (ROOT / "typed_intover.cpp").read_text()
        import re
        rows = re.findall(r'\{"([A-Za-z0-9_ ]+)", (A_[A-Z0-9]+), "([^"]+)", (?:true|false)\}', src)
        self.assertGreater(len(rows), 100)
        for names, kind, sig in rows:
            for alt in sig.split("|"):
                self.assertTrue(alt == "*" or re.fullmatch(r"[vilhcpdfezLn]:[ilhcpdfezLn]*\.?", alt), (names, sig))
            if "*" in sig:
                self.assertTrue(all(n.startswith("_Z") for n in names.split()), names)

    def test_unsigned_arithmetic_on_several_inputs_is_not_must_outside_size_sinks(self):
        self.check("""
extern void send_ack(int fd, uint32_t ack); extern void *bucket_find(void *tbl, uint32_t hash); extern void report_elapsed(uint32_t ticks);
struct key { uint32_t a, b, c; };
void *lookup(FILE *f, void *tbl) { struct key k; uint32_t h = 17; if (fread(&k, sizeof k, 1, f) != 1) return NULL;
  h = h * 31 + k.a; /*POT*/
  h = h * 31 + k.b; /*POT*/
  h = h * 31 + k.c; /*POT*/
  return bucket_find(tbl, h); }
void elapsed(FILE *f) { uint32_t t0, t1; if (fread(&t0, 4, 1, f) != 1 || fread(&t1, 4, 1, f) != 1) return; report_elapsed(t1 - t0); /*POT*/
}
void cksum(FILE *f) { uint32_t w[3]; if (fread(w, 4, 3, f) != 3) return; printf("%08x\\n", w[0] + w[1] + w[2]); /*POT*/
}
void mixed_then_scaled(FILE *f) { uint32_t a, b; if (fread(&a, 4, 1, f) != 1 || fread(&b, 4, 1, f) != 1) return; use((a ^ b) * 31u + a); /*POT*/
}
void sum_then_scaled(FILE *f) { uint32_t a, b; if (fread(&a, 4, 1, f) != 1 || fread(&b, 4, 1, f) != 1) return; uint32_t s = a + b; /*POT*/
  report_elapsed(s * 3u); /*POT*/
}
/* size and offset sinks: a wrapped number is wrong whatever the intent */
void *alloc2(FILE *f) { uint32_t a, b; if (fread(&a, 4, 1, f) != 1 || fread(&b, 4, 1, f) != 1) return 0; return malloc(a + b); /*MUST*/
}
void copy2(FILE *f, char *dst, const char *src) { uint32_t a, b; if (fread(&a, 4, 1, f) != 1 || fread(&b, 4, 1, f) != 1) return; memcpy(dst, src, a - b); /*MUST*/
}
int index2(FILE *f, int *tab) { uint32_t a, b; if (fread(&a, 4, 1, f) != 1 || fread(&b, 4, 1, f) != 1) return 0; return tab[a * b]; /*MUST*/
}
int seek2(FILE *f) { unsigned long a, b; if (fread(&a, 8, 1, f) != 1 || fread(&b, 8, 1, f) != 1) return 0; return fseek(f, a + b, SEEK_END); /*MUST*/
}
/* one input: the Juliet shape (a stated residual: sequence-number arithmetic such as seq + 1 is reported) */
void ack_syn(FILE *f, int fd) { uint32_t seq; if (fread(&seq, 4, 1, f) != 1) return; send_ack(fd, seq + 1); /*MUST*/
}
void one(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return; printf("%u\\n", n * 2); /*MUST*/
}
void assembled(FILE *f) { unsigned char b[4]; if (fread(b, 1, 4, f) != 4) return; uint32_t v = b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24; use(v + 1); /*MUST*/
}
""")
        self.check("""
struct V { float x, y; };
V *grid(FILE *fp) { uint32_t w, h; if (fread(&w, 4, 1, fp) != 1 || fread(&h, 4, 1, fp) != 1) return 0; return new V[w * h]; /*MUST*/
}
bool user_check(FILE *fp) { uint32_t a, b; unsigned r; if (fread(&a, 4, 1, fp) != 1 || fread(&b, 4, 1, fp) != 1) return false; return __builtin_add_overflow(a * 31u + b, 7u, &r); /*POT*/
}
""", ".cpp")

    def test_reading_back_what_the_program_wrote_is_not_input(self):
        self.check("""
int q19(void) { FILE *t = tmpfile(); int n = 0; if (!t) return 0; fprintf(t, "%d\\n", 10); rewind(t); if (fscanf(t, "%d", &n) != 1) n = 0; fclose(t); return n * 100000000; }
int w1(const char *path) { FILE *t = fopen(path, "w+"); int n = 0; if (!t) return 0; fputs("12\\n", t); rewind(t); if (fscanf(t, "%d", &n) != 1) n = 0; fclose(t); return n * 100000000; }
int w2(const char *path) { FILE *t = fopen(path, "w"); int n = 0; if (!t) return 0; fwrite("12\\n", 1, 3, t); fclose(t); t = fopen(path, "r"); if (!t) return 0; if (fscanf(t, "%d", &n) != 1) n = 0; fclose(t); return n * 100000000; }
int w3(void) { int fd[2]; char buf[16]; if (pipe(fd)) return 0; if (write(fd[1], "12", 3) != 3) return 0; long r = read(fd[0], buf, 15); if (r <= 0) return 0; buf[r] = 0; return atoi(buf) * 100000000; }
int w4(char *text) { FILE *t = fmemopen(text, strlen(text), "r"); int n = 0; if (!t) return 0; if (fscanf(t, "%d", &n) != 1) n = 0; fclose(t); return n * 100000000; }
/* a second pass over the same bytes validates the first */
int r1(FILE *f) { int n, m; if (fscanf(f, "%d", &n) != 1) return -1; rewind(f); if (fscanf(f, "%d", &m) != 1) return -1; if (m < 0 || m > 1000) return -1; return n * 1000; }
int r2(FILE *f) { char line[32], again[32]; if (!fgets(line, sizeof line, f)) return -1; int n = atoi(line); rewind(f); if (!fgets(again, sizeof again, f)) return -1; if (strlen(again) > 4) return -1; return n * 1000; }
/* controls: diagnostics on stderr and a log opened for writing do not make later input dependent */
int c1(FILE *f) { int n; fprintf(stderr, "reading\\n"); FILE *in = fopen("data.txt", "r"); if (!in) return 0; if (fscanf(in, "%d", &n) != 1) { fclose(in); return 0; } fclose(in); return n * 1000; /*MUST*/
}
int c2(FILE *f) { int a, n; if (fscanf(f, "%d", &a) != 1) return 0; FILE *log = fopen("run.log", "w"); if (log) { fputs("x\\n", log); fclose(log); } if (fscanf(f, "%d", &n) != 1) return 0; return n * 1000; /*MUST*/
}
""")

    # ------------------------------------------------------------------ sanitizer records (tier "sanitized")
    def test_sanitizer_records_name_the_guard(self):
        """A check that the code passes because of a guard is recorded as tier "sanitized" at the operation, naming the
        guard (sanitizer_at) and the suppressed kind (would_be).  Lines: /*OP:<kind>:<would_be>*/ marks the operation,
        /*SAN*/ every guard it must name.  Records never change the must/potential findings."""
        body = """
int g1(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0;
  if (n < 0 || n > 1000) return 0; /*SAN*/
  return n * 1000; /*OP:guarded:signed_overflow_input*/
}
int g2(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0;
  if (n > 100) n = 100; /*SAN*/
  if (n < 0) n = 0; /*SAN*/
  return n * 1000; /*OP:guarded:signed_overflow_input*/
}
void g3(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return;
  if (n > 0) /*SAN*/
    use(n - 1); /*OP:guarded:unsigned_wrap_input*/
}
void g4(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return;
  unsigned m = n + 64; /*OP:wrap_checked:unsigned_wrap_input*/
  if (m < n) return; /*SAN*/
  use(m); }
void g5(FILE *f) { unsigned n; if (fscanf(f, "%u", &n) != 1) return;
  unsigned m = n - 8; /*OP:wrap_checked:unsigned_wrap_input*/
  if (n < 8) return; /*SAN*/
  use(m); }
void g6(FILE *f) { char c; if (fscanf(f, "%c", &c) != 1) return;
  c -= 48; /*OP:wrap_checked:narrow_signed_overflow_input*/
  if (c < 0 || c > 9) return; /*SAN*/
  use(c); }
void g7(FILE *f) { size_t n; if (fread(&n, sizeof n, 1, f) != 1) return;
  char *p = malloc(n); /*SAN*/
  if (!p) return; free(p);
  use(n + 1); /*OP:guarded:unsigned_wrap_input*/
}
/* negative controls: no guard, or a guard that does not decide the overflow */
int b1(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; return n * 1000; /*MUST*/
}
int b2(FILE *f) { int c = getc(f); if (c == EOF) return 0; return c + 1; }
int b3(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n > 1000) return 0; return n * 1000; /*MUST*/
}
"""
        found = self.check(body)
        lines = (HEAD + body).splitlines()
        san = [f for f in found if f["tier"] == "sanitized"]
        want = {}
        for i, l in enumerate(lines):
            if "/*OP:" in l:
                kind, would = l.split("/*OP:")[1].split("*/")[0].split(":")
                want[i + 1] = (kind, would)
        got = {f["line"]: (f["kind"], f["detail"]["would_be"]) for f in san}
        self.assertEqual(got, want)
        # each record names exactly the guard lines of its function
        starts = [i + 1 for i, l in enumerate(lines) if l.startswith(("int ", "void "))] + [len(lines) + 1]
        for f in san:
            lo = max(x for x in starts if x <= f["line"]); hi = min(x for x in starts if x > f["line"])
            guards = {i + 1 for i in range(lo - 1, hi - 1) if "/*SAN*/" in lines[i]}
            at = {a[1] for a in f["detail"]["sanitizer_at"]}
            self.assertEqual(at, guards, "line %d: %r" % (f["line"], f["detail"]))
            self.assertTrue(f["detail"]["sanitizer"])
        # must and sanitized never share a line
        self.assertFalse({f["line"] for f in found if f["tier"] == "must"} & set(got))
        # the input source is part of every finding's trace
        for f in found:
            if f["tier"] != "sanitized" or f["kind"] == "guarded":
                self.assertTrue(f["detail"]["input"], f)

    def test_sanitized_tier_passes_through_the_adapter(self):
        import typed_intover
        with tempfile.TemporaryDirectory(prefix="leesa-typed-test-") as tmp:
            src = Path(tmp) / "t.c"
            src.write_text(HEAD + 'int g(FILE *f) { int n; if (fscanf(f, "%d", &n) != 1) return 0; if (n < 0 || n > 9) return 0; return n * 1000; }\n')
            subprocess.run(["clang-10", "-w", "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only", "-emit-llvm", "-c",
                            str(src), "-o", tmp + "/t.bc"], check=True, capture_output=True)
            subprocess.run(["opt-10", "-mem2reg", tmp + "/t.bc", "-o", tmp + "/s.bc"], check=True, capture_output=True)
            found = typed_intover.analyze(Path(tmp) / "s.bc", dict(side="unit", files=[str(src)], tmp=tmp, linked=None))
        self.assertEqual([(f["kind"], f["tier"]) for f in found], [("guarded", "sanitized")])
        d = found[0]["detail"]
        self.assertEqual(d["would_be"], "signed_overflow_input")
        self.assertTrue(all(isinstance(a, list) and len(a) == 3 for a in d["sanitizer_at"]))


if __name__ == "__main__":
    unittest.main()
