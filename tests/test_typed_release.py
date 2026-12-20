"""Release-origin checker: positives and negative controls on correct code."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_release

H = "#include <stdlib.h>\n#include <string.h>\nextern int flag; extern void sink(void*); extern void take(char**);\n"


def findings_all(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_release.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))



def findings(*a, **k):
    """Findings that are claims (sanitizer records left out)."""
    return [f for f in findings_all(*a, **k) if f["tier"] != "sanitized"]

def kinds(source, cpp=False, tier="must"):
    return sorted({f["kind"] for f in findings(source, cpp) if f["tier"] == tier})


@unittest.skipUnless(typed_release.TOOL.is_file(), "build/typed-release not built")
class Positive(unittest.TestCase):
    def test_stack_static_and_placement(self):
        self.assertEqual(kinds(H + "void f(void){char b[8]; char *p=b; free(p);}"), ["release_of_non_heap"])
        self.assertEqual(kinds(H + "static char g[8]; void f(void){free(g);}"), ["release_of_non_heap"])
        self.assertEqual(kinds("#include <new>\nvoid f(){char b[4]; char *p=new(b) char; delete p;}", cpp=True),
                         ["release_of_non_heap"])

    def test_family_mismatch_through_memory_and_callers(self):
        self.assertEqual(kinds("#include <cstdlib>\nvoid f(){char *p=new char[4]; free(p);}", cpp=True), ["mismatched_release"])
        self.assertEqual(kinds("#include <cstdlib>\nstatic char *g;\nstatic void s(){delete g;}\n"
                               "void f(){g=(char*)malloc(4); s();}", cpp=True), ["mismatched_release"])
        self.assertEqual(kinds("#include <cstdlib>\nstatic void s(char **pp){delete[] *pp;}\n"
                               "void f(){char *p=(char*)calloc(4,1); s(&p);}", cpp=True), ["mismatched_release"])

    def test_flag_set_just_before_the_call(self):
        self.assertEqual(kinds(H + "static int on; static void rel(char *p){ if(on) free(p); }\n"
                               "void f(void){char b[4]; on=1; rel(b);}"), ["release_of_non_heap"])

    def test_not_at_start(self):
        self.assertEqual(kinds(H + "void f(void){char *p=malloc(8); free(p+2);}"), ["release_not_at_start"])
        got = findings(H + "void f(void){char *p=malloc(8);\nfor(;*p;p++){}\nfree(p);}")
        self.assertEqual({(f["kind"], f["line"]) for f in got}, {("release_after_pointer_advance", 5), ("release_after_pointer_advance", 6)})

    def test_mixed_origin_is_only_potential(self):
        src = H + "static char g[8]; void f(void){char *p = flag ? malloc(8) : g; free(p);}"
        self.assertEqual(kinds(src), [])
        self.assertEqual(kinds(src, tier="potential"), ["release_origin_varies_by_path"])


@unittest.skipUnless(typed_release.TOOL.is_file(), "build/typed-release not built")
class CorrectCode(unittest.TestCase):
    def assertClean(self, source, cpp=False):
        got = [f for f in findings(source, cpp) if f["tier"] == "must"]
        self.assertEqual(got, [], source)

    def test_matching_families(self):
        self.assertClean(H + "void f(void){char *p=malloc(4); p=realloc(p,8); free(p); free(strdup(\"x\"));}")
        self.assertClean("void f(){char *a=new char; delete a; int *b=new int[3]; delete[] b;}", cpp=True)
        self.assertClean("struct T{~T(){}}; void f(){T *t=new T[3]; delete[] t;}", cpp=True)

    def test_conditional_release_in_callee(self):
        self.assertClean(H + "static void rel(char *p,int heap){ if(heap) free(p); }\n"
                         "void f(void){char b[4]; rel(b,0); rel(malloc(4),1);}")

    def test_flag_decides_the_callee_branch(self):
        self.assertClean(H + "static int on; static void rel(char *p){ if(on) free(p); }\n"
                         "void f(void){char b[4]; on=0; rel(b);}")
        self.assertClean(H + "static int on; static void rel(char *p){ if(on) free(p); }\n"
                         "void f(void){char b[4]; on=1; sink(0); rel(b);}")      # a call may change it

    def test_offset_restored_and_copy_advanced(self):
        self.assertClean(H + "void f(void){char *p=malloc(8); char *q=p+1; free(q-1);}")
        self.assertClean(H + "void f(void){char *p=malloc(8); char *q=p; for(;*q;q++){} free(p);}")

    def test_escaped_cells_abstain(self):
        self.assertClean(H + "char *g; void f(void){static char s[4]; g=s; sink(&g); free(g);}")
        self.assertClean(H + "void f(void){static char s[4]; char *p=s; take(&p); free(p);}")

    def test_returned_and_struct_member(self):
        self.assertClean(H + "static char *id(char *p){return p;}\nvoid f(void){free(id(malloc(4)));}")
        self.assertClean(H + "struct S{char *d;}; void f(void){struct S s; s.d=malloc(4); free(s.d);}")

    def test_realistic_correct_patterns(self):
        cases = [
            # default name kept static unless overridden; released only when it was duplicated
            H + "static char def[]=\"x\"; void f(const char *a){char *n=def; if(a) n=strdup(a); if(n!=def) free(n);}",
            # allocation through an out-parameter of a library routine
            H + "#include <stdio.h>\nvoid f(FILE *fp){char *l=0; size_t n=0; getline(&l,&n,fp); free(l);}",
            H + "void f(void){void *p; if(posix_memalign(&p,16,64)==0) free(p);}",
            H + "void f(void){char *p=0; p=realloc(p,10); free(p);}",
            # ownership moved into a struct and released by a helper
            H + "struct B{char *d;}; static void done(struct B *b){free(b->d);}\nvoid f(void){struct B b; b.d=calloc(4,1); done(&b);}",
            # pointer walked in a copy, original released
            H + "void f(void){char *buf=malloc(16), *w=buf; while(*w) w++; free(buf);}",
            # pointer advanced and moved back to the start before release
            H + "void f(void){char *p=malloc(16); p+=4; p-=4; free(p);}",
            # release guarded by the caller's flag
            H + "static void maybe(char *p,int own){ if(own) free(p); }\nvoid f(void){static char s[4]; maybe(s,0); maybe(malloc(2),1);}",
            # list nodes allocated in a helper
            H + "struct N{struct N *nx;}; static struct N *mk(void){return malloc(sizeof(struct N));}\nvoid f(void){struct N *n=mk(); n->nx=0; free(n);}",
        ]
        for c in cases: self.assertClean(c)
        cpp = [
            "struct H{char *p; H():p(new char[10]){} ~H(){delete[] p;}}; void f(){H h;}",
            "#include <new>\nvoid f(){void *raw=::operator new(8); int *i=new(raw) int(3); ::operator delete(raw); (void)i;}",
            "struct T{int a;}; void f(){T *t=new T; T *u=t; delete u;}",
            "#include <cstdlib>\nvoid f(){char *p=(char*)std::malloc(4); std::free(p);}",
        ]
        for c in cpp: self.assertClean(c, cpp=True)

    def test_dead_callee_local_is_not_reported_as_stack(self):
        self.assertClean(H + "static char *leak(void){char t[4]; char *p=t; return p;}\nvoid f(void){free(leak());}")


if __name__ == "__main__":
    unittest.main()
