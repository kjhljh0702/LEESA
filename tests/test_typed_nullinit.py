"""Null dereference, unchecked API result and uninitialised read checker."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_nullinit

H = "#include <stdlib.h>\n#include <string.h>\n#include <stdio.h>\nextern int flag; extern void sink(void*); extern void use(int);\n"


def findings_all(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_nullinit.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))



def findings(*a, **k):
    """Findings that are claims (sanitizer records left out)."""
    return [f for f in findings_all(*a, **k) if f["tier"] != "sanitized"]

def kinds(source, cpp=False, tier="must"):
    return sorted({f["kind"] for f in findings(source, cpp) if f["tier"] == tier})


@unittest.skipUnless(typed_nullinit.TOOL.is_file(), "build/typed-nullinit not built")
class Positive(unittest.TestCase):
    def test_null_and_null_edge(self):
        self.assertEqual(kinds(H + "void f(void){int *p=0; use(*p);}"), ["null_dereference"])
        self.assertEqual(kinds(H + "void f(int *p){ if(p==0){ use(*p); } }"), ["dereference_after_null_test"])
        self.assertEqual(kinds(H + "static int *g; static void s(void){use(*g);}\nvoid f(void){s();}"), ["null_dereference"])

    def test_unchecked_and_check_after(self):
        self.assertEqual(kinds(H + "void f(void){char *p=malloc(8); strcpy(p,\"x\"); free(p);}"), ["unchecked_api_result"])
        self.assertEqual(kinds(H + "void f(void){int *p=malloc(4); *p=1; if(p!=0) *p=2;}"),
                         ["null_check_after_dereference", "unchecked_api_result"])
        self.assertEqual(kinds(H + "void f(void){FILE *fp=fopen(\"a\",\"r\"); fclose(fp);}"), ["unchecked_api_result"])

    def test_uninitialised(self):
        self.assertEqual(kinds(H + "void f(void){int x; use(x);}"), ["undefined_operand"])
        self.assertEqual(kinds(H + "void f(void){int a[10]; for(int i=0;i<5;i++) a[i]=i; for(int i=0;i<10;i++) use(a[i]);}"),
                         ["never_written_read"])
        self.assertEqual(kinds(H + "void f(void){union{float f; long l;} u; u.f=1.0f; use((int)u.l);}"), ["never_written_read"])
        # Known limit: mem2reg folds the undefined incoming value of a partially initialised scalar
        # (phi [1, undef] -> 1), so such a read is not visible in promoted IR and is not reported.
        self.assertEqual(kinds(H + "extern int g2; void f(void){int x; if(flag) x=1; else if(g2) x=2; use(x);}", tier="potential"), [])


@unittest.skipUnless(typed_nullinit.TOOL.is_file(), "build/typed-nullinit not built")
class NeverWrittenStorage(unittest.TestCase):
    def test_alloca_and_copies(self):
        A = H + "#include <alloca.h>\nstruct S{int a,b;};\n"
        self.assertEqual(kinds(A + "void f(void){int *p=(int*)alloca(sizeof(int)); use(*p);}"), ["never_written_read"])
        self.assertEqual(kinds(A + "void f(void){struct S *p=malloc(sizeof *p); if(!p) exit(1); struct S d=*p; use(d.a); free(p);}"),
                         ["never_written_read"])
        for c in ["void f(void){int *p=(int*)alloca(sizeof(int)); *p=5; use(*p);}",
                  "void f(void){struct S *p=malloc(sizeof *p); if(!p) exit(1); p->a=1; p->b=2; struct S d=*p; use(d.a); free(p);}",
                  "void f(void){struct S *p=malloc(sizeof *p); if(!p) exit(1); struct S d=*p; d.a=3; use(d.a); free(p);}"]:
            self.assertEqual(findings(A + c), [], c)


class BeyondObject(unittest.TestCase):
    def test_beyond(self):
        A = H + "struct S{int a,b;}; extern void show(struct S*);\nstatic int staticTrue=1;\n"
        self.assertEqual(kinds(A + "void f(void){char c='a'; void *d=&c; use(*(int*)d);}"), ["access_beyond_object"])
        self.assertEqual(kinds(A + "void f(void){int x=1; struct S *p=(struct S*)&x; use(p->b);}"), ["access_beyond_object"])
        self.assertEqual(kinds(A + "void f(void){void *d=0; char c='a'; if(staticTrue) d=&c; use(*(int*)d);}"), ["access_beyond_object"])
        self.assertEqual(kinds(A + "static void sink2(void *d){use(*(int*)d);}\nvoid f(void){char c='a'; sink2(&c);}"), ["access_beyond_object"])
        for c in ["void f(void){int x=1; void *d=&x; use(*(int*)d);}",
                  "void f(void){struct S s={1,2}; struct S *p=&s; use(p->b);}",
                  "void f(void){char c='a'; use(*(char*)&c);}"]:
            self.assertEqual(findings(A + c), [], c)


class CorrectCode(unittest.TestCase):
    def assertClean(self, source, cpp=False):
        got = [f for f in findings(source, cpp) if f["tier"] == "must"]
        self.assertEqual(got, [], source)

    def test_checked_results(self):
        for c in [
            H + "void f(void){char *p=malloc(8); if(!p) return; strcpy(p,\"x\"); free(p);}",
            H + "void f(void){char *p=malloc(8); if(p==NULL) exit(1); p[0]=0; free(p);}",
            H + "void f(void){char *p=malloc(8); if(p){ p[0]=0; } free(p);}",
            H + "#include <assert.h>\nvoid f(void){int *p=malloc(4); assert(p); *p=1;}",
            H + "static char *g; void f(void){ g=malloc(4); if(g==NULL) return; g[0]=1; }",
            H + "static void need(void *p){ if(!p) abort(); }\nvoid f(void){char *p=malloc(4); need(p); p[0]=1;}",
            H + "void f(void){fflush(NULL); fflush(0);}",
            H + "void f(void){char *p=calloc(4,1); if(p==0) return; for(int i=0;i<4;i++) p[i]=1;}",
        ]: self.assertClean(c)

    def test_not_dereferenced_or_dead(self):
        for c in [
            H + "void f(void){int *p=0; if(p!=0) use(*p);}",                  # dead under the non-null edge
            H + "void f(void){char *p=malloc(4); free(p);}",                   # free(NULL) is fine
            H + "void f(void){char *p=malloc(4); sink(p);}",                   # not known to dereference
            H + "void f(void){int *p=0; p=&flag; use(*p);}",
            H + "static int *pick(int *a){return a;}\nvoid f(void){int x=1; use(*pick(&x));}",
        ]: self.assertClean(c)

    def test_initialised(self):
        for c in [
            H + "void f(void){int a[10]; memset(a,0,sizeof a); use(a[3]);}",
            H + "void f(void){int a[10]; for(int i=0;i<10;i++) a[i]=i; for(int i=0;i<10;i++) use(a[i]);}",
            H + "void f(void){int a[4]; sink(a); use(a[0]);}",                  # an unknown callee may write it
            H + "struct S{int a,b;}; static void init(struct S *s){s->a=1;s->b=2;}\nvoid f(void){struct S s; init(&s); use(s.b);}",
            H + "struct S{int a; char pad; int b;}; void f(void){struct S s; s.a=1; s.pad=0; s.b=2; struct S t=s; use(t.b);}",
            H + "void f(void){int *p=calloc(10,sizeof(int)); if(!p) return; use(p[3]); free(p);}",
            H + "void f(void){int x; int *p=&x; *p=3; use(x);}",
            H + "void f(void){int a[10]; for(int i=0;i<5;i++) a[i]=i; use(a[2]);}",
            H + "void f(void){char c[4]; int x; c[0]=1; x=c[0]; (void)x;}",
        ]: self.assertClean(c)

    def test_cpp_objects_and_returns(self):
        for c in [
            "struct P{int x,y; P():x(1),y(2){}}; P make(){P p; return p;} int f(){P q=make(); return q.y;}",
            "struct E{}; static int g(E){return 1;} int f(){return g(E());}",
            "#include <vector>\nint f(){std::vector<int> v(3,1); return v[2];}",
        ]: self.assertClean(c, cpp=True)


if __name__ == "__main__":
    unittest.main()
