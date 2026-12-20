"""Resource typestate checker: positives and correct-code controls."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_lifetime

H = ("#include <stdlib.h>\n#include <string.h>\n#include <stdio.h>\n#include <fcntl.h>\n#include <unistd.h>\n"
     "extern int flag; extern void keep(void*); extern void use(int);\n")


def findings_all(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_lifetime.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))



def findings(*a, **k):
    """Findings that are claims (sanitizer records left out)."""
    return [f for f in findings_all(*a, **k) if f["tier"] != "sanitized"]

def kinds(source, cpp=False):
    return sorted({f["kind"] for f in findings(source, cpp) if f["tier"] != "sanitized"})


@unittest.skipUnless(typed_lifetime.TOOL.is_file(), "build/typed-lifetime not built")
class Positive(unittest.TestCase):
    def test_double_release_and_use_after(self):
        self.assertEqual(kinds(H + "void f(void){char *p=malloc(4); free(p); free(p);}"), ["double_release"])
        self.assertEqual(kinds(H + "void f(void){char *p=malloc(4); if(!p) exit(1); free(p); use(p[0]);}"), ["use_after_release"])
        self.assertEqual(kinds("void f(){int *p=new int[3]; delete[] p; delete[] p;}", cpp=True), ["double_release"])
        self.assertEqual(kinds(H + "void f(void){FILE *fp=fopen(\"a\",\"r\"); fclose(fp); fclose(fp);}"), ["double_release"])

    def test_through_callees_and_globals(self):
        self.assertEqual(kinds(H + "static void rel(char *p){free(p);}\nvoid f(void){char *p=malloc(4); free(p); rel(p);}"),
                         ["double_release"])
        self.assertEqual(kinds(H + "static char *g; static void s(void){free(g);}\nvoid f(void){char *p=malloc(4); free(p); g=p; s();}"),
                         ["double_release"])
        self.assertEqual(kinds(H + "static char *src(void){char *p=malloc(4); free(p); return p;}\nvoid f(void){char *p=src(); free(p);}"),
                         ["double_release"])
        self.assertEqual(kinds(H + "static int on=1; void f(void){char *p=malloc(4); if(on) free(p); if(on) free(p);}"),
                         ["double_release"])

    def test_leaks_and_family(self):
        self.assertEqual(kinds(H + "void f(void){char *p=malloc(4); if(!p) return; strcpy(p,\"x\");}"), ["never_released"])
        got = findings(H + "void f(void){FILE *a=fopen(\"a\",\"w\");\na=fopen(\"b\",\"w\");\nif(a) fclose(a);}")
        self.assertIn(("never_released", 9), {(x["kind"], x["line"]) for x in got})      # the overwrite
        self.assertEqual(kinds(H + "void f(void){int d=open(\"a\",O_RDONLY); if(d!=-1) fclose((FILE*)(long)d);}"),
                         ["release_family_mismatch"])


@unittest.skipUnless(typed_lifetime.TOOL.is_file(), "build/typed-lifetime not built")
class CorrectCode(unittest.TestCase):
    def assertClean(self, source, cpp=False):
        self.assertEqual(findings(source, cpp), [], source)

    def test_correct_c(self):
        for c in [
            H + "void f(void){char *p=malloc(4); free(p); p=0; free(p);}",
            H + "void f(void){char *p=malloc(4); free(p); p=malloc(4); free(p);}",
            H + "void f(void){for(int i=0;i<3;i++){char *p=malloc(4); free(p);}}",
            H + "char *f(void){char *p=malloc(4); return p;}",
            H + "char *f(void){char *p=malloc(8); return p+2;}",                 # derived pointer escapes
            H + "struct N{struct N *nx;}; struct N *head; void f(void){struct N *n=malloc(sizeof *n); n->nx=head; head=n;}",
            H + "void f(char **out){*out=malloc(4);}",
            H + "void f(void){char *p=malloc(4); keep(p);}",                      # unknown callee may keep it
            H + "void f(void){char *p=malloc(4); if(flag) free(p); else keep(p);}",
            H + "void f(void){FILE *fp=fopen(\"a\",\"r\"); if(fp) fclose(fp);}",
            H + "void f(void){close(0); open(\"/dev/tty\",O_RDONLY);}",           # re-targets descriptor 0
            H + "void f(void){freopen(\"/dev/tty\",\"r\",stdin);}",
            H + "static char *g; void f(void){ if(g==NULL) g=malloc(4); }",       # kept in a global
            H + "struct L{char *v[4]; int n;}; static void add(struct L *l,char *s){l->v[l->n++]=s;}\n"
                "void f(struct L *l){add(l,malloc(4));}",
            H + "static char *mk(struct {char *p;} *o){char *s=malloc(4); o->p=s; return s;}\n"
                "void f(void){struct {char *p;} o; mk(&o);}",
        ]: self.assertClean(c)

    def test_correct_cpp(self):
        for c in [
            "struct W{W(int);}; static W *w=0; void f(){ if(w==0){ w=new W(3); } }",   # ctor cleanup path, global keeps it
            "#include <vector>\nvoid f(){std::vector<char*> v; char *p=new char[4]; v.push_back(p); for(auto x:v) delete[] x;}",
            "#include <memory>\nvoid f(){std::unique_ptr<int> p(new int(3)); (void)*p;}",
            "struct B{virtual ~B(){}}; struct D:B{}; void f(){B *b=new D; delete b;}",
            "#include <list>\nstd::list<char*> keepers; void f(){char *p=new char[3]; keepers.push_back(p);}",
        ]: self.assertClean(c, cpp=True)


if __name__ == "__main__":
    unittest.main()
