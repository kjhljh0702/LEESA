"""Integer conversion / division checker: positives and correct-code controls."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_intconv

H = "#include <stdlib.h>\n#include <string.h>\n#include <stdio.h>\n#include <math.h>\nextern void use(int); extern void uses(short); extern void usec(char);\nextern int flag;\n"


def findings_all(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_intconv.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))



def findings(*a, **k):
    """Findings that are claims (sanitizer records left out)."""
    return [f for f in findings_all(*a, **k) if f["tier"] != "sanitized"]

def kinds(source):
    return sorted({f["kind"] for f in findings(source) if f["tier"] != "sanitized"})


@unittest.skipUnless(typed_intconv.TOOL.is_file(), "build/typed-intconv not built")
class Positive(unittest.TestCase):
    def test_division(self):
        self.assertEqual(kinds(H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int d=atoi(s); use(100/d);}"), ["division_by_zero_reachable"])
        self.assertEqual(kinds(H + "void f(FILE *fp){int d=1; fscanf(fp,\"%d\",&d); use(100%d);}"), ["division_by_zero_reachable"])
        self.assertEqual(kinds(H + "static int q(int d){return 100/d;}\nvoid f(FILE *fp){char s[64]; fgets(s,64,fp); use(q(atoi(s)));}"), ["division_by_zero_reachable"])
        self.assertEqual(kinds(H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); double d=atof(s); use((int)(1.0/d));}"), ["float_division_by_zero_reachable"])

    def test_sizes_and_truncation(self):
        got = kinds(H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); short n=(short)atoi(s); if(n<100){char *p=malloc(n); free(p);}}")
        self.assertTrue({"negative_size_argument", "truncation_changes_value"} <= set(got), got)
        self.assertEqual(kinds(H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int n=atoi(s); usec((char)n);}"), ["truncation_changes_value"])
        self.assertEqual(kinds(H + "void f(void){int n=32772; uses((short)n);}"), ["truncation_changes_value"])
        self.assertEqual(kinds(H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); unsigned n=(unsigned)strtoul(s,0,10); use((int)n & 1);}"), ["truncation_changes_value"])


@unittest.skipUnless(typed_intconv.TOOL.is_file(), "build/typed-intconv not built")
class CorrectCode(unittest.TestCase):
    def assertClean(self, source):
        self.assertEqual(findings(source), [], source)

    def test_guarded_and_constant(self):
        for c in [
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int d=atoi(s); if(d!=0) use(100/d);}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int d=atoi(s); if(d==0) return; use(100/d);}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int d=atoi(s); if(d>0 && d<10) use(100/d);}",
            H + "void f(void){int d=7; use(100/d);}",
            H + "void f(void){int d=0; if(d!=0) use(100/d);}",                    # dead division
            H + "static const int Z=0; void f(void){int d=5; if(Z) d=0; use(100/d);}",
            H + "void f(FILE *fp){int d; fscanf(fp,\"%d\",&d); if(d!=0) use(100/d);}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); double d=atof(s); if(fabs(d)>1e-6) use((int)(1.0/d));}",
            H + "void f(void){float d=0.0f; if(fabs(d)>0.000001) use((int)(1.0/d));}",
            H + "void f(void){double d=2.0; use((int)(1.0/d));}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int d=atoi(s); int e=d; if(e<=0) e=1; use(100/e);}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int d=atoi(s), k=atoi(s+1); if(d>k) use(100/d);}",    # unmodelled relation: no claim
        ]: self.assertClean(c)

    def test_sizes_and_bytes(self):
        for c in [
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int v=atoi(s); if(v<1 || v>99) return; short n=(short)v; char *p=malloc(n); free(p);}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); unsigned long n=strtoul(s,0,10); if(n<100){char *p=malloc(n); free(p);}}",
            H + "void f(void){int n=100; char *p=malloc(n); free(p);}",
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int v=atoi(s); usec((char)(v>>8)); usec((char)(v&0xff));}",  # byte extraction
            H + "void f(FILE *fp){char s[64]; fgets(s,64,fp); int v=atoi(s); if(v>=0 && v<=127) usec((char)v);}",
            H + "void f(void){int n=100; usec((char)n);}",
            H + "void f(FILE *fp){unsigned u; if(fscanf(fp,\"%u\",&u)!=1) return; if(u>32767) return; uses(u);}",
        ]: self.assertClean(c)

    def test_cpp_std_fabs_and_varargs(self):
        # std::fabs (a defined inline function in C++) guards like fabs; an argument passed through '...'.
        self.assertEqual(findings("#include <cmath>\n#include <cstdio>\n#include <cstdlib>\nextern void use(int);\n"
                                  "void f(FILE *fp){char s[64]; fgets(s,64,fp); float d=(float)atof(s); if(std::fabs(d)>0.000001f) use((int)(100.0/d));}", cpp=True), [])
        self.assertEqual(findings("#include <cmath>\nextern void use(int);\nvoid f(){float d=0.0f; if(std::fabs(d)>0.000001f) use((int)(100.0/d));}", cpp=True), [])
        self.assertEqual(findings(H + "static void v(int n, ...){}\nvoid f(void){int k=3; v(1,&k); use(100/k);}"), [])


@unittest.skipUnless(typed_intconv.TOOL.is_file(), "build/typed-intconv not built")
class CertainReachability(unittest.TestCase):
    """A must claim needs every execution that runs the input routine to reach the operation with its value."""
    G = H + "static int get(FILE *fp){char s[64]; if(!fgets(s,64,fp)) return 1; return atoi(s);}\n"

    def must(self, source):
        return sorted({f["kind"] for f in findings(source) if f["tier"] == "must"})

    def test_correct_programs_are_not_must(self):
        for c in [
            self.G + "void f(FILE *fp, int c){int d=get(fp); if(c){if(d==0) return;} else {if(d==0) return;} use(100/d);}",
            self.G + "void f(FILE *fp){int d=get(fp); if(d-5==-5) return; use(100/d);}",
            self.G + "static int ok(int x){return x!=0;}\nvoid f(FILE *fp){int d=get(fp); if(!ok(d)) return; use(100/d);}",
            self.G + "static void need(int x){if(x==0) exit(1);}\nvoid f(FILE *fp){int d=get(fp); need(d); use(100/d);}",
            self.G + "void f(FILE *fp, int c){int d=5; if(c) d=get(fp); if(!c) use(100/d);}",
            self.G + "void f(FILE *fp, int c){int d=get(fp); if(c) d=3; use(100/d);}",
            self.G + "void f(FILE *fp, int c){int d=c?1:2; use(100/d);}",
        ]:
            self.assertEqual(self.must(c), [], c)

    def test_defects_stay_must(self):
        self.assertEqual(self.must(self.G + "static int coin(void){return rand()%2;}\nvoid f(FILE *fp){int d=7; if(coin()) d=get(fp); use(100/d);}"),
                         ["division_by_zero_reachable"])
        self.assertEqual(self.must(self.G + "void f(FILE *fp){int d=get(fp); char *b=malloc(8); if(!b) exit(1); use(100/d); free(b);}"),
                         ["division_by_zero_reachable"])
        self.assertEqual(self.must(self.G + "void f(FILE *fp){int d=get(fp); int k; for(k=0;k<4;k++) use(k); use(100/d);}"),
                         ["division_by_zero_reachable"])


if __name__ == "__main__":
    unittest.main()
