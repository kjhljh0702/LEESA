"""Unused variables / values checker: positives and correct-code controls."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_unused

H = "#include <stdio.h>\nextern void use(int); extern int get(void);\n"


def findings_all(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_unused.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked, units=[str(unit)],
                                              flags=["-w"], cwd=tmp))



def findings(*a, **k):
    """Findings that are claims (sanitizer records left out)."""
    return [f for f in findings_all(*a, **k) if f["tier"] != "sanitized"]

def must(source, cpp=False):
    return sorted({f["kind"] for f in findings(source, cpp) if f["tier"] == "must"})


@unittest.skipUnless(typed_unused.TOOL.is_file(), "build/typed-unused not built")
class Positive(unittest.TestCase):
    def test_kinds(self):
        self.assertEqual(must(H + "void f(void){int d; d=5;}"), ["unused_variable"])
        self.assertEqual(must(H + "void f(void){int d=5; d=10; use(d);}"), ["unused_value"])
        self.assertEqual(must(H + "static void h(int p){p=0; use(p);}\nvoid f(void){h(5);}"), ["unused_value"])
        self.assertEqual(must(H + "static void h(int p){}\nvoid f(void){h(5);}"), ["unused_parameter"])
        self.assertEqual(must(H + "static int g; void f(void){g=3;}"), ["unused_global"])
        self.assertEqual(must(H + "void f(void){int d=get(); d=get(); use(d);}"), ["unused_value"])


@unittest.skipUnless(typed_unused.TOOL.is_file(), "build/typed-unused not built")
class CorrectCode(unittest.TestCase):
    def test_clean(self):
        for c in [H + "void f(void){int d=5; use(d); d=10; use(d);}",
                  H + "void f(int n){int i; for(i=0;i<n;i++) use(i);}",
                  H + "void f(void){int d; use(get()); d=get(); use(d);}",
                  H + "static void h(int p){p=0; use(p);}\nvoid f(void){int d; h(d);}",           # incoming value never defined
                  H + "static void h(int p){p=0; use(p);}\nvoid f(void){int d=get(); use(d); h(d);}",   # caller used it
                  H + "void f(void){int d; int e=d; e=3; use(e);}",                               # copy of never-written storage
                  H + "void f(void){int d=4; int *p=&d; use(*p);}",                              # address taken: not judged
                  H + "int main(int argc, char **argv){return 0;}",                                # fixed signature
                  H + "static int cb(int x){return 0;} int (*fp)(int)=cb;",                        # callback signature
                  H + "static int g=3; void f(void){use(g);}"]:
            self.assertEqual(must(c), [], c)
        self.assertEqual(must("float f(float x){const float k=255.f/65535.f; return x*k;}", cpp=True), [])   # folded const
        self.assertEqual(must("struct B{virtual int v(int x){return 0;}}; int f(B *b){return b->v(1);}", cpp=True), [])


if __name__ == "__main__":
    unittest.main()
