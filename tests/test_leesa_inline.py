"""The inlined view (build/leesa-inline): flows become visible, nothing is merged or folded away."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common

TOOL = typed_common.INLINER


def view(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        out = typed_common.inlined_view(linked, tmp)
        return subprocess.run(["llvm-dis-10", str(out), "-o", "-"], capture_output=True, text=True, check=True).stdout


@unittest.skipUnless(TOOL.is_file(), "build/leesa-inline not built")
class InlinedView(unittest.TestCase):
    def test_locals_stay_separate(self):
        ir = view("void use(char*); static void a(void){char b[100]; use(b);} static void c(void){char d[100]; use(d);}\n"
                  "void f(void){a(); c();}")
        body = ir.split("define dso_local void @f()")[1].split("\n}\n")[0]
        self.assertEqual(body.count("alloca [100 x i8]"), 2)

    def test_flag_stored_before_call_is_forwarded(self):
        ir = view("static int flag; extern int g(void);\nstatic int src(void){ if(flag) return g(); return 7; }\n"
                  "int f(void){ flag = 0; return src(); }")
        body = ir.split("define dso_local i32 @f()")[1].split("\n}\n")[0]
        self.assertNotIn("load i32, i32* @flag", body)

    def test_devirtualised(self):
        ir = view("struct B{virtual int act(int x)=0; virtual ~B(){}}; struct D:B{int act(int x){return 100/x;}};\n"
                  "int f(int x){D d; B &b=d; return b.act(x);}", cpp=True)
        body = ir.split("@_Z1fi(")[1].split("\n}\n")[0]
        self.assertIn("sdiv i32 100", body)              # the virtual target was devirtualised and inlined

    def test_folding_is_known(self):
        # Inlining with a constant argument simplifies 100/0 to undef: flaws can vanish from this view (the
        # normal view still has them), and undef there is not an uninitialised value (nullinit ignores it).
        ir = view("static int div(int d){return 100/d;}\nint f(void){return div(0);}")
        self.assertNotIn("sdiv i32 100, 0", ir)


if __name__ == "__main__":
    unittest.main()
