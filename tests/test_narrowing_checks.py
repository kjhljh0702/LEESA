from pathlib import Path
import tempfile
import unittest

from narrowing_checks import inspect


class NarrowingTests(unittest.TestCase):
    def check(self, src, name="fixture.c",wrap=False):
        with tempfile.TemporaryDirectory() as d:
            unit=Path(d)/name
            unit.write_text(src)
            row=inspect((unit,[],d),unsigned_wrap=wrap)
            self.assertEqual(row["status"],"checked",row)
            self.assertTrue(all(s["file"]==str(unit) for s in row["sites"]))
            return row["sites"]

    def test_unsigned_wrap_is_separate_from_conversion_and_signed_arithmetic(self):
        src="""unsigned add(void){unsigned x=~0u; return x+1;}
unsigned sub(void){unsigned x=0; return x-1;}
unsigned mul(void){unsigned x=1u<<31; return x*2;}
int signedop(void){int x=2147483647; return x+1;}
unsigned fit(unsigned x){return (x&7)*3;}
unsigned runtime(unsigned x){return x+1;}
unsigned narrowed(void){unsigned x=256;return (unsigned char)x;}
unsigned guarded(int b){if(b){unsigned x=~0u; return x+1;}return 0;}
"""
        for name in ("fixture.c","fixture.cpp"):
            sites=self.check(src,name,True)
            self.assertEqual([(s["line"],s["op"],s["direction"],s["width"]) for s in sites],
                             [(1,"add","above_max",32),(2,"sub","below_min",32),(3,"mul","above_max",32)])

    def test_promotion_then_signed_narrowing_is_not_arithmetic_overflow(self):
        for name in ("test.c","test.cpp"):
            sites=self.check("int example(void){\n int a=127; signed char c=a+1; return c;\n}",name)
            self.assertEqual(len(sites),1)
            s=sites[0]
            self.assertEqual((s["line"],s["direction"],s["from_bits"],s["to_bits"],
                              s["before"],s["after"]),(2,"above_max",32,8,"128","-128"))

    def test_below_min_and_unsigned_transport_use_mathematical_values(self):
        s,=self.check("int example(void){int x=-129; signed char c=x; return c;}")
        self.assertEqual((s["direction"],s["before"],s["after"]),("below_min","-129","127"))
        s,=self.check("int example(void){unsigned int x=256; unsigned char c=x; return c;}")
        self.assertEqual((s["from_signed"],s["to_signed"],s["after"]),(False,False,"0"))

    def test_unknown_runtime_value_explicit_cast_fit_and_dead_code(self):
        src="""int runtime(int x) { signed char c=x; return c; }
int explicit_cast(void) { int x=128; return (signed char)x; }
int fits(void) { int x=-128; signed char c=x; return c; }
int unused(void) { if(0){int x=128; signed char c=x; return c;} return 0; }
int branch(int x) { if(x){int v=128; signed char c=v; return c;} return 0; }
"""
        self.assertEqual(self.check(src),[])

    def test_compile_error_and_non_source_are_not_clean_results(self):
        self.assertEqual(inspect(("ignored.bc",[],"."))["status"],"not_source")
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/"bad.c"
            p.write_text("#error fixture\n")
            row=inspect((p,[],d))
            self.assertEqual(row["status"],"failed")
            self.assertIn("fixture",row["error"])
