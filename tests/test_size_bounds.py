import json
from pathlib import Path
import subprocess
import tempfile
import unittest

TOOL=Path(__file__).resolve().parents[1]/"build/size-bounds"


class LocalSizeTests(unittest.TestCase):
    def check(self,source,name="sample.c"):
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/name
            f.write_text(source)
            p=subprocess.run([str(TOOL),str(f)],check=True,capture_output=True,text=True)
            return [json.loads(line) for line in p.stdout.splitlines()]

    def test_local_range_and_unsafe_intermediate(self):
        calls=self.check("#include <stdlib.h>\nvoid f(unsigned short a,unsigned b,int i){\n"
                         "malloc(a*3*sizeof(int));\nmalloc(b*3*sizeof(int));\n"
                         "malloc((unsigned short)i * sizeof(int));\nmalloc(19);\n}")
        self.assertEqual([c["bounded_local_arithmetic"] for c in calls],[True,False,False,False])
        self.assertEqual(int(calls[0]["max_bytes"]),65535*3*4)

    def test_array_and_unrelated_call(self):
        calls=self.check("int *f(unsigned short x){return new int[x*2];}\n"
                         "namespace other{void *malloc(unsigned long);}\n"
                         "void *g(unsigned short x){return other::malloc(x*4);}", "s.cpp")
        self.assertEqual([c["api"] for c in calls],["new[]"])
        self.assertEqual(int(calls[0]["max_bytes"]),65535*2*4)
