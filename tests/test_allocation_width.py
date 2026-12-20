import tempfile
import unittest
from pathlib import Path

from allocation_width import inspect


class AllocationWidths(unittest.TestCase):
    def check(self, body, flags=(), suffix=".c"):
        with tempfile.TemporaryDirectory() as tmp:
            source=Path(tmp)/("size"+suffix)
            source.write_text("#include <stdlib.h>\n"+body)
            return inspect(source,flags,tmp)["sites"]

    def test_widen_after_add_and_constant_scale(self):
        sites=self.check("void *f(unsigned n) { return malloc(sizeof(int)*(size_t)(n+1)); }")
        self.assertEqual(len(sites),1)
        s=sites[0]
        self.assertEqual((s["operator"],s["width"],s["size_width"]),("add",32,64))
        self.assertTrue(s["range_may_exceed"])
        self.assertFalse(s["signed_extension"])

    def test_range_guard_and_signed_product(self):
        sites=self.check("void *f(int n) { return malloc((size_t)(n*3)); }\n"
                         "void *g(int n) { if (n<0 || n>100) return 0; return malloc((size_t)(n*3)); }")
        self.assertEqual([(s["sink"][1],s["range_may_exceed"]) for s in sites],[(2,True),(3,False)])

    def test_size_t_first_and_lossy_mask_excluded(self):
        self.assertEqual(self.check("void *f(unsigned n) { return malloc(((size_t)n+1)*4); }\n"
                                    "void *g(unsigned n) { return malloc((n+1)&255u); }"),[])

    def test_calloc_and_realloc_only_count_slots(self):
        sites=self.check("void *f(unsigned n) { return calloc(n+1, 4); }\n"
                         "void *g(void *p,unsigned n) { return realloc(p, n-1); }",suffix=".cpp")
        self.assertEqual([(s["allocator"],s["argument"],s["range_may_exceed"]) for s in sites],
                         [("calloc",0,True),("realloc",1,True)])

    def test_non_builtin_and_local_allocator_excluded(self):
        self.assertEqual(self.check("void *f(int n) { return malloc(n+1); }",["-fno-builtin"]),[])
        self.assertEqual(self.check("extern void *local_alloc(size_t);\n"
                                    "void *f(unsigned n) { return local_alloc(n+1); }"),[])

    def test_separate_location_for_operation(self):
        sites=self.check("void *f(unsigned n) { unsigned k=n+1;\n return malloc(k); }")
        self.assertEqual([(s["arithmetic"][1],s["sink"][1]) for s in sites],[(2,3)])
