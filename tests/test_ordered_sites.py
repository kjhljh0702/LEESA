import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from frontend import ROOT


class OrderedSitesTests(unittest.TestCase):
    def run_case(self,body,a="input",b="observe",root="main"):
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/"order.c";bc=Path(tmp)/"order.bc"
            src.write_text("extern int input(void), observe(void);\n"+body)
            subprocess.run(["clang-10","-O0","-gline-tables-only","-emit-llvm","-c",src,"-o",bc],check=True)
            req=[dict(source=dict(externs=[a]),sink=dict(externs=[b]),
                      **({"root":root} if root is not None else {"all_defined_entries":True}))]
            return json.loads(subprocess.check_output([ROOT/"build/ordered-sites",bc],input=json.dumps(req),text=True))[0]

    def test_child_must_return_to_its_caller_not_a_sibling(self):
        # A context-insensitive return edge from helper would give a spurious order.
        code=("void helper(void){} void left(void){input();helper();} "
              "void right(void){helper();observe();} "
              "int main(int n,char**v){if(n) left(); else right();return 0;}")
        r=self.run_case(code); self.assertTrue(r["source_reachable"] and r["sink_reachable"])
        self.assertFalse(r["ordered"])
        self.assertTrue(self.run_case(code.replace("else right();","right();"))["ordered"])

    def test_independent_roots_are_not_stitched_together(self):
        r=self.run_case("void left(void){input();} void right(void){observe();}",root=None)
        self.assertTrue(r["source_reachable"] and r["sink_reachable"])
        self.assertEqual((r["entries"],r["entries_with_both"],r["entries_with_order"]),(2,0,0))
        r=self.run_case("void left(void){input();observe();} void right(void){observe();}",root=None)
        self.assertEqual((r["entries_with_both"],r["entries_with_order"]),(1,1))

    def test_nonreturning_callee_keeps_its_prefix_not_its_continuation(self):
        code="void f(void){input(); for(;;){}} int main(void){f();observe();}"
        r=self.run_case(code)
        self.assertTrue(r["source_reachable"]);self.assertFalse(r["sink_reachable"] or r["normal_return_possible"])
        code="void f(void){input();observe();for(;;){}} int main(void){f();}"
        self.assertTrue(self.run_case(code)["ordered"])

    def test_recursion_can_return_only_if_it_has_a_base_case(self):
        code="void f(int n){if(n)f(n-1);else input();} int main(void){f(2);observe();}"
        self.assertTrue(self.run_case(code)["ordered"])
        r=self.run_case("void f(void){f();} int main(void){input();f();observe();}")
        self.assertFalse(r["ordered"] or r["normal_return_possible"])

    def test_same_site_cannot_witness_both_events_unless_repeated(self):
        self.assertFalse(self.run_case("int main(void){input();}",b="input")["ordered"])
        self.assertTrue(self.run_case("int main(void){input();input();}",b="input")["ordered"])
