from pathlib import Path
import tempfile
import unittest

from benchmarks.grass_return_providers import actual_body
from frontend import load
from write_checks import direct_string_operands, inspect


class DirectOperandTests(unittest.TestCase):
    def test_project_provider_needs_body_and_exact_used_operand(self):
        with tempfile.TemporaryDirectory() as tmp:
            caller=Path(tmp)/"caller.c"
            provider=Path(tmp)/"provider.c"
            stmt='void f(char *d){sprintf(d,"%s",label());}'
            caller.write_text('#include <stdio.h>\nextern const char *label(void);\n'+stmt+'\n')
            provider.write_text('const char *label(void){return "example";}\n')
            sink=(str(caller),3,stmt.index("sprintf")+1)
            source=(str(caller),3,stmt.index("label")+1)
            alone=load([caller],[],promote=False)
            linked=load([caller,provider],[],promote=False)
            self.assertFalse(actual_body(alone,"label",source,sink,2))
            self.assertTrue(actual_body(linked,"label",source,sink,2))
            self.assertFalse(actual_body(linked,"label",source,sink,1))
            self.assertFalse(actual_body(linked,"label",(str(provider),*source[1:]),sink,2))

    def check(self, body, ext="c", flags=(), prefix=""):
        with tempfile.TemporaryDirectory() as tmp:
            source=Path(tmp)/("example."+ext)
            source.write_text("#include <stdlib.h>\n#include <stdio.h>\n"+prefix+
                              "void example(void){char buf[16];\n"+body+"\n}\n")
            job=(str(source),list(flags),tmp)
            ast=inspect(job)
            self.assertNotIn("error", ast)
            result=direct_string_operands(job,ast["sites"])
            self.assertNotEqual(result["status"],"ir_failed",result)
            return result["matches"],ast["sites"]

    def test_actual_vararg_in_emitted_ir_and_exact_positions(self):
        for ext in ("c","cpp"):
            matches,sites=self.check('sprintf(buf,"%d%s",7,\n getenv("EXAMPLE"));', ext)
            self.assertEqual(len(matches),1)
            self.assertEqual((matches[0]["argument"],matches[0]["source"][1:],matches[0]["sink"][1:]),
                             (3,(5,2),(4,1)))
            self.assertEqual(sites[0]["status"],"length_unresolved")

    def test_precision_bounded_write_and_unevaluated_controls(self):
        for stmt in ('sprintf(buf,"%.3s",getenv("X"));','snprintf(buf,sizeof buf,"%s",getenv("X"));',
                     '(void)sizeof(sprintf(buf,"%s",getenv("X")));','if(0) sprintf(buf,"%s",getenv("X"));',
                     'sprintf(buf,"%s",getenv("X")+1);',
                     'sprintf(buf,"%s","short",getenv("X"));'):
            with self.subTest(stmt=stmt): self.assertEqual(self.check(stmt)[0],[])

    def test_definition_in_module_and_builtin_disablement(self):
        stmt='sprintf(buf,"%s",getenv("X"));'
        self.assertEqual(self.check(stmt,prefix='char *getenv(const char *p){return (char *)"short";}\n')[0],[])
        self.assertEqual(self.check(stmt,flags=["-fno-builtin"])[0],[])

    def test_neighboring_or_ambiguous_source_coordinate_is_not_a_certificate(self):
        with tempfile.TemporaryDirectory() as tmp:
            unit=Path(tmp)/"x.c"
            unit.write_text('#include <stdlib.h>\n#include <stdio.h>\nvoid f(void){char d[5];sprintf(d,"%s",getenv("X"));}')
            job=(str(unit),[],tmp)
            sites=inspect(job)["sites"]
            self.assertEqual(len(direct_string_operands(job,sites)["matches"]),1)
            self.assertFalse(direct_string_operands(job,sites*2)["matches"])
            sites[0]["unbounded_return_declarations"][0]["call_column"]+=1
            self.assertFalse(direct_string_operands(job,sites)["matches"])
