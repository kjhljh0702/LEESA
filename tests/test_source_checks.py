import tempfile
import unittest
from pathlib import Path

try:
    from source_checks import inspect_file, pair_context
except ModuleNotFoundError as exc:
    if exc.name not in {"tree_sitter","tree_sitter_c","tree_sitter_cpp"}: raise
    inspect_file=None


@unittest.skipUnless(inspect_file,"optional C/C++ source parser is not installed")
class SourceChecksTests(unittest.TestCase):
    def inspect(self,body,suffix=".c"):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/("unit"+suffix)
            p.write_text(body)
            return inspect_file(p,range(1,len(body.splitlines())+1))

    def test_allocation_needs_arithmetic_on_a_value(self):
        r=self.inspect("void f(int n){\n  malloc(sizeof(int) * 2);\n  calloc(n,sizeof(int));\n"
                       "  malloc(n * sizeof(int));\n  malloc(arr[n+1]);\n}")
        self.assertEqual(r["signals"],{4:[("malloc","size_arithmetic")]})
        self.assertEqual(r["locations"][4],"function_definition")

    def test_do_not_trace_across_control_flow(self):
        r=self.inspect("void f(int n){\n int sz=n*5;\n malloc(sz);\n if(n) sz=1;\n malloc(sz);\n}")
        self.assertEqual(r["signals"],{3:[("malloc","assigned_size_arithmetic")]})

    def test_glib_only_inspects_size_operands_and_explicit_arithmetic(self):
        r=self.inspect("void f(int n, char *p){\n g_realloc(p+n, 32);\n g_malloc_n(n,4);\n"
                       " g_malloc_n(n+1,4);\n g_malloc(n*8);\n}")
        self.assertEqual(r["signals"],{4:[("g_malloc_n","size_arithmetic")],
                                       5:[("g_malloc","size_arithmetic")]})

    def test_local_c_size_copy_and_barriers(self):
        body="void f(int n){\n int a=n*4;\n int b=a;\n int other=0;\n"
        self.assertEqual(self.inspect(body+" malloc(b);\n}")["signals"],
                         {5:[("malloc","local_size_arithmetic")]})
        for barrier in ("b=8;","update(&b);","if(n) b=8;","*ptr=0;","other=touch();"):
            with self.subTest(barrier=barrier):
                self.assertFalse(self.inspect(body+barrier+"\n malloc(b);\n}")["signals"])
        self.assertFalse(self.inspect(body+" malloc(b);\n}",".cpp")["signals"])

    def test_safe_format_and_dynamic_format(self):
        r=self.inspect('void f(char *s){\n printf("%s",s);\n fprintf(stderr,s);\n}',".cpp")
        self.assertEqual(r["signals"],{3:[("fprintf","nonliteral_format")]})
        self.assertEqual(r["format_call_forms"],{1:[],2:["literal"],3:["expression"],4:[]})

    def test_format_forms_do_not_classify_data_arguments_or_nested_calls(self):
        r=self.inspect('void f(char *s){\n syslog(1,"%s",pick(s));\n vsnprintf(p,8,fmt,ap);\n (*logfn)(s);\n}')
        self.assertEqual(r["format_call_forms"][2],["literal","other_direct_call"])
        self.assertEqual(r["format_call_forms"][3],["expression"])
        self.assertEqual(r["format_call_forms"][4],["other_call_expression"])

    def test_comment_and_unexpanded_include(self):
        r=self.inspect('#include "absent.h"\n// malloc(n*4);\n\nint f(){return 0;}\n')
        self.assertFalse(r["signals"])
        self.assertEqual(r["locations"][2],"comment")
        self.assertEqual(r["locations"][3],"blank")

    def test_direct_lexical_link_requires_adjacent_statements(self):
        c=self.inspect("int f(int k){\n int n=k+1;\n // units\n return use(n*2);\n}")["contexts"]
        self.assertEqual(pair_context(c[2],c[4],True),"adjacent_definition_and_argument")
        self.assertEqual(pair_context(c[2],c[4],False),"different_functions")
        self.assertEqual(pair_context(c.get(3),c[4],True),"location_not_mapped_to_function")

    def test_context_does_not_imply_propagation(self):
        for body in (" alter();\n return use(n);"," return use(sizeof(n));",
                     " if(flag) return use(n);"," int m=0; return use(n);"):
            with self.subTest(body=body):
                c=self.inspect("int f(int k){\n int n=k;\n"+body+"\n}")["contexts"]
                self.assertEqual(pair_context(c[2],c[3+body.count(chr(10))],True),"same_function")
