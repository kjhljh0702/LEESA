"""AST statement facts: positives and correct-code controls."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_syntax

H = "#include <stdlib.h>\nextern void use(int); extern int get(void);\n"


def kinds(source, cpp=False):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / ("a.cpp" if cpp else "a.c")
        unit.write_text(source)
        return sorted({f["kind"] for f in typed_syntax.analyze(None, dict(units=[str(unit)], flags=["-w"], cwd=tmp)) if f["tier"] != "sanitized"})


@unittest.skipUnless(typed_syntax.TOOL.is_file(), "build/typed-syntax not built")
class Positive(unittest.TestCase):
    def test_each(self):
        self.assertEqual(kinds(H + "void f(void){int x=get(); if(x=5) use(1);}"), ["assignment_as_condition"])
        self.assertEqual(kinds(H + "void f(void){int x=get(); x==5; use(x);}"), ["comparison_as_statement"])
        self.assertEqual(kinds(H + "void f(void){int x=get(),y=0;\n  if(x)\n    use(1);\n    y=1;\n  use(y);}"), ["misleading_indentation"])
        self.assertEqual(kinds(H + "void f(void){int x=get(),y=0;\n  if(x);\n  {\n    y=1;\n  }\n  use(y);}"), ["empty_body"])
        self.assertEqual(kinds(H + "void f(void){switch(get()){\ncase 0: use(0);\ncase 1: use(1); break;\ndefault: break;}}"),
                         ["case_fall_through"])
        self.assertEqual(kinds(H + "void f(void){switch(get()){\ncase 0: use(0); break;\n}}"), ["switch_without_default"])
        self.assertEqual(kinds(H + "void f(void){int *p; p=(int*)malloc(sizeof(p)); use(*p);}"), ["sizeof_pointer_allocation"])


    def test_quality_and_errors(self):
        I = "#include <stdio.h>\n#include <errno.h>\n#include <math.h>\n" + H
        self.assertEqual(kinds(I + "void f(void){int a=1,b=2; a+b; use(a);}"), ["no_effect_statement"])
        self.assertEqual(kinds(I + "void f(void){int a=get(); a=a; use(a);}"), ["self_assignment"])
        self.assertEqual(kinds(I + "void f(void){int x=get(); if(x==0){} else use(x);}"), ["empty_block"])
        self.assertEqual(kinds(I + "void f(void){switch(get()){case 0: break;}}"), ["empty_block", "switch_without_default"])
        self.assertEqual(kinds(I + "static void h(void){}\nvoid f(void){h();}"), ["empty_function"])
        self.assertEqual(kinds(I + "void f(char *b){if(fgets(b,9,stdin)==NULL){}\nuse(b[0]);}"), ["error_ignored"])
        self.assertEqual(kinds(I + "void f(void){FILE *p=fopen(\"a\",\"r\"); if(p==NULL){\n}\nuse(0);}"), ["error_ignored"])
        self.assertEqual(kinds(I + "void f(void){errno=0; double d=sqrt(-1.0); if(errno==EDOM){}\nuse((int)d);}"), ["error_ignored"])
        self.assertEqual(kinds(I + "void f(void){\n /* TODO: later */\n use(1);}"), ["suspicious_comment"])


    def test_api_and_exceptions(self):
        C = "#include <stdio.h>\n#include <stdlib.h>\n#include <fcntl.h>\n#include <unistd.h>\n" + H
        self.assertEqual(kinds(C + "void f(void){char n[]=\"tXXXXXX\"; int d=mkstemp(n);\nif(d!=-1){ use(d);\n}\n}"), ["temp_file_not_removed"])
        self.assertEqual(kinds(C + "void f(void){char b[9]; gets(b); use(b[0]);}"), ["unbounded_input_read"])
        self.assertEqual(kinds(C + "void f(void){char *p=(char*)0x400000; use(*p);}"), ["fixed_address_pointer"])
        self.assertEqual(kinds(C + "void f(void){char *n=tmpnam(NULL); int d=open(n,O_RDWR|O_CREAT,0600); use(d); unlink(n);}"),
                         ["insecure_temp_file"])
        X = "#include <iostream>\n#include <stdexcept>\nusing namespace std;\nvoid use(int);\n"
        self.assertEqual(kinds(X + "void f(){char b[9]; cin >> b; use(b[0]);}", cpp=True), ["unbounded_input_read"])
        self.assertEqual(kinds(X + "void f(){try{use(1);}catch(...){use(2);}}", cpp=True), ["generic_catch"])
        self.assertEqual(kinds(X + "void f(){try{use(1);}catch(exception &){use(2);}}", cpp=True), ["generic_catch"])
        self.assertEqual(kinds(X + "void f(){throw exception();}", cpp=True), ["generic_throw"])


    def test_win32_facts(self):
        W = ("#define GENERIC_ALL 0x10000000\n#define GENERIC_READ 0x80000000\n#define HKEY_LOCAL_MACHINE ((void*)2)\n"
             "#define HKEY_CURRENT_USER ((void*)1)\n#define CALG_MD5 0x8003\n#define CALG_SHA_256 0x800c\n#define CALG_3DES 0x6603\n"
             "void *CreateFileA(const char*,unsigned,unsigned,void*,unsigned,unsigned,void*);\n"
             "long RegOpenKeyExA(void*,const char*,unsigned,unsigned,void**);\n"
             "int CreateProcessA(const char*,char*,void*,void*,int,unsigned,void*,const char*,void*,void*);\n"
             "int CryptCreateHash(unsigned long,unsigned,unsigned long,unsigned,unsigned long*);\n"
             "int CryptDeriveKey(unsigned long,unsigned,unsigned long,unsigned,unsigned long*);\n"
             "int CryptDecrypt(unsigned long,unsigned long,int,unsigned,unsigned char*,unsigned*);\n" + H)
        self.assertEqual(kinds(W + "void f(void){CreateFileA(\"a\",GENERIC_ALL,0,0,1,0,0);}"), ["full_access_request"])
        self.assertEqual(kinds(W + "void f(void){void *k; RegOpenKeyExA(HKEY_LOCAL_MACHINE,\"s\",0,0,&k);}"), ["machine_wide_privilege"])
        self.assertEqual(kinds(W + "void f(void){CreateProcessA(0,\"C:\\\\Program Files\\\\App a\",0,0,0,0,0,0,0,0);}"), ["ambiguous_command_line"])
        self.assertEqual(kinds(W + "void f(unsigned long p){unsigned long h; CryptCreateHash(p,CALG_MD5,0,0,&h);}"), ["weak_hash"])
        self.assertEqual(kinds(W + "void f(unsigned long p,unsigned long h,unsigned char *b,unsigned *n){unsigned long k;"
                                   " CryptDeriveKey(p,CALG_3DES,h,0,&k); CryptDecrypt(k,0,1,0,b,n);}"), ["weak_cipher"])
        for c in [W + "void f(void){CreateFileA(\"a\",GENERIC_READ,0,0,1,0,0);}",
                  W + "void f(void){void *k; RegOpenKeyExA(HKEY_CURRENT_USER,\"s\",0,0,&k);}",
                  W + "void f(void){CreateProcessA(0,\"\\\"C:\\\\Program Files\\\\App\\\" a\",0,0,0,0,0,0,0,0);}",
                  W + "void f(unsigned long p){unsigned long h; CryptCreateHash(p,CALG_SHA_256,0,0,&h);}"]:
            self.assertEqual(kinds(c), [], c)


@unittest.skipUnless(typed_syntax.TOOL.is_file(), "build/typed-syntax not built")
class CorrectCode(unittest.TestCase):
    def test_clean(self):
        for c in [H + "void f(void){int x; if((x=get())) use(x); while((x=get())!=0) use(x);}",
                  H + "void f(void){int x=get(); if(x==5) use(1);}",
                  H + "void f(void){int x=get();\n  if(x)\n    use(1);\n  use(2);}",
                  H + "void f(void){switch(get()){\ncase 0:\ncase 1: use(1); break;\ndefault: return;}}",   # shared body
                  H + "void f(void){switch(get()){\ncase 0: use(0); return;\ncase 1: exit(1);\ndefault: break;}}",
                  H + "enum E{A,B}; void f(enum E e){switch(e){case A: use(0); break; case B: break;}}",
                  H + "void f(void){int *p; p=(int*)malloc(sizeof(*p)); use(*p);}",
                  H + "void f(void){int **p; p=(int**)malloc(sizeof(p)); use(**p);}",      # pointer-sized element
                  H + "#define CHECK(c) if(c);\nvoid f(void){CHECK(get()) use(1);}",
                  H + "/* TODO: file header */\nvoid f(void){ (void)get(); use(1);}",                 # outside a function
                  H + "void f(void){\n#if 0\n /* FIXME */\n#endif\n use(1);}",                      # skipped region
                  H + "enum E{A,B}; void f(enum E e){switch(e){case A: use(0); break; case B: break;}}",
                  H + "void f(char *b){if(b==0){use(0);} else use(1);}",
                  "#include <stdio.h>\n#include <fcntl.h>\n" + H + "void f(void){char *n=tmpnam(NULL); int d=open(n,O_RDWR|O_CREAT|O_EXCL,0600); use(d); unlink(n);}",
                  H + "void f(void){char *p=(char*)0; use(p!=0);}"]:
            self.assertEqual(kinds(c), [], c)
        X = "#include <iostream>\n#include <stdexcept>\nusing namespace std;\nvoid use(int);\n"
        for c in [X + "void f(){char b[9]; cin.width(9); cin >> b; use(b[0]);}",
                  X + "void f(){try{use(1);}catch(out_of_range &){use(2);}}",
                  X + "void f(){throw out_of_range(\"x\");}"]:
            self.assertEqual(kinds(c, cpp=True), [], c)
        self.assertEqual(kinds("void use(int); int get(); void f(){switch(get()){case 0: use(0); [[fallthrough]];\n"
                               "case 1: use(1); break; default: break;}}", cpp=True), [])


if __name__ == "__main__":
    unittest.main()
