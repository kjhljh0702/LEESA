"""Credential / key-material checker: positives and protected controls."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_secrets

H = ("#include <string.h>\n#include <stdio.h>\n#include <stdlib.h>\n"
     "int LogonUserA(const char*,const char*,const char*,unsigned,unsigned,void**);\n"
     "int recv(int,char*,int,int); int VirtualLock(void*,unsigned long); void SecureZeroMemory(void*,unsigned long);\n"
     "int CryptDecrypt(unsigned long,unsigned long,int,unsigned,unsigned char*,unsigned*);\n")


def findings_all(source):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / "a.c"
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_secrets.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))


def kinds(source, tier="must"):
    return sorted({f["kind"] for f in findings_all(source) if f["tier"] == tier})


@unittest.skipUnless(typed_secrets.TOOL.is_file(), "build/typed-secrets not built")
class Secrets(unittest.TestCase):
    def test_hardcoded_and_network(self):
        got = kinds(H + "void f(void){char p[100]; void *t; strcpy(p,\"Pass1\"); if(LogonUserA(\"u\",\"d\",p,2,0,&t)) puts(\"ok\");}")
        self.assertTrue({"hardcoded_credential", "unlocked_credential", "stack_credential_not_cleared"} <= set(got), got)
        got = kinds(H + "void f(int s){char p[100]; void *t; recv(s,p,99,0); LogonUserA(\"u\",\"d\",p,2,0,&t);}")
        self.assertIn("credential_from_network", got)

    def test_protected(self):
        src = H + ("void f(int s,unsigned long k){char p[100]; unsigned n=99; void *t; VirtualLock(p,100); recv(s,p,99,0);"
                   " CryptDecrypt(k,0,1,0,(unsigned char*)p,&n); LogonUserA(\"u\",\"d\",p,2,0,&t); SecureZeroMemory(p,100);}")
        got = kinds(src)
        for k in ("credential_from_network", "unlocked_credential", "stack_credential_not_cleared"):
            self.assertNotIn(k, got)
        self.assertEqual(kinds(src, "sanitized"), ["credential_protected"])

    def test_heap_release_and_logging(self):
        got = kinds(H + "void f(void){char *p=malloc(100); void *t; if(!p) return; strcpy(p,\"x\"); LogonUserA(\"u\",\"d\",p,2,0,&t);"
                        " fprintf(stderr,\"%s\\n\",p); free(p);}")
        self.assertTrue({"released_without_clearing", "credential_to_console"} <= set(got), got)


if __name__ == "__main__":
    unittest.main()
