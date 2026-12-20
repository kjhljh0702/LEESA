"""Return-value checker: positives and correct-code controls."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
import typed_common
import typed_retcheck

H = "#include <stdio.h>\n#include <string.h>\nextern void use(int);\n"


def findings_all(source):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / "a.c"
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_retcheck.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))



def findings(*a, **k):
    """Findings that are claims (sanitizer records left out)."""
    return [f for f in findings_all(*a, **k) if f["tier"] != "sanitized"]

def kinds(source):
    return sorted({f["kind"] for f in findings(source) if f["tier"] != "sanitized"})


@unittest.skipUnless(typed_retcheck.TOOL.is_file(), "build/typed-retcheck not built")
class Positive(unittest.TestCase):
    def test_unchecked(self):
        for c in ["void f(void){fputs(\"x\",stdout);}", "void f(char *b,FILE *fp){fgets(b,9,fp);}",
                  "void f(char *b,FILE *fp){(void)fread(b,1,9,fp);}", "void f(void){putchar('a');}"]:
            self.assertEqual(kinds(H + c), ["unchecked_return_value"], c)

    def test_incorrect(self):
        for c in ["void f(void){if(fputs(\"x\",stdout)==0) use(1);}",
                  "void f(char *b,FILE *fp){if(fgets(b,9,fp)<0) use(1);}",
                  "void f(char *b,FILE *fp){if(fread(b,1,9,fp)==0) use(1);}",
                  "void f(char *b,FILE *fp){if(fscanf(fp,\"%8s\",b)==0) use(1);}",
                  "void f(int *d,FILE *fp){if(fscanf(fp,\"%d\",d)==EOF) use(1);}",       # misses the matching failure 0
                  "void f(char *b){if(snprintf(b,9,\"%s\",\"x\")==0) use(1);}",
                  "void f(void){if(putchar('a')==0) use(1);}",
                  "void f(void){if(fputs(\"x\",stdout)) use(1);}",                    # success may be positive
                  "extern void *CreateMutexA(void*,int,void*); extern int CloseHandle(void*);\n"
                  "void f(void){void *h=CreateMutexA(0,0,0); if(h==(void*)-1) return; CloseHandle(h);}"]:
            self.assertEqual(kinds(H + c), ["incorrect_return_check"], c)

    def test_thresholds_are_potential(self):
        for c in ["void f(char *s,int *a,int *b,int *d){if(sscanf(s,\"%d %d %d\",a,b,d)>=2) use(1);}",
                  "void f(char *b,const char *d){if(snprintf(b,9,\"%s/x\",d)>=9) use(1);}"]:
            self.assertEqual({(x["kind"], x["tier"]) for x in findings(H + c)}, {("incorrect_return_check", "potential")}, c)
        self.assertEqual({(x["kind"], x["tier"]) for x in findings(H + "void f(char *s,int *a){if(sscanf(s,\"v: %d\",a)) use(1);}")},
                         {("incorrect_return_check", "must")})                         # EOF taken as success

    def test_untested_handle_consumed(self):
        got = findings(H + "extern void *CreateNamedPipeA(const char*,int); extern int ConnectNamedPipe(void*,void*);\n"
                           "extern int CloseHandle(void*);\nvoid f(void){void *h=CreateNamedPipeA(\"p\",1);\nConnectNamedPipe(h,0);\nCloseHandle(h);}")
        self.assertEqual({(x["kind"], x["line"]) for x in got}, {("unchecked_return_value", n) for n in (6, 7, 8)})


@unittest.skipUnless(typed_retcheck.TOOL.is_file(), "build/typed-retcheck not built")
class CorrectCode(unittest.TestCase):
    def test_correct(self):
        for c in ["void f(void){if(fputs(\"x\",stdout)==EOF) use(1);}",
                  "void f(void){if(printf(\"x\")<0) use(1);}",
                  "void f(char *b,FILE *fp){if(fgets(b,9,fp)==NULL) use(1);}",
                  "void f(char *b,FILE *fp){while(fgets(b,9,fp)) use(1);}",
                  "void f(char *b,FILE *fp){if(fread(b,1,9,fp)!=9) use(1);}",
                  "void f(char *b,FILE *fp){if(fread(b,9,1,fp)==0) use(1);}",                # nmemb 1: 0 is the only failure
                  "void f(char *b,FILE *fp){if(fscanf(fp,\"%8s\",b)==EOF) use(1);}",        # %s cannot fail matching
                  "void f(int *d,FILE *fp){if(fscanf(fp,\"%d\",d)!=1) use(1);}",
                  "void f(void){if(fwrite(\"ab\",1,strlen(\"ab\"),stdout)!=strlen(\"ab\")) use(1);}",
                  "void f(void){int r=fputc('a',stdout); use(r);}",                          # used otherwise: no claim
                  "static const int Z=0; void f(void){if(Z) fputs(\"x\",stdout);}",          # dead call
                  "void f(void){if(remove(\"x\")==0) use(1);}",
                  "void f(FILE *fp){fputs(\"x\",fp); if(ferror(fp)) use(1);}",                 # error indicator tested                               # not judged
                  "void f(int *d,FILE *fp){int r=fscanf(fp,\"%d\",d); if(r==EOF||r==0) use(1);}",
                  "extern void *CreateMutexA(void*,int,void*); extern int CloseHandle(void*); extern void keep(void*);\n"
                  "void f(void){void *h=CreateMutexA(0,0,0); keep(h);}",                      # unknown routine may test it
                  "extern void *CreateMutexA(void*,int,void*); extern int CloseHandle(void*);\n"
                  "void f(void){void *h=CreateMutexA(0,0,0); if(h==0) return; CloseHandle(h);}"]:
            self.assertEqual(kinds(H + c), [], c)


if __name__ == "__main__":
    unittest.main()


E2 = "#include <stdlib.h>\n#include <errno.h>\n#include <math.h>\nextern void use(long);\nextern void used(double);\n"


@unittest.skipUnless(typed_retcheck.TOOL.is_file(), "build/typed-retcheck not built")
class Errno(unittest.TestCase):
    def test_unchecked(self):
        for c in ["void f(const char *s){long v=strtol(s,0,10); use(v);}",
                  "void f(void){double r=sqrt(-1.0); used(r);}"]:
            self.assertEqual(kinds(E2 + c), ["errno_unchecked"], c)
        pot = [f for f in findings(E2 + "void f(double x){double r=sqrt(x); used(r);}") if f["kind"] == "errno_unchecked"]
        self.assertTrue(pot and all(f["tier"] == "potential" for f in pot))

    def test_checked_or_compared(self):
        for c in ["void f(const char *s){errno=0; long v=strtol(s,0,10); if(errno==ERANGE) return; use(v);}",
                  "void f(const char *s){long v=strtol(s,0,10); if(v==LONG_MAX) return; use(v);}",   # compared: not judged
                  "void f(double x){double r=sqrt(x); if(isnan(r)) return; used(r);}",
                  "void f(const char *s){strtol(s,0,10);}",                                       # result unused
                  "void f(double y){used(sqrt(2.0) * y);}",                                        # cannot fail
                  "void f(void){use(strtol(\"12\",0,10));}",                                      # cannot fail
                  "long f(const char *s){return strtol(s,0,10);}",                                  # the caller may test errno
                  "struct t {long v;}; int f(struct t *x, const char *s){x->v=strtol(s,0,10); return errno != 0;}"]:
            self.assertEqual(kinds(E2 + "#include <limits.h>\n" + c), [], c)
        san = [f for f in findings_all(E2 + "void f(const char *s){errno=0; long v=strtol(s,0,10); if(errno) return; use(v);}")
               if f["kind"] == "errno_checked"]
        self.assertEqual(len(san), 1)
