"""Input-controlled array index checker (typed_index.py): defects, correct-code controls, sanitizer records."""
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "benchmarks"))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import typed_common
import typed_index

H = ("#include <stdlib.h>\n#include <string.h>\n#include <stdio.h>\nextern void use(int);\n"
     "static int get(FILE *fp){char s[64]; if(!fgets(s,64,fp)) return 0; return atoi(s);}\n")


def findings_all(source):
    with tempfile.TemporaryDirectory() as tmp:
        unit = Path(tmp) / "a.c"
        unit.write_text(source)
        linked, ssa = typed_common.compile_program([unit], ["-w"], tmp, tmp)
        return typed_index.analyze(ssa, dict(side="unit", files=[str(unit)], tmp=tmp, linked=linked))


def must(source):
    return sorted({f["kind"] for f in findings_all(source) if f["tier"] == "must"})


def sanitized(source):
    return sorted({f["detail"]["would_be"] for f in findings_all(source) if f["tier"] == "sanitized"})


@unittest.skipUnless(typed_index.TOOL.is_file(), "build/typed-index not built")
class Defects(unittest.TestCase):
    def test_lower_bound_only(self):
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d>=0){a[d]=1; use(a[0]);}}"),
                         ["input_index_write_exceeds"])

    def test_upper_bound_only(self):
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int d=0; fscanf(fp,\"%d\",&d); if(d<10){a[d]=1; use(a[0]);}}"),
                         ["input_index_write_precedes"])

    def test_heap_read_unchecked(self):
        self.assertEqual(must(H + "void f(FILE *fp){int *b=malloc(40); if(!b) exit(1); memset(b,0,40); char s[32]; fgets(s,32,fp);"
                              " long d=strtol(s,0,10); use(b[d]); free(b);}"),
                         ["input_index_read_exceeds", "input_index_read_precedes"])

    def test_rand_index(self):
        self.assertEqual(must(H + "void f(void){int a[10]={0}; int d=rand(); use(a[d]);}"), ["input_index_read_exceeds"])

    def test_struct_member_array_past_object(self):
        self.assertEqual(must(H + "struct S{int x; int a[10];};\nvoid f(FILE *fp){struct S s={0}; int d=get(fp); if(d>=0&&d<=10){s.a[d]=1; use(s.x);}}"),
                         ["input_index_write_exceeds"])

    def test_through_one_iteration_loop(self):
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int d=-1; int k; for(k=0;k<1;k++){char s[64]; if(fgets(s,64,fp)) d=atoi(s);}"
                              " if(d<10){a[d]=1; use(a[1]);}}"),
                         ["input_index_write_precedes"])

    def test_through_loop_guard_twin(self):
        # twin of CorrectCode.test_copy_cycle_with_guarded_update with the upper check missing
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int d=5; int k; for(k=0;k<1;k++){char s[64]; if(fgets(s,64,fp)){int t=atoi(s);"
                              " if(t>=0) d=t;}} a[d]=1; use(a[1]);}"),
                         ["input_index_write_exceeds"])

    def test_advanced_base_pointer_twin(self):
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int *p=a+5; int d=get(fp); if(d>=-6&&d<5){p[d]=1; use(a[0]);}}"),
                         ["input_index_write_precedes"])

    def test_wider_access_twin(self):
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d>=0&&d<=9){*(long long *)&a[d]=1; use(a[0]);}}"),
                         ["input_index_write_exceeds"])

    def test_rand_chosen_arm(self):
        self.assertEqual(must(H + "static int coin(void){return rand()%2;}\nvoid f(FILE *fp){int a[10]={0}; int d=-1; if(coin()) d=get(fp); else d=7;"
                              " if(coin()){if(d>=0){a[d]=1; use(a[0]);}} else {if(d>=0&&d<10){a[d]=1; use(a[0]);}}}"),
                         ["input_index_write_exceeds"])

    def test_allocation_failure_exit(self):
        self.assertEqual(must(H + "void f(FILE *fp){int d=get(fp); int *b=malloc(40); if(b==NULL) exit(1); if(d>=0){b[d]=1; use(b[0]);} free(b);}"),
                         ["input_index_write_exceeds"])

    def test_potential_when_not_certain(self):
        got = {(f["kind"], f["tier"]) for f in findings_all(H + "void f(FILE *fp, int c){int a[10]={0}; int d=5; if(c) d=get(fp); if(!c){a[d]=1; use(a[0]);}}")}
        self.assertIn(("input_index_write_exceeds", "potential"), got)

    def test_walk_range_fallback(self):
        # the Juliet short-conversion pattern: out-of-range input becomes -1, otherwise the value itself
        self.assertEqual(must(H + "void f(FILE *fp){int a[10]={0}; int t=get(fp); short d; if(t>32767||t<-32768) d=-1; else d=(short)t;"
                              " if(d<10){a[d]=1; use(a[0]);}}"),
                         ["input_index_write_precedes"])

    def test_wide_string_measured_as_bytes(self):
        self.assertEqual(must("#include <string.h>\n#include <wchar.h>\n#include <alloca.h>\nextern void use(void *);\n"
                              "void f(void){void *data=(void *)L\"AAAAAAAA\"; size_t n=strlen((char *)data); void *dest=alloca((n+1)*sizeof(wchar_t));"
                              " wcscpy(dest,data); use(dest);}"), ["constant_string_copy_exceeds"])

    def test_rand_chosen_else_arm(self):
        self.assertEqual(must(H + "static int coin(void){return rand()%2;}\nvoid f(FILE *fp){int a[10]={0}; int d=get(fp);"
                              " if(coin()){if(d>=0&&d<10){a[d]=1; use(a[0]);}} else {if(d>=0){a[d]=2; use(a[0]);}}}"),
                         ["input_index_write_exceeds"])

    def test_through_caller_argument(self):
        self.assertEqual(must(H + "static void sink(int d){int a[10]={0}; if(d>=0){a[d]=1; use(a[2]);}}\nvoid f(FILE *fp){sink(get(fp));}"),
                         ["input_index_write_exceeds"])


@unittest.skipUnless(typed_index.TOOL.is_file(), "build/typed-index not built")
class CorrectCode(unittest.TestCase):
    def assertClean(self, source):
        self.assertEqual(must(source), [], source)

    def test_both_bounds(self):
        src = H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d>=0&&d<10){a[d]=1; use(a[0]);}}"
        self.assertClean(src)
        self.assertEqual(sanitized(src), ["input_index_write_exceeds", "input_index_write_precedes"])

    def test_early_returns(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d>9) return; if(d<0) return; a[d]=1; use(a[0]);}")

    def test_unsigned_check(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; unsigned u=(unsigned)get(fp); if(u<10u){a[u]=1; use(a[0]);}}")

    def test_clamped(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d>=10) d=9; if(d<0) d=0; a[d]=1; use(a[0]);}")

    def test_clamp_helper(self):
        self.assertClean(H + "static int clamp(int x){if(x<0) return 0; if(x>9) return 9; return x;}\n"
                         "void f(FILE *fp){int a[10]={0}; a[clamp(get(fp))]=1; use(a[0]);}")

    def test_remainder_and_mask(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d<0) return; a[d%10]=1; use(a[0]);}")
        self.assertClean(H + "void f(FILE *fp){int a[8]={0}; int d=get(fp); a[d&7]=1; use(a[0]);}")

    def test_compared_with_variable(self):
        self.assertClean(H + "void f(FILE *fp, int n){int a[10]={0}; int d=get(fp); if(n>10) return; if(d>=0&&d<n){a[d]=1; use(a[0]);}}")

    def test_unknown_object(self):
        self.assertClean(H + "void f(FILE *fp, int *p){int d=get(fp); if(d>=0){p[d]=1;}}")
        self.assertClean(H + "void f(FILE *fp, int c){int a[10], b[100]; int *p = c ? a : b; int d=get(fp); if(d>=0&&d<100){p[d]=1; use(p[0]);}}")

    def test_constant_loop(self):
        self.assertClean(H + "void f(void){int a[10]; int i; for(i=0;i<10;i++) a[i]=i; use(a[3]);}")

    def test_arithmetic_cycle_not_cut(self):
        # after four divisions by 4 the index is 0; a cut of this (arithmetic) cycle would claim d/4 up to 25
        self.assertClean(H + "void f(FILE *fp){int a[2]={0}; int d=get(fp); int k; if(d<0||d>100) return; for(k=0;k<4;k++) d=d/4; a[d]=1; use(a[0]);}")

    def test_copy_cycle_with_guarded_update(self):
        src = H + ("void f(FILE *fp){int a[10]={0}; int d=5; int k; for(k=0;k<1;k++){char s[64]; if(fgets(s,64,fp)){int t=atoi(s);"
                   " if(t>=0&&t<10) d=t;}} a[d]=1; use(a[1]);}")
        self.assertClean(src)

    def test_row_of_two_dimensional_array(self):
        # m[1][d] with d < 8 stays inside the 48-byte object (it crosses a row, which this kind does not claim)
        self.assertClean(H + "void f(FILE *fp){int m[3][4]={{0}}; int d=get(fp); if(d>=0&&d<8){m[1][d]=1; use(m[0][0]);}}")

    def test_advanced_base_pointer(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int *p=a+5; int d=get(fp); if(d>=-5&&d<5){p[d]=1; use(a[0]);}}")

    def test_wider_access_inside(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d>=0&&d<=8){*(long long *)&a[d]=1; use(a[0]);}}")

    def test_unaligned_offset_inside(self):
        self.assertClean(H + "struct T{short h; char c[4]; int a[10];} __attribute__((packed));\n"
                         "void f(FILE *fp){struct T t={0}; int d=get(fp); if(d>=0&&d<10){t.a[d]=1; use(t.h);}}")

    # certain reachability: a test the analysis does not model, on the way from the input to the access
    def test_split_guards(self):
        self.assertClean(H + "void f(FILE *fp, int c){int a[10]={0}; int d=get(fp); if(c){if(d<0||d>9) return;} else {if(d<0||d>9) return;} a[d]=1; use(a[0]);}")

    def test_derived_test(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); if(d+1>10||d<0) return; a[d]=1; use(a[0]);}")

    def test_validator(self):
        self.assertClean(H + "static int ok(int x){return x>=0&&x<10;}\nvoid f(FILE *fp){int a[10]={0}; int d=get(fp); if(!ok(d)) return; a[d]=1; use(a[0]);}")

    def test_validator_that_exits(self):
        self.assertClean(H + "static void need(int x){if(x<0||x>9) exit(1);}\nvoid f(FILE *fp){int a[10]={0}; int d=get(fp); need(d); a[d]=1; use(a[0]);}")

    def test_correlated_flag(self):
        self.assertClean(H + "void f(FILE *fp, int c){int a[10]={0}; int d=5; if(c) d=get(fp); if(!c){a[d]=1; use(a[0]);}}")

    def test_overwritten_on_the_way(self):
        self.assertClean(H + "void f(FILE *fp, int c){int a[10]={0}; int d=get(fp); if(c) d=3; if(d>=0){a[d]=1; use(a[0]);}}")

    # the witness-directed walk
    def test_walk_overwritten_by_callee(self):
        self.assertClean(H + "static int g;\nstatic void reset(void){g=0;}\nvoid f(FILE *fp){int a[10]={0}; g=get(fp); reset(); if(g>=0){a[g]=1; use(a[0]);}}")

    def test_walk_flag_set_before_input(self):
        self.assertClean(H + "static int mode;\nvoid f(FILE *fp, int c){int a[10]={0}; mode=c; int d=get(fp); if(mode && d>=0){a[d]=1; use(a[0]);}}")

    def test_walk_two_transforms(self):
        self.assertClean(H + "void f(FILE *fp, int c){int a[200]={0}; int d=get(fp); if(d<0||d>99) return; int e = c ? d : d + 100; a[e]=1; use(a[0]);}")

    def test_constant_string_fits(self):
        self.assertClean("#include <string.h>\n#include <wchar.h>\nextern void use(void *);\n"
                         "void f(void){char d[9]; strcpy(d, \"AAAAAAAA\"); use(d); wchar_t w[9]; wcscpy(w, L\"AAAAAAAA\"); use(w);}")

    def test_walk_exit_in_a_later_iteration(self):
        self.assertClean(H + "void f(FILE *fp){int a[10]={0}; int d=get(fp); int k; for(k=0;k<3;k++){ if(k==2 && (d<0||d>9)) exit(1); } a[d]=1; use(a[0]);}")

    def test_walk_cell_written_through_escaped_address(self):
        self.assertClean(H + "static int *gp;\nstatic void clobber(void){*gp=0;}\nvoid f(FILE *fp){int a[10]={0}; int d; gp=&d; d=get(fp); clobber(); a[d]=1; use(a[0]);}")

    def test_fixed_string(self):
        self.assertClean(H + "void f(void){int a[10]={0}; int d=atoi(\"12\"); if(d>=0) {a[d%10]=1;} use(a[0]);}")


if __name__ == "__main__":
    unittest.main()
