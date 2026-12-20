from pathlib import Path
import tempfile
import unittest

from call_extents_joins import TOOL, check, facts


def run(source):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/"a.c").write_text(source)
        row=check(["a.c"],[],tmp,combined_counts=True)
        if row["status"]!="checked": raise AssertionError(row)
        return [c for s in row["calls"] for c in s["contexts"]]


def over(contexts):
    return any(c["exceeds"] or c.get("joined_exceeds") for c in contexts)


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class JoinedOriginTests(unittest.TestCase):
    H='#include <string.h>\n#include <stdio.h>\n#include <stdlib.h>\nextern int flag;\n'

    def test_unset_branch_is_ignored_but_recorded(self):
        calls=run(self.H+'void f(void){char small[4];char *d;if(flag){d=small;}memcpy(d,"abcdefg",8);}')
        self.assertTrue(over(calls))
        self.assertTrue(calls[0]["destination_origin"]["null_or_undef_origin_ignored"])

    def test_largest_joined_capacity_bounds_the_write(self):
        calls=run(self.H+'void f(void){char small[4],large[16];char *d;if(flag)d=small;else d=large;memcpy(d,"abcdefg",8);}')
        self.assertEqual(calls[0]["allocation_remaining"],16)
        self.assertFalse(over(calls))

    def test_one_unresolved_origin_abstains(self):
        calls=run(self.H+'char *other(void);void f(void){char small[4];char *d=small;if(flag)d=other();memcpy(d,"abcdefg",8);}')
        self.assertIsNone(calls[0]["allocation_remaining"])
        self.assertFalse(over(calls))

    def test_returned_parameter_and_heap_but_not_dead_stack(self):
        calls=run(self.H+'static char *same(char *p){p[0]=0;return p;}\n'
                  'void f(void){char small[4];char *d=same(small);memcpy(d,"abcdefg",8);}')
        self.assertTrue(over(calls))
        calls=run(self.H+'static char *make(void){char *p=malloc(4);return p;}\n'
                  'void f(void){char *d=make();if(d)memcpy(d,"abcdefg",8);}')
        self.assertTrue(over(calls))
        calls=run(self.H+'static char *dead(void){char local[4];char *p=local;return p;}\n'
                  'void f(void){char *d=dead();memcpy(d,"abcdefg",8);}')
        self.assertFalse(over(calls))

    def test_four_frames_and_snprintf_length(self):
        calls=run(self.H+'static void w(char*d){memcpy(d,"abcdefg",8);}\nstatic void c1(char*d){w(d);}\n'
                  'static void c2(char*d){c1(d);}\nstatic void c3(char*d){c2(d);}\n'
                  'void ok(void){char d[8];c3(d);}\nvoid bad(void){char d[4];c3(d);}')
        deep=[c for c in calls if len(c["callers"])==4]
        self.assertEqual(sorted((c["allocation_remaining"],c["exceeds"]) for c in deep),[(4,True),(8,False)])
        calls=run(self.H+'void f(void){char small[4];char *d;if(flag){d=small;}snprintf(d,8,"%s","abcdefg");}')
        self.assertTrue(over(calls))
        calls=run(self.H+'void f(void){char small[4];char *d;if(flag){d=small;}snprintf(d,4,"%s","abcdefg");}')
        self.assertFalse(over(calls))

    def test_pointer_before_object_and_source_overread(self):
        calls=run(self.H+'void f(void){char b[16];char *d=b-8;memcpy(d,"abc",4);}')
        self.assertEqual(calls[0]["write_before_start"],8)
        calls=run(self.H+'void f(void){char b[16],o[16];char *s=b-8;memcpy(o,s,4);}')
        self.assertEqual(calls[0]["read_before_start"],8)
        self.assertIsNone(calls[0]["write_before_start"])
        calls=run(self.H+'void f(void){char b[16];char *d=b-8;d+=8;memcpy(d,"abc",4);}')
        self.assertIsNone(calls[0]["write_before_start"])
        self.assertFalse(over(calls))
        calls=run(self.H+'void f(void){char small[4],o[16];memcpy(o,small,8);}')
        self.assertTrue(calls[0]["read_exceeds"])
        self.assertFalse(over(calls))
        calls=run(self.H+'void f(void){char src[8],o[16];memcpy(o,src,8);}')
        self.assertFalse(calls[0]["read_exceeds"])

    def test_counted_loops_require_a_fixed_trip_count_and_every_iteration(self):
        def loops(body):
            with tempfile.TemporaryDirectory() as tmp:
                (Path(tmp)/"a.c").write_text(self.H+body)
                row=check(["a.c"],[],tmp,loops=True)
                if row["status"]!="checked": raise AssertionError(row)
                return row["loops"]
        flag=lambda rows,kind:any(c[kind] for r in rows for c in r["contexts"])
        rows=loops('void f(void){int d[4];for(int i=0;i<8;i++)d[i]=i;}')
        self.assertTrue(flag(rows,"exceeds"))
        self.assertEqual([(r["access"],r["iterations"],r["high"]) for r in rows],[("store",8,32)])
        self.assertFalse(flag(loops('void f(void){int d[8];for(int i=0;i<8;i++)d[i]=i;}'),"exceeds"))
        self.assertFalse(flag(loops('void f(int n){int d[4];for(int i=0;i<n;i++)d[i]=i;}'),"exceeds"))
        self.assertFalse(flag(loops('void f(void){int d[4];for(int i=0;i<8;i++){if(flag)break;d[i]=i;}}'),"exceeds"))
        self.assertFalse(flag(loops('void f(void){int d[4];for(int i=0;i<8;i++){if(i<4)d[i]=i;}}'),"exceeds"))
        rows=loops('void f(void){char b[16];char *p=b-8;for(int i=0;i<4;i++)p[i]=0;}')
        self.assertTrue(flag(rows,"before_start"))
        rows=loops('void f(void){char s[4],d[16];for(int i=0;i<8;i++)d[i]=s[i];}')
        self.assertEqual(sorted((r["access"],any(c["exceeds"] for c in r["contexts"])) for r in rows),[("load",True),("store",False)])
        rows=loops('static void fill(int *d){for(int i=0;i<8;i++)d[i]=i;}\nvoid a(void){int d[4];fill(d);}\nvoid b(void){int d[8];fill(d);}')
        self.assertEqual(sorted((c.get("allocation_remaining"),c["exceeds"]) for r in rows for c in r["contexts"] if c["callers"]),
                         [(16,True),(32,False)])


def full(source,suffix=".c",**options):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/("a"+suffix)).write_text(source)
        options.setdefault("combined_counts",True)
        row=check(["a"+suffix],[],tmp,with_sites=True,**options)
        if row["status"] not in ("checked","no_ast_candidate"): raise AssertionError(row)
        return row


def contexts(source,suffix=".c"):
    return [c for s in full(source,suffix)["calls"] for c in s["contexts"]]


def loops(source,suffix=".c"):
    return full(source,suffix,loops=True)["loops"]


def flag(rows,kind):
    return any(c[kind] for r in rows for c in r["contexts"])


def called(rows):
    """Contexts bound to a caller frame."""
    return [c for c in rows if c["callers"]]


H='#include <string.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <wchar.h>\nextern int flag;\nstatic const char T[64]="x";\n'


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class InteriorBaseTests(unittest.TestCase):
    """Loop before_start is measured from the start of the object, not from the SCEV base."""

    def test_backward_fill_from_an_end_pointer_stays_inside(self):
        rows=loops(H+'static void r(char *e){for(int i=1;i<=4;i++)e[-i]=0;}\nvoid u(void){char b[16];r(b+8);}')
        self.assertFalse(flag(rows,"before_start"))
        self.assertEqual([c["allocation_offset"] for r in rows for c in r["contexts"] if c["callers"]],[8])
        rows=loops(H+'static void r(char *e){for(int i=1;i<=12;i++)e[-i]=0;}\nvoid u(void){char b[16];r(b+8);}')
        self.assertTrue(flag(rows,"before_start"))

    def test_joined_bases_flag_only_when_every_origin_is_left(self):
        self.assertFalse(flag(loops(H+'void f(int k){char a[16],b[32];char *e=k?a+8:b+8;for(int i=1;i<=4;i++)e[-i]=0;}'),"before_start"))
        # One origin (a+8) still holds e[-4]: the largest offset decides.
        self.assertFalse(flag(loops(H+'void f(int k){char a[16],b[32];char *e=k?a+8:b+2;for(int i=1;i<=4;i++)e[-i]=0;}'),"before_start"))
        self.assertTrue(flag(loops(H+'void f(int k){char a[16],b[32];char *e=k?a+8:b+2;for(int i=1;i<=12;i++)e[-i]=0;}'),"before_start"))

    def test_returned_end_pointer_and_plain_underflow(self):
        rows=loops(H+'static char *end(char *b){return b+16;}\nvoid f(void){char l[16];char *e=end(l);for(int i=0;i<3;i++)*--e=0;}')
        self.assertFalse(flag(rows,"before_start"))
        rows=loops(H+'static void under(char *p){for(int i=1;i<=3;i++)p[-i]=0;}\nvoid u(void){char a[8];under(a+2);}')
        self.assertTrue(flag(rows,"before_start"))

    def test_call_site_rows_do_not_carry_the_helper_key(self):
        rows=contexts(H+'void f(void){char b[16];char *d=b+4;memcpy(d,T,8);}')
        self.assertEqual(rows[0]["allocation_remaining"],12)
        self.assertNotIn("allocation_offset",rows[0]["destination_origin"])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class ReturningCallTests(unittest.TestCase):
    """A caller frame is used only if every call before the site is proven to return."""
    FILL='static void fill(char *d,size_t cap){%s memcpy(d,T,64);}\nvoid u(void){char s[16];fill(s,sizeof s);}'

    def test_plain_callee_keeps_its_caller_context(self):
        rows=contexts(H+self.FILL%"")
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in called(rows)],[(16,True)])

    def test_guard_that_may_not_return_drops_the_caller_context(self):
        guards=('static void fatal(const char *m){fputs(m,stderr);exit(1);}\n','if(cap<64)fatal("small");'),\
               ('extern void check_cap(size_t,size_t);\n','check_cap(cap,64);'),\
               ('static void check(size_t cap){if(cap<64)exit(1);}\n','check(cap);'),\
               ('static void check(size_t cap){if(cap<64)for(;;);}\n','check(cap);'),\
               ('static void check(size_t cap){while(cap<64)cap=cap*flag;}\n','check(cap);'),\
               ('extern void (*hook)(size_t);\n','hook(cap);'),\
               ('#include <setjmp.h>\nextern jmp_buf env;\nstatic void bail(void){longjmp(env,1);}\n','if(cap<64)bail();'),\
               ('static int cmp(const void *a,const void *b){exit(1);}\n','qsort(d,1,1,cmp);')
        for helper,guard in guards:
            with self.subTest(guard=guard,helper=helper):
                rows=contexts(H+helper+self.FILL%guard)
                self.assertEqual(called(rows),[])
                self.assertFalse(over(rows))

    def test_throwing_guard_drops_the_caller_context(self):
        rows=contexts('#include <cstring>\n#include <stdexcept>\nstatic const char T[64]="x";\n'
                      'static void need(std::size_t cap,std::size_t n){if(cap<n)throw std::length_error("small");}\n'
                      'static void fill(char *d,std::size_t cap){need(cap,64);std::memcpy(d,T,64);}\n'
                      'void u(){char s[16];fill(s,sizeof s);}',".cpp")
        self.assertEqual(called(rows),[])
        self.assertFalse(over(rows))

    def test_calls_known_to_return_keep_the_caller_context(self):
        kept=('','char t[64];memset(t,65,64);puts(t);if(strlen(t)>3)putchar(10);'),\
             ('','wchar_t w[8];wmemset(w,L\'A\',7);w[7]=0;'),\
             ('static void note(size_t n){if(n>100)puts("big");}\n','note(cap);'),\
             ('static void zero(char *p){for(int i=0;i<8;i++)p[i]=0;}\n','zero(d);')
        for helper,body in kept:
            with self.subTest(body=body):
                rows=contexts(H+helper+self.FILL%body)
                self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in called(rows)],[(16,True)])

    def test_guard_after_the_write_does_not_protect_it(self):
        rows=contexts(H+'static void die(void){exit(2);}\n'
                      'static void put(char *d,size_t cap){memcpy(d,T,64);if(cap<64)die();}\nvoid u(void){char s[16];put(s,sizeof s);}')
        self.assertTrue(any(c["exceeds"] for c in called(rows)))

    def test_outer_frames_need_a_returning_prefix_too(self):
        deep='static void w(char *d){memcpy(d,T,8);}\nstatic void mid(char *d,size_t n){%s w(d);}\nvoid u(void){char s[4];mid(s,sizeof s);}'
        rows=contexts(H+deep%"")
        self.assertEqual(sorted(len(c["callers"]) for c in rows),[0,1,2])
        self.assertTrue(over(rows))
        rows=contexts(H+'static void fatal(void){exit(1);}\n'+deep%"if(n<8)fatal();")
        self.assertEqual(sorted(len(c["callers"]) for c in rows),[0,1])
        self.assertFalse(over(rows))

    def test_call_after_a_never_returning_call_is_no_caller(self):
        row=full(H+'static void fill(char *d){memcpy(d,T,64);}\nstatic void die(void){exit(2);}\n'
                 'void u(void){char s[16];die();fill(s);}')
        self.assertEqual(called([c for s in row["calls"] for c in s["contexts"]]),[])
        self.assertEqual(facts(row),[])
        row=full(H+'static void fill(char *d){memcpy(d,T,64);}\nvoid u(void){char s[16];fill(s);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_loop_header_frames_use_the_same_rule(self):
        zero='static void zero(char *d,size_t cap){%s for(int i=0;i<64;i++)d[i]=0;}\nvoid u(void){char s[16];zero(s,sizeof s);}'
        self.assertTrue(flag(loops(H+zero%""),"exceeds"))
        self.assertFalse(flag(loops(H+'static void fatal(const char *m){fputs(m,stderr);exit(1);}\n'+zero%'if(cap<64)fatal("small");'),"exceeds"))


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class CountedLoopTests(unittest.TestCase):
    def test_a_call_that_may_leave_the_loop_voids_the_trip_count(self):
        die='static void die(void){exit(1);}\n'
        for body in ('if(i>=16)die();d[i]=0;','d[i]=0;if(i+1>=16)die();','check_index(i,16);d[i]=0;','hook();d[i]=0;'):
            with self.subTest(body=body):
                rows=loops(H+die+'extern void check_index(int,int);extern void (*hook)(void);\n'
                           'void f(void){char d[16];for(int i=0;i<64;i++){%s}}'%body)
                self.assertFalse(flag(rows,"exceeds"))
        rows=loops('#include <cstddef>\n#include <stdexcept>\nstatic void need(std::size_t cap,std::size_t n){if(cap<n)throw std::length_error("s");}\n'
                   'void f(){char d[16];for(int i=0;i<64;i++){need(sizeof d,i+1);d[i]=0;}}',".cpp")
        self.assertFalse(flag(rows,"exceeds"))

    def test_calls_known_to_return_keep_the_loop(self):
        for helper,body in (('','puts("x");d[i]=0;'),('','memset(o,0,4);d[i]=0;'),
                            ('static void note(int i){if(i>100)puts("big");}\n','note(i);d[i]=0;')):
            with self.subTest(body=body):
                rows=loops(H+helper+'void f(void){char d[16],o[4];for(int i=0;i<64;i++){%s}}'%body)
                self.assertTrue(flag(rows,"exceeds"))

    def test_nested_loops_must_be_bounded(self):
        body='void f(void){char d[16],o[4];for(int i=0;i<64;i++){%s d[i]=0;}}'
        self.assertFalse(flag(loops(H+body%'if(i>=16)for(;;){}'),"exceeds"))
        self.assertFalse(flag(loops(H+body%'while(flag){}'),"exceeds"))
        self.assertTrue(flag(loops(H+body%'for(int j=0;j<4;j++)o[j]=0;'),"exceeds"))

    def test_legacy_modes_and_the_combined_report_agree(self):
        import json,subprocess
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp)/"a.c").write_text(H+'void f(void){char d[8];size_t n=sizeof d;if(n>=32)memset(d,0,32);memcpy(d,T,16);for(int i=0;i<16;i++)d[i]=0;}')
            run=lambda *cmd:subprocess.run(cmd,cwd=tmp,check=True,capture_output=True).stdout
            run("clang-10","-O0","-Xclang","-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c","a.c","-o","a.bc")
            run("opt-10","-mem2reg","a.bc","-o","s.bc")
            sites=json.loads(run(str(TOOL),"s.bc")); counted=json.loads(run(str(TOOL),"--loop-accesses","s.bc"))
            report=json.loads(run(str(TOOL),"--report","s.bc"))
        self.assertEqual((report["sites"],report["loops"]),(sites,counted))
        self.assertEqual([s["api"] for s in sites],["memcpy"])
        self.assertEqual(len(counted),1)
        self.assertEqual([(Path(f).name,line,name,length,alive) for f,line,_,name,length,alive in report["dead_calls"]],[("a.c",7,"memset",32,False)])

    def test_direct_exits_are_real_loop_exits(self):
        rows=loops(H+'void f(void){char d[16];for(int i=0;i<64;i++){if(i>=16)abort();d[i]=0;}}')
        self.assertFalse(flag(rows,"exceeds"))

    def test_access_before_the_exit_test_runs_once_more(self):
        rows=loops(H+'void f(void){char b[10];int i=0;do{b[i]=0;i++;}while(i<=10);}')
        self.assertEqual([(r["iterations"],r["high"],r["final_pass"]) for r in rows],[(11,11,True)])
        self.assertTrue(flag(rows,"exceeds"))
        rows=loops(H+'void f(void){char b[10];int i=0;do{b[i]=0;i++;}while(i<10);}')
        self.assertEqual([(r["iterations"],r["high"]) for r in rows],[(10,10)])
        self.assertFalse(flag(rows,"exceeds"))
        # An access in the loop condition also runs in the pass that leaves.
        self.assertTrue(flag(loops(H+'void f(void){char b[10];int i;for(i=0;b[i]=0,i<10;i++);}'),"exceeds"))
        self.assertFalse(flag(loops(H+'void f(void){char b[11];int i;for(i=0;b[i]=0,i<10;i++);}'),"exceeds"))

    def test_a_body_access_is_not_extended_past_the_header_exit(self):
        rows=loops(H+'void f(void){char b[10];for(int i=0;i<10;i++)b[i]=0;}')
        self.assertEqual([(r["iterations"],r["final_pass"]) for r in rows],[(10,False)])
        self.assertFalse(flag(rows,"exceeds"))
        # A second exit after the access: the block does not dominate the header exit.
        rows=loops(H+'void f(void){char a[8];for(int i=0;i<8;i++){a[i]=1;if(flag)break;}}')
        self.assertFalse(flag(rows,"exceeds"))


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class ConstantBranchTests(unittest.TestCase):
    S='static const unsigned char S[64]={1};\n'

    def test_loop_in_an_arm_that_folds_away_is_not_reported(self):
        tag='void f(void){unsigned char tag[20];unsigned n=sizeof tag;if(n>=32){for(int i=0;i<32;i++)tag[i]=S[i];}else{for(unsigned i=0;i<n;i++)tag[i]=S[i];}}'
        self.assertFalse(flag(loops(H+self.S+tag),"exceeds"))
        # Through a widening cast, and a dead switch case.
        self.assertFalse(flag(loops(H+self.S+'void f(void){unsigned char tag[20];unsigned n=sizeof tag;if(n>=sizeof S){for(int i=0;i<32;i++)tag[i]=S[i];}}'),"exceeds"))
        self.assertFalse(flag(loops(H+self.S+'void f(void){unsigned char tag[20];int m=2;switch(m){case 1:for(int i=0;i<32;i++)tag[i]=S[i];break;default:break;}}'),"exceeds"))

    def test_live_and_unknown_arms_stay_reported(self):
        self.assertTrue(flag(loops(H+self.S+'void f(void){unsigned char tag[20];unsigned n=sizeof tag;if(n<32){for(int i=0;i<32;i++)tag[i]=S[i];}}'),"exceeds"))
        self.assertTrue(flag(loops(H+self.S+'void f(unsigned n){unsigned char tag[20];if(n>=32){for(int i=0;i<32;i++)tag[i]=S[i];}}'),"exceeds"))
        self.assertTrue(flag(loops(H+self.S+'void f(void){unsigned char tag[20];int m=1;switch(m){case 1:for(int i=0;i<32;i++)tag[i]=S[i];break;default:break;}}'),"exceeds"))

    def test_call_site_in_a_folded_arm_is_dropped_with_its_ast_status(self):
        row=full(H+self.S+'int f(void){unsigned char tag[20];size_t n=sizeof tag;if(n>=32)memcpy(tag,S,32);else memcpy(tag,S,n);return tag[0];}')
        self.assertEqual([s["status"] for s in row["calls"]].count("unreachable_site"),1)
        self.assertEqual(sorted((s["status"],bool(s.get("ir_unreachable"))) for s in row["sites"])[0],("exceeds_capacity",True))
        self.assertEqual(facts(row),[])
        # The same call under a condition the IR cannot fold stays a claim.
        row=full(H+self.S+'int f(size_t n){unsigned char tag[20];if(n>=32)memcpy(tag,S,32);else memcpy(tag,S,n);return tag[0];}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})
        # An API the IR tool does not model is covered through the dead call positions.
        row=full(H+'int f(void){char d[8];size_t n=sizeof d;if(n>=32)memset(d,0,32);return d[0];}')
        self.assertEqual(facts(row),[])
        row=full(H+'int f(size_t n){char d[8];if(n>=32)memset(d,0,32);return d[0];}')
        self.assertEqual([f["kind"] for f in facts(row)],["ast_exceeds_capacity"])

    def test_calls_of_one_macro_expansion_are_told_apart_by_length(self):
        macro='#define PUT(d,n) do{if((n)>=16)memcpy((d),T,16);else memcpy((d),T,4);}while(0)\n'
        row=full(H+macro+'int f(void){char d[8];size_t n=sizeof d;PUT(d,n);return d[0];}')
        self.assertEqual(sorted((s["status"],bool(s.get("ir_unreachable"))) for s in row["sites"]),[("exceeds_capacity",True),("fits_capacity",False)])
        self.assertEqual(facts(row),[])
        # The other arm is the dead one: the overflowing transfer runs.
        row=full(H+macro+'int f(void){char d[8];size_t n=2*sizeof d;PUT(d,n);return d[0];}')
        self.assertEqual(sorted((s["status"],bool(s.get("ir_unreachable"))) for s in row["sites"]),[("exceeds_capacity",False),("fits_capacity",True)])
        self.assertEqual([f["kind"] for f in facts(row)],["ast_exceeds_capacity"])
        # Same length in both arms: nothing tells them apart, so nothing is dropped.
        same='#define PUT(d,n) do{if((n)>=16)memcpy((d),T,16);else memcpy((d),T+1,16);}while(0)\n'
        row=full(H+same+'int f(void){char d[8];size_t n=sizeof d;PUT(d,n);return d[0];}')
        self.assertEqual([bool(s.get("ir_unreachable")) for s in row["sites"]],[False,False])

    def test_call_in_a_folded_arm_donates_no_caller_frame(self):
        row=full(H+'static void whole(char *d){memcpy(d,T,64);}\nvoid u(void){char s[8];size_t cap=sizeof s;if(cap>=64)whole(s);}')
        self.assertEqual(called([c for s in row["calls"] for c in s["contexts"]]),[])
        self.assertEqual(facts(row),[])
        row=full(H+'static void whole(char *d){memcpy(d,T,64);}\nvoid u(size_t cap){char s[8];if(cap>=64)whole(s);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    B='struct buf{char data[8];size_t cap;};\nstatic size_t capof(void){return 8;}\n'
    COPY='if(b.cap>=32)memcpy(b.data,T,32);return b.data[0];}'

    def test_capacity_read_back_from_a_field_folds(self):
        row=full(H+self.B+'int f(void){struct buf b;b.cap=sizeof b.data;'+self.COPY)
        self.assertEqual(facts(row),[])
        self.assertEqual([bool(s.get("ir_unreachable")) for s in row["sites"]],[True])
        # A store to other bytes of the object, or to another local, is passed.
        self.assertEqual(facts(full(H+self.B+'int f(void){struct buf b;char o[4];b.cap=sizeof b.data;b.data[0]=0;o[0]=1;'+self.COPY)),[])
        # The stored capacity is large enough for the guard: the transfer runs.
        self.assertEqual({f["tier"] for f in facts(full(H+self.B+'int f(void){struct buf b;b.cap=4*sizeof b.data;'+self.COPY))},{"must"})

    def test_field_that_may_have_changed_does_not_fold(self):
        for body in ('extern void touch(struct buf *);\nint f(void){struct buf b;b.cap=sizeof b.data;touch(&b);'+self.COPY,
                     # A store through a pointer that may hold the field's address, and one to
                     # some bytes of the field. (A pointer that cannot hold it, `size_t *p` of
                     # the caller while b's address never leaves f, no longer blocks the fold:
                     # tests/test_extent_memory.py, StoredGuardTests.)
                     'int f(size_t **q){struct buf b;b.cap=sizeof b.data;*q=&b.cap;**q=64;'+self.COPY,
                     'int f(void){struct buf b;b.cap=sizeof b.data;((unsigned char *)&b.cap)[1]=1;'+self.COPY,
                     # The store is on one path only.
                     'int f(void){struct buf b;b.cap=sizeof b.data;if(flag)b.cap=64;'+self.COPY,
                     'int f(struct buf *q){struct buf b=*q;'+self.COPY,
                     'int f(void){struct buf b;volatile size_t *v=&b.cap;*v=sizeof b.data;'+self.COPY):
            with self.subTest(body=body): self.assertEqual({f["tier"] for f in facts(full(H+self.B+body))},{"must"})

    def test_capacity_returned_by_a_helper_folds_only_when_it_is_one_constant(self):
        use='int f(void){char small[8];if(%s>=32)memcpy(small,T,32);return small[0];}'
        self.assertEqual(facts(full(H+self.B+use%'capof()')),[])
        self.assertEqual(facts(full(H+self.B+'static size_t twice(void){return capof()*2;}\n'+use%'twice()')),[])
        # Stage "memory": a helper's parameters are bound to the call, so a
        # capacity handed through one folds as well (it stayed a claim before).
        self.assertEqual(facts(full(H+self.B+'static size_t same(size_t k){return k;}\n'+use%'same(8)')),[])
        for helper,call in (('static size_t pick(int k){if(k)return 8;return 64;}\n','pick(flag)'),
                            ('static size_t same(size_t k){return k;}\n','same(64)'),
                            ('static size_t same(size_t k){return k;}\n','same(flag)'),
                            ('extern size_t far(void);\n','far()'),
                            ('__attribute__((weak)) size_t soft(void){return 8;}\n','soft()'),
                            ('static size_t big(void){return 64;}\n','big()')):
            with self.subTest(call=call): self.assertEqual({f["tier"] for f in facts(full(H+helper+use%call))},{"must"})


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class LengthGuardTests(unittest.TestCase):
    """A dominating strlen test that no resolved literal origin passes."""

    def test_guard_excluding_every_literal_origin_voids_the_context(self):
        for body in ('const char *s="root";if(strlen(s)>=32)memcpy(o,s,32);else strcpy(o,s);',
                     'const char *s="root";if(strlen(s)<32)strcpy(o,s);else memcpy(o,s,32);',
                     'const char *s=flag?"0":"wheel";if(strlen(s)>=32)memcpy(o,s,32);else strcpy(o,s);',
                     'const char *s="root";if(32<=strlen(s))memcpy(o,s,32);',
                     'const char *s="root";if(strlen(s+1)>=4)memcpy(o,s,32);'):
            with self.subTest(body=body):
                rows=contexts(H+'void f(char *o){%s}'%body)
                self.assertFalse(rows[0]["read_exceeds"])
                self.assertTrue(rows[0]["source_length_guard_excludes_origins"])

    def test_other_guards_keep_the_over_read(self):
        for body in ('const char *s="root";memcpy(o,s,32);',
                     'const char *s="root";if(strlen(s)<32)memcpy(o,s,32);',
                     'const char *s="root";if(strlen(q)>=32)memcpy(o,s,32);',
                     'const char *s=flag?"0":"wheel";if(strlen(s)>=4)memcpy(o,s,32);',
                     'const char *s="root";if(strlen(s+1)>=3)memcpy(o,s,32);'):
            with self.subTest(body=body):
                rows=contexts(H+'void f(char *o,const char *q){%s}'%body)
                self.assertTrue(rows[0]["read_exceeds"])
                self.assertNotIn("source_length_guard_excludes_origins",rows[0])

    def test_guard_in_the_caller_frame(self):
        rows=contexts(H+'static void copy32(char *d,const char *s){memcpy(d,s,32);}\n'
                      'void f(char *o){const char *s="root";if(strlen(s)>=32)copy32(o,s);else strcpy(o,s);}')
        self.assertFalse(any(c["read_exceeds"] for c in rows))
        rows=contexts(H+'static void copy32(char *d,const char *s){memcpy(d,s,32);}\n'
                      'void f(char *o){const char *s="root";if(strlen(s)<32)copy32(o,s);}')
        self.assertTrue(any(c["read_exceeds"] for c in called(rows)))

    def test_destination_claims_of_the_voided_context_go_too(self):
        row=full(H+'void f(void){char d[8];const char *s="hi";if(strlen(s)>=32)memcpy(d,s,32);else strcpy(d,s);}')
        self.assertFalse(over([c for s in row["calls"] for c in s["contexts"]]))
        self.assertEqual(facts(row),[])
        row=full(H+'void f(void){char d[8];const char *s="hi";if(strlen(s)<32)memcpy(d,s,32);}')
        self.assertTrue(over([c for s in row["calls"] for c in s["contexts"]]))


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class OriginNoteTests(unittest.TestCase):
    def test_stack_object_returned_through_a_second_helper_is_dead(self):
        rows=contexts(H+'static char *id(char *x){return x;}\nstatic char *leak(void){char t[8];return id(t);}\n'
                      'void f(void){char *p=leak();memcpy(p,T,4);}')
        self.assertIsNone(rows[0]["allocation_remaining"])
        rows=contexts(H+'static char *id(char *x){return x;}\nstatic char *leak(void){char t[8];return id(id(t)+1);}\n'
                      'void f(void){char *p=leak();memcpy(p,T,4);}')
        self.assertIsNone(rows[0]["allocation_remaining"])
        # The caller's own object through the same two helpers is alive.
        rows=contexts(H+'static char *id(char *x){return x;}\nstatic char *pass(char *b){return id(b);}\n'
                      'void f(void){char s[4];char *p=pass(s);memcpy(p,T,8);}')
        self.assertEqual(rows[0]["allocation_remaining"],4)
        self.assertTrue(over(rows))
        # So is a caller frame's object reached from inside a followed return.
        rows=contexts(H+'static char *id(char *x){return x;}\nstatic void w(char *b){char *p=id(b);memcpy(p,T,8);}\n'
                      'void f(void){char s[4];w(s);}')
        self.assertEqual([c["allocation_remaining"] for c in called(rows)],[4])

    def test_ignored_null_origin_is_recorded_on_a_before_start_join(self):
        rows=contexts(H+'static char *pick(char *a){return flag?a-4:(char*)0;}\nvoid f(void){char b[16];memcpy(pick(b),T,4);}')
        self.assertEqual(rows[0]["write_before_start"],4)
        self.assertTrue(rows[0]["destination_origin"]["null_or_undef_origin_ignored"])


if __name__=="__main__":
    unittest.main()
