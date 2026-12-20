import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from engine import Analysis, sqrt_trunc_fact
from worklist import PhasedRootQueue
from export import export
from frontend import load, ROOT
from leesa import validate


class EngineTests(unittest.TestCase):
    engine = Analysis
    def run_case(self,body,extra="",rules=None,compile_flags=(),**limits):
        tmp=tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name); src=self.root/"fixture.c"
        src.write_text("extern int input(void); extern void observe(int);\n"+extra+
                       "\nvoid entry(int flag, int *ptr){\n"+body+"\n}")
        cfg=dict(entries=["entry"],sources=[dict(function="input",kind="return_value")],
                 sinks=[dict(function="observe",kind="argument",index=0)])
        if rules: cfg.update(rules)
        p=load([src],list(compile_flags)); validate(p,cfg)
        opts=dict(max_paths=64,max_depth=256,max_loop_unroll=2,max_recursion_depth=3,
                  max_states=4000,timeout=10,dot=False)
        opts.update(limits)
        self.a=self.engine(p,cfg,SimpleNamespace(**opts)); self.a.run()
        return len(self.a.hits)

    def test_direct_and_unrelated(self):
        self.assertEqual(self.run_case("int a=input(); observe(flag); observe(a);"),1)

    def test_formatted_payload_fields_are_not_format_taint_or_overflow(self):
        pre="extern int snprintf(char*,__SIZE_TYPE__,const char*,...);"
        body=('char d[32],a[2]={0},b[2]={0};a[0]=(char)input();'
              'snprintf(d,sizeof d,"%% %s%s",b,a);observe(0);')
        self.run_case(body,pre,dict(format_checks=True,immutable_formats=True,write_payload_checks=True))
        reads,=self.a.write_payload_reads.values()
        self.assertEqual([(i,k,bool(s)) for i,k,s in reads],[(3,True,False),(4,True,True)])
        self.assertFalse(self.a.format_events)
        self.assertFalse(self.a.hits)
        export(self.a,self.root)
        self.assertEqual(len(json.loads((self.root/"write_payload.json").read_bytes())[1]["sources"]),1)
        self.run_case(body,pre)
        self.assertFalse(self.a.write_payload_reads)

    def test_formatted_payload_excludes_prefix_only_parse_and_wrong_argument(self):
        pre=("extern int snprintf(char*,__SIZE_TYPE__,const char*,...);"
             "static char mutablefmt[]=\"%s\";")
        body=('char d[32],a[2]={0};a[0]=(char)input();'
              'snprintf(d,1,"%s",a);snprintf(d,0,"%s",a);'
              'snprintf(d,32,"%s:%d",a,3);snprintf(d,32,"%.0s",a);'
              'snprintf(d,32,mutablefmt,a);snprintf(d,32,"%s","fixed",a);observe(0);')
        self.run_case(body,pre,dict(write_payload_checks=True),compile_flags=["-fno-builtin"])
        self.assertEqual(len(self.a.write_payload_reads),1)
        self.assertFalse(next(iter(self.a.write_payload_reads.values()))[0][2])

    def test_write_payload_requires_a_terminated_literal_and_direct_library_call(self):
        pre=('extern int snprintf(char*,__SIZE_TYPE__,const char*,...);'
             'static const char bare[2]={37,115};static const char offset[]="x%s";')
        body=('char d[32],a[2]={0};a[0]=(char)input();snprintf(d,32,bare,a);'
              'snprintf(d,32,offset+1,a);observe(0);')
        self.run_case(body,pre,dict(write_payload_checks=True),compile_flags=["-fno-builtin"])
        self.assertEqual(len(self.a.write_payload_reads),1)
        self.assertTrue(next(iter(self.a.write_payload_reads.values()))[0][2])
        local='int snprintf(char*d,__SIZE_TYPE__ z,const char*f,...){return 0;}'
        self.run_case('char d[32],a[2]={0};a[0]=(char)input();snprintf(d,32,"%s",a);observe(0);',
                      local,dict(write_payload_checks=True),compile_flags=["-fno-builtin"])
        self.assertFalse(self.a.write_payload_reads)

    def test_switch_uses_the_bound_actual_with_original_edge_numbers(self):
        helper=("static void f(unsigned k,int x) { switch(k){case (unsigned)-1:observe(x);break;"
                "case 2:observe(x+1);break;default:observe(0);}}")
        body="int x=input();f(-1,x);f(3,x);"
        self.assertEqual(self.run_case(body,helper),8)
        self.assertEqual(self.run_case(body,helper,dict(switch_checks=True)),1)
        self.assertEqual(self.a.notes["switch_edges_pruned"],4)
        self.assertEqual(sorted(n["incoming_branch"]["successor"] for n in self.a.nodes if "incoming_branch" in n
                                and n["incoming_branch"]["condition"] is not None),[0,1])

    def test_switch_compiler_range_preserves_both_real_alternatives(self):
        body=("int x=input();switch((unsigned)flag & 1){case 0: case 1:observe(x);break;"
              "case 3:observe(x);break;default:observe(x);}")
        self.assertEqual(self.run_case(body,rules=dict(switch_checks=True)),2)
        self.assertEqual(self.a.notes["switch_edges_pruned"],2)

    def test_switch_unknown_selector_retains_default_and_all_cases(self):
        body="int x=input();switch(flag){case 0:observe(x);break;case 2:observe(x);break;default:observe(x);}"
        self.assertEqual(self.run_case(body,rules=dict(switch_checks=True)),3)
        self.assertEqual(self.a.notes["switch_edges_pruned"],0)

    def test_non_escaping_never_written_local_integer_is_known(self):
        pre="static int boundary=2147483647;"
        self.run_case("observe(boundary+1);input();",pre,dict(integer_constants=True))
        self.assertFalse(self.a.arithmetic_events)
        self.run_case("observe(boundary+1);input();",pre,dict(integer_constants=True,constant_global_reads=True))
        self.assertEqual([k for k,_ in self.a.arithmetic_events],["integer_overflow"])

    def test_not_a_constant_if_written_escaped_external_or_volatile(self):
        for pre in ("static int x=5; void update(void){x=4;}", "static int x=5; int *addr(void){return &x;}",
                    "int x=5;", "static volatile int x=5;", 'static int x=5; void asmfn(void){__asm__("nop");}'):
            self.run_case("if(x!=5)observe(input());",pre,dict(integer_constants=True,constant_global_reads=True))
            self.assertEqual(self.a.notes["constant_global_reads"],0,pre)

    def test_crt_requires_target_and_matching_format_operand(self):
        decl="extern int _vsnwprintf(unsigned short*,__SIZE_TYPE__,const unsigned short*,char*);"
        body=("unsigned short buf[8]={0},dst[8],lit[1]={0}; buf[0]=input(); "
              "_vsnwprintf(dst,8,lit,(char*)buf); _vsnwprintf(dst,8,buf,0); observe(0);")
        for flags,expected in (([],0),(["-target","x86_64-w64-windows-gnu"],1)):
            self.run_case(body,decl,dict(format_checks=True),compile_flags=flags)
            self.assertEqual(len(self.a.format_events),expected)

    def test_mingw_wrapper_requires_unchanged_arguments(self):
        pre="extern int __mingw_vsnprintf(char*,__SIZE_TYPE__,const char*,char*);"
        sig="int vsnprintf(char*d,__SIZE_TYPE__ n,const char*f,char*a)"
        body="char buf[8]={0},dst[8];buf[0]=input();vsnprintf(dst,8,buf,0);observe(0);"
        for fmt,expected in (("f",2),('"fixed"',0)):
            self.run_case(body,pre+sig+"{return __mingw_vsnprintf(d,n,"+fmt+",a);}",
                          dict(format_checks=True),compile_flags=["-target","x86_64-w64-windows-gnu","-fno-builtin"])
            # Transparent front-end and delegated libc site are distinct.
            self.assertEqual(len(self.a.format_events),expected)

    def test_directory_name_is_field_not_address_or_metadata(self):
        rules=dict(libc_models=True,sources=[dict(function="readdir",kind="dirent_name")])
        body=("extern DIR *stream; struct dirent *p=readdir(stream); "
              "observe(p->d_type);observe(p->d_ino);observe(p->d_name[0]); observe(p->d_name[1]); "
              "int saved=p->d_name[0];rewinddir(stream);observe(saved);observe(p->d_name[0]);")
        self.assertEqual(self.run_case(body,"#include <dirent.h>",rules),2)
        self.assertEqual(len(self.a.src),1)
        body='extern DIR *stream; struct dirent *p=readdir(stream); p->d_name[0]=0;observe(p->d_name[0]);'
        self.assertEqual(self.run_case(body,"#include <dirent.h>",rules),0)

    def test_directory_name_rejects_layout_lookalike(self):
        decl="struct __dirstream; struct dirent{char d_name[32];}; extern struct dirent *readdir(struct __dirstream*);"
        with self.assertRaisesRegex(ValueError,"verified libc"):
            self.run_case("observe(readdir(0)->d_name[0]);",decl,
                          dict(libc_models=True,sources=[dict(function="readdir",kind="dirent_name")]))

    def test_immutable_format_is_not_arbitrary_memory(self):
        body='char b[4]={0}, dest[12]; b[0]=input();sprintf(dest,"%s",b);sprintf(dest,b); observe(0);'
        decl="extern int sprintf(char*, const char*, ...);"
        rules=dict(libc_models=True,format_checks=True,immutable_formats=True)
        self.assertEqual(self.run_case(body,decl,rules),1)
        self.assertEqual(len(self.a.format_events),1)

    def test_format_operand_not_rendered_value_or_destination(self):
        decl="extern int snprintf(char *, __SIZE_TYPE__, const char *, ...);"
        body=('char buf[8]={0}, dst[32]; buf[0]=(char)input(); '
              'snprintf(dst,32,"%s",buf); snprintf(dst,32,buf,0); '
              'buf[0]=0; snprintf(dst,32,buf,0); observe(0);')
        self.run_case(body,decl,dict(format_checks=True,libc_models=True))
        self.assertEqual([(i,e) for _,_,i,e in self.a.format_events],[(2,"cell")])
        result=self.root/"out"
        export(self.a,result)
        events=json.loads((result/"format.json").read_text())
        self.assertEqual([(v["cwe"],v["source_node"]<v["sink_node"],v["evidence"]) for v in events],
                         [(134,True,"cell")])
        self.run_case(body,decl)
        self.assertFalse(self.a.format_events)

    def test_format_uncertain_index_separate_from_wildcard_and_local_lookalikes(self):
        decl="extern int dprintf(int,const char *,...);"
        body=('char fmt[8]={0}, other[8]={0}; fmt[flag]=(char)input(); '
              'dprintf(1,other); dprintf(1,fmt); dprintf(1,(const char*)ptr); observe(0);')
        self.run_case(body,decl,dict(format_checks=True,libc_models=True))
        self.assertEqual([(i,e) for _,_,i,e in self.a.format_events],[(1,"offset_unknown")])
        self.run_case(body,'int dprintf(int fd,const char *s,...){return 0;}',dict(format_checks=True))
        self.assertFalse(self.a.format_events)

    def test_empty_string_length_and_bounded_append(self):
        decl=("extern __SIZE_TYPE__ strlen(const char*); extern char *strncat(char*,const char*,__SIZE_TYPE__); "
              "extern int dprintf(int,const char*,...);")
        body=('char dst[8]={0},src[2]={0}; src[0]=(char)input(); '
              'char *end=dst+strlen(dst); strncat(end,src,0); dprintf(1,dst); '
              'strncat(end,src,1); dprintf(1,dst); observe(0);')
        self.run_case(body,decl,dict(format_checks=True,string_models=True,libc_models=True))
        self.assertEqual([(i,e) for _,_,i,e in self.a.format_events],[(1,"cell")])

    def test_wide_literal_copy_replaces_prior_first_cell_without_mutating_source(self):
        decl=("extern int *wcscpy(int*,const int*); extern int wprintf(const int*,...);")
        body=('int dst[20]={0},src[2]={0}; src[0]=input(); wcscpy(dst,src); wprintf(dst); '
              'wcscpy(dst,L"ok"); wprintf(dst); wprintf(src); observe(0);')
        self.run_case(body,decl,dict(format_checks=True,string_models=True,libc_models=True))
        self.assertEqual([(i,e) for _,_,i,e in self.a.format_events],[(0,"cell")]*2)

    def test_wide_head_requires_reaching_full_width_zero(self):
        decl=("extern __SIZE_TYPE__ wcslen(const int*); extern int wprintf(const int*,...); "
              "extern void alter(int*);")
        for init,known in (("a[0]=0;",True),("__builtin_memset(a,0,sizeof(a));",True),
                           ("*(char*)a=0;",False),("a[1]=0;",False),
                           ("a[0]=0; ((char*)a)[2]=1;",False),
                           ("a[0]=0; alter(a);",False),
                           ("if(flag) a[0]=0;",False)):
            with self.subTest(init=init):
                self.run_case("int a[8];"+init+" __SIZE_TYPE__ n=wcslen(a); a[n]=input(); wprintf(a); observe(0);",
                              decl,dict(format_checks=True,string_models=True,libc_models=True))
                calls=[ins for b in self.a.p["entry"]["blocks"] for ins in b["instructions"] if ins.get("callee")=="wcslen"]
                self.assertEqual([bool(ins.get("local_wide_zero")) for ins in calls],[known])
                self.assertEqual({e for _,_,_,e in self.a.format_events},{"cell" if known else "offset_unknown"})

    def test_wide_append_to_zero_not_partial_zero(self):
        decl="extern int *wcscat(int*,const int*); extern int wprintf(const int*,...);"
        for init,tier in (("a[0]=0;","cell"),("*(char*)a=0;","offset_unknown")):
            self.run_case("int a[8],b[2]; b[0]=input(); b[1]=0;"+init+" wcscat(a,b); wprintf(a); observe(0);",
                          decl,dict(format_checks=True,string_models=True,libc_models=True))
            self.assertEqual({e for _,_,_,e in self.a.format_events},{tier})

    def test_phase_scheduler_does_not_create_or_drop_paths(self):
        from collections import deque
        q=PhasedRootQueue(lambda distances:deque(),None)
        for i in range(12):
            q.append(dict(id=i,seen_source=i<8,stack=[dict(fn=str(i%3))]))
        popped=[q.pop() for _ in range(12)]
        self.assertEqual([s["seen_source"] for s in popped[:8]],[True,True,True,False]*2)
        self.assertEqual({s["id"] for s in popped},set(range(12)))
        self.assertEqual(len(q),0)
        body="int a=input(); if(flag) observe(a); else observe(a+1);"
        self.assertEqual(self.run_case(body,search="phasefair"),2)

    def test_deterministic_and_unknown_loop_budgets(self):
        fixed="int a=input(); for(int i=0;i<8;i++) observe(i); observe(a);"
        rules=dict(integer_constants=True)
        self.assertEqual(self.run_case(fixed,rules=rules,max_loop_unroll=1),0)
        self.assertIn("edge_visit_limit",self.a.cuts)
        self.assertEqual(self.run_case(fixed,rules=rules,max_loop_unroll=1,max_deterministic_unroll=12),1)
        self.assertFalse(self.a.cuts)
        self.run_case("while(input()) observe(1);",rules=rules,max_loop_unroll=1,max_deterministic_unroll=12)
        self.assertIn("edge_visit_limit",self.a.cuts)
        self.assertLessEqual(len(self.a.src),3)

    def test_lifetime_identity_across_calls_and_null(self):
        decl="void *malloc(unsigned long); void free(void *); static void release(void *p){free(p);}"
        self.run_case("void *a=malloc(8), *b=malloc(8); release(a); free(b); free(0); free(a);",
                      decl,dict(lifetime_checks=True,sources=[],sinks=[]))
        self.assertEqual([e[0] for e in self.a.lifetime_events],["double_release"])
        self.run_case("void *a=malloc(8); if(flag) free(a); if(!flag) free(a);",decl,
                      dict(lifetime_checks=True,sources=[],sinks=[]))
        self.assertFalse(self.a.lifetime_events)

    def test_unused_overflow_does_not_discard_independent_observation(self):
        self.assertEqual(self.run_case("int x=2147483647; volatile int z=x+1; observe(input());",
                                       rules=dict(integer_constants=True)),1)
        self.assertEqual([k for k,_ in self.a.arithmetic_events],["integer_overflow"])
        self.run_case("unsigned x=4294967295u; volatile unsigned z=x+1u;",
                      rules=dict(integer_constants=True,sources=[],sinks=[]))
        self.assertFalse(self.a.arithmetic_events)

    def test_callee_use_requires_same_released_actual_and_executed_access(self):
        cfg=dict(lifetime_checks=True,callee_lifetime_checks=True,sources=[],sinks=[])
        declarations=("void *malloc(unsigned long);void free(void*);"
                      "static int get(int *x,int *y,int enabled){if(enabled)return *y;return 0;}"
                      "static int late(int *p){free(p);return *p;}")
        self.run_case("int *a=malloc(8),*b=malloc(8);free(a);get(a,b,1);get(b,a,0);"
                      "get(b,a,1);late(b);",declarations,cfg)
        self.assertEqual([(e[-2],e[-1]) for e in self.a.callee_lifetime_events],[(1,"load")])
        a,release,call,access,_,_=self.a.callee_lifetime_events[0]
        self.assertTrue(a<release<call<access)
        self.assertEqual(self.a.nodes[access]["site"][0],"get")
        self.assertEqual(self.a.nodes[call]["site"][0],"entry")

    def test_string_output_contract_does_not_treat_any_pointer_as_text(self):
        cfg=dict(lifetime_checks=True,callee_lifetime_checks=True,sources=[],sinks=[])
        base="void *malloc(unsigned long);void free(void*);int printf(const char*,...);"
        for fmt,flags,expected in [("%s",(),1),("%s\\n",(),1),("%p",(),0),("%.0s",(),0),
                                   ("%s",("-fno-builtin",),0)]:
            with self.subTest(fmt=fmt,flags=flags):
                self.run_case("char *p=malloc(8);free(p);show(p);",base+
                              'static void show(char *s){if(s)printf("'+fmt+'",s);}',cfg,compile_flags=flags)
                self.assertEqual([e[-1] for e in self.a.callee_lifetime_events],["string_contract"]*expected)
                self.assertFalse(self.a.lifetime_events)

    def test_callee_rebinding_and_opaque_body_are_not_access_evidence(self):
        decl=("void *malloc(unsigned long);void free(void*);void opaque(int*);"
              "static int read_other(int *p,int *q){p=q;return *p;}")
        self.run_case("int *a=malloc(8),*b=malloc(8);free(a);read_other(a,b);opaque(a);",decl,
                      dict(lifetime_checks=True,callee_lifetime_checks=True,sources=[],sinks=[]))
        self.assertFalse(self.a.callee_lifetime_events)

    def test_proven_math_bounds_do_not_erase_an_unknown_guard(self):
        decl="extern int abs(int); extern double sqrt(double);"
        rules=dict(integer_constants=True)
        body="int x=input(), y=-100; if(abs(y) < (long)sqrt(81.0)) observe(x);"
        self.assertEqual(self.run_case(body,decl,rules),0)
        self.assertEqual(self.run_case(body.replace("y=-100","y=flag"),decl,rules),1)
        self.assertEqual(self.run_case(body.replace("y=-100","y=-8"),decl,rules),1)
        self.assertEqual(sqrt_trunc_fact("0x41DFFFFFFFC00000"),("nonnegative_fp_trunc",46340))
        self.assertEqual(sqrt_trunc_fact("0.0"),("nonnegative_fp_trunc",0))
        for literal in ("-1.0","%variable","nan","inf","0x3FEFFFFFFFFFFFFF"):
            self.assertIsNone(sqrt_trunc_fact(literal))

    def test_integer_bounds_prune_only_contradictory_same_value(self):
        body="int x=input(); if(x<3){ if(x>=7) observe(x); if(x>=2) observe(x); }"
        self.assertEqual(self.run_case(body),3)  # three execution-prefix hits at two calls
        self.assertEqual(self.run_case(body,rules=dict(audit_intervals=True)),3)
        self.assertEqual(len(self.a.inconsistent_sinks),2)
        self.assertEqual(self.run_case(body,rules=dict(guard_intervals=True)),1)
        self.assertGreater(self.a.notes["integer_bound_pruned"],0)
        # Two distinct calls may have different values.
        self.assertEqual(self.run_case("int x=input(), y=input(); if(x<3 && y>=7) observe(x);",
                                      rules=dict(guard_intervals=True)),1)
        # Signed and unsigned orders are not interchangeable.
        self.assertEqual(self.run_case("int x=input(); if(x<0 && (unsigned)x>10u) observe(x);",
                                      rules=dict(guard_intervals=True)),1)

    def test_fgets_result_alias_and_zero_length(self):
        rules=dict(libc_models=True,sources=[dict(function="fgets",kind="pointee",index=0)])
        n=self.run_case("char a[4]={0},b[4]={0}; char *p=fgets(a,4,0);"
                        "fgets(b,0,0); observe(p[0]); observe(b[0]);",
                        "char *fgets(char *, int, void *);",rules)
        self.assertEqual(n,1)
        self.assertNotIn("unknown_pointer",self.a.notes)

    def test_intrinsic_copies_cell_at_offset_not_unrelated_cell(self):
        n=self.run_case("int a[2]={0},b[2]={0}; a[1]=input();"
                        "__builtin_memcpy(b,a,sizeof(a)); observe(b[0]); observe(b[1]);"
                        "__builtin_memset(b,0,sizeof(b)); observe(b[1]);",rules=dict(libc_models=True))
        self.assertEqual(n,1)

    def test_read_prefix_budget_size_and_overwrite(self):
        decl="extern long read(int,void *,unsigned long);"
        rules=dict(libc_models=True,input_prefix_bytes=4,sources=[dict(function="read",kind="pointee",index=1)])
        body=("char a[16]={0},b[8]={0}; read(0,a+1,6); read(0,b,2); "
              "observe(a[0]); observe(a[1]); observe(a[4]); observe(a[5]); "
              "observe(b[1]); observe(b[2]); b[1]=0; observe(b[1]);")
        self.assertEqual(self.run_case(body,decl,rules),3)
        self.assertEqual(self.a.notes["input_prefix_truncated"],1)
        self.assertEqual(self.run_case(body,decl,dict(rules,input_prefix_bytes=0)),1)

    def test_fgets_terminator_and_no_input_slot(self):
        decl="char *fgets(char *,int,void *);"
        rules=dict(libc_models=True,input_prefix_bytes=8,sources=[dict(function="fgets",kind="pointee",index=0)])
        body=("char a[8]={0},b[8]={0}; fgets(a,4,0); fgets(b,1,0);"
              "observe(a[2]); observe(a[3]); observe(b[0]);")
        self.assertEqual(self.run_case(body,decl,rules),1)

    def test_memmove_snapshots_overlapping_cells(self):
        n=self.run_case("int a[3]={0}; a[0]=input(); __builtin_memmove(a+1,a,2*sizeof(int));"
                        "observe(a[1]); observe(a[2]);",rules=dict(libc_models=True))
        self.assertEqual(n,1)

    def test_variadic_outputs_are_pointer_actuals_not_count(self):
        n=self.run_case("int a=0,b=0; int count=values(1,&a,17,&b); values(0);"
                        "observe(count); observe(a); observe(b);",
                        "int values(int,...);", dict(sources=[
                            dict(function="values",kind="variadic_pointees",index=1)]))
        self.assertEqual(n,2)
        self.assertEqual({s[1] for s,_,_ in self.a.hits},{("pointee",1),("pointee",3)})

    def test_return_pointee_does_not_taint_unrelated_memory(self):
        n=self.run_case("int *p=buffer(); int other=2; observe(other); observe(*p);",
                        "int *buffer(void);",dict(sources=[dict(function="buffer",kind="return_pointee")]))
        self.assertEqual(n,1)
        self.assertNotIn("unknown_pointer",self.a.notes)

    def test_separate_roots_share_budget_not_memory(self):
        self.run_case("int a=input(); if(flag) entry(flag,&a);",
                      "void other(){observe(input());}",dict(entries=["entry","other"]),max_states=20)
        self.assertTrue(any(self.a.nodes[n]["site"][0]=="other" for _,n,_ in self.a.hits))

    def test_invoke_normal_return_carries_value_to_phi(self):
        # Use explicit IR so the compiler cannot simplify the PHI or the invoke.
        ir = """declare i32 @input()
declare void @observe(i32)
declare i32 @personality(...)
define i32 @id(i32 %x) { ret i32 %x }
define void @entry() personality i32 (...)* @personality {
e:
  %x = invoke i32 @input() to label %inner unwind label %ex
inner:
  %y = invoke i32 @id(i32 %x) to label %ok unwind label %ex
ok:
  %z = phi i32 [ %y, %inner ]
  call void @observe(i32 %z)
  ret void
ex:
  %exception = landingpad {i8*,i32} cleanup
  call void @observe(i32 0)
  resume {i8*,i32} %exception
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"test.ll"
            p.write_text(ir)
            program=load([p],[])
        cfg=dict(entries=["entry"],sources=[dict(function="input",kind="return_value")],
                 sinks=[dict(function="observe",kind="argument",index=0)])
        a=self.engine(program,cfg,SimpleNamespace(max_states=100,max_depth=30,timeout=5,
                   max_loop_unroll=2,max_recursion_depth=2))
        a.run()
        self.assertEqual(len(a.hits),1)
        self.assertEqual(a.cuts,{"unexplored_exception_edge":2})
        self.assertNotIn("%ex",{n["site"][1] for n in a.nodes})

    def test_independent_sources_sinks(self):
        self.assertEqual(self.run_case("int a=input(),b=input(); observe(a+b); observe(b);"),3)

    def test_context_consistent_returns(self):
        self.assertEqual(self.run_case("int a=id(input()); int b=id(0); observe(b); observe(a);",
                                      "int id(int a){return a;}"),1)

    def test_alias_and_overwrite(self):
        self.assertEqual(self.run_case("int a; int *q=&a; put(q,input()); observe(a); put(q,0); observe(a);",
                                      "void put(int *a,int b){*a=b;}"),1)

    def test_fields_and_array_elements(self):
        self.assertEqual(self.run_case("struct {int a[2]; int b;} s; s.a[1]=input(); s.a[0]=0; s.b=0;"
                                      "observe(s.a[0]);observe(s.b);observe(s.a[1]);"),1)

    def test_indirect_resolved(self):
        self.assertEqual(self.run_case("int (*f)(int)=flag?id:zero; int a=input(); observe(f(a));",
                                      "int id(int x){return x;} int zero(int x){return 0;}"),1)

    def test_recursion_limit(self):
        self.assertGreater(self.run_case("observe(rec(input(),flag));",
                      "int rec(int x,int i){if(i)return rec(x,i-1);return x;}"),0)
        self.assertIn("recursion_limit",self.a.cuts)

    def test_loop_limit(self):
        self.assertGreater(self.run_case("int a=input(); while(flag--) observe(a);"),0)
        self.assertIn("edge_visit_limit",self.a.cuts)

    def test_contradiction_and_unreachable(self):
        self.assertEqual(self.run_case("int x=input(); if(flag==7){if(flag!=7)observe(x);} if(0)observe(x);"),0)
        self.assertGreater(self.a.pruned,0)

    def test_unknown_external(self):
        self.assertEqual(self.run_case("observe(blackbox(input()));","int blackbox(int x);"),1)
        self.assertIn("unknown_call:blackbox",self.a.notes)

    def test_pointer_source_and_parameter(self):
        self.assertEqual(self.run_case("int x; readint(&x); observe(x); observe(flag);","void readint(int *);",
               dict(sources=[dict(function="entry",kind="parameter",index=0),
                             dict(function="readint",kind="pointee",index=0)])),2)

    def test_export_path_oracle(self):
        body="int a=input(); int unrelated=flag*77; if(flag){check(a);} observe(a);"
        self.assertEqual(self.run_case(body,"void check(int a){}",max_paths=1),2)
        out=self.root/"out"; export(self.a,out)
        def read(path): return json.loads((out/path).read_text())
        alarm,=read("alarms.json"); g=read(alarm["path_space"])
        en=read(alarm["enumerated_paths"])
        self.assertTrue(en["truncated"]); self.assertEqual(len(en["paths"]),1)
        self.assertEqual({e["type"] for e in g["edges"] if e["type"].startswith("BRANCH")},
                         {"BRANCH:0","BRANCH:1"})
        endpoints=[n["id"] for n in g["nodes"] if tuple(n["site"])==tuple(alarm["sink"])]
        routes=[]
        for n in endpoints:
            calls=[]
            while n is not None:
                node=self.a.nodes[n]; fn,b,i=node["site"]
                op=self.a.blocks[fn,b]["instructions"][i]
                if "callee" in op: calls.append(op["callee"])
                n=node["parent"]
            routes.append(tuple(reversed(calls)))
        self.assertCountEqual(routes,[("input","observe"),("input","check","observe")])
        projection=read(alarm["compact_path_space"])
        def suffixes(k):
            node=projection["nodes"][k]
            suffix=[()] if node["accepting"] else []
            for e in projection["edges"]:
                if e["src"]==k: suffix.extend(suffixes(e["dst"]))
            return [(tuple(node["site"]),)+p for p in suffix]
        from_dag=[p for k in projection["starts"] for p in suffixes(k)]
        self.assertEqual(len(set(from_dag)),2)
        for node in read(alarm["backward_slice"])["nodes"]:
            fn,b,i=node["site"]
            self.assertNotEqual(self.a.blocks[fn,b]["instructions"][i]["op"],"mul")

    def test_branch_controls_sink(self):
        self.assertEqual(self.run_case("int a=input(); if(flag)observe(a);"),1)
        self.assertTrue(any(t=="CONTROL_DEPENDENCY" for edges in self.a.deps.values() for d,t in edges))

    def test_many_branches(self):
        self.assertEqual(self.run_case("int a=input();"+"".join(
            "if(flag & %d) check(a);"% (1<<i) for i in range(5))+"observe(a);","void check(int x){}"),32)

    def test_state_limit(self):
        self.run_case("observe(input());",max_states=1)
        self.assertIn("max_states",self.a.cuts)

    def test_unknown_external_pointer(self):
        self.assertEqual(self.run_case("int x=0; external(&x,input()); observe(x);",
                                      "void external(int*,int);"),1)

    def test_no_synthetic_cross_branch_flow(self):
        self.assertEqual(self.run_case("int x=0; if(flag)x=input(); if(!flag)observe(x);"),0)

    def test_unconditional_validation(self):
        self.assertEqual(self.run_case("int x=check(input()); observe(x);","int check(int a){return a+1;}"),1)

    def test_depth_limit(self):
        self.run_case("observe(input());",max_depth=1)
        self.assertIn("max_depth",self.a.cuts)

    def test_cross_language(self):
        p=load([ROOT/"examples/main.cpp",ROOT/"examples/helper.c"],[])
        c=json.loads((ROOT/"examples/config.json").read_text())
        a=self.engine(p,c,SimpleNamespace(timeout=3,max_states=100,max_depth=50,max_loop_unroll=1,max_recursion_depth=2))
        a.run()
        self.assertEqual(len(a.hits),2)
        self.assertEqual([b["target"] for b in a.bindings],["twice"])

    def test_variadic_sink_actual_not_just_callsite(self):
        rules=dict(sinks=[dict(function="emit",kind="argument",index=2)])
        hits=self.run_case("int x=input(); emit(0,x,0); emit(0,0,x); emit(0);",
                           "void emit(int tag,...);",rules)
        self.assertEqual(hits,1)
        self.assertEqual(self.a.notes["absent_actual_sink_argument"],1)

    def test_variadic_source_does_not_index_past_shorter_call(self):
        rules=dict(sources=[dict(function="readn",kind="pointee",index=1)])
        self.assertEqual(self.run_case("int x; readn(0); readn(1,&x); observe(x);",
                                       "void readn(int n,...);",rules),1)
        self.assertEqual(self.a.notes["absent_actual_source_argument"],1)

    def test_vararg_not_a_named_parameter(self):
        with self.assertRaisesRegex(ValueError,"invalid argument index"):
            self.run_case("observe(take(0));","int take(int n,...){return n;}",
                          dict(sources=[dict(function="take",kind="parameter",index=1)]))

    def test_coverage_does_not_change_exhaustive_path_language(self):
        body="int x=input(); int y=0; if(flag)y=x; if(ptr) observe(y); observe(x);"
        def language(search):
            self.run_case(body,search=search)
            self.assertFalse(self.a.cuts)
            paths=[]
            for _,n,_ in self.a.hits:
                prefix=[]
                while n is not None:
                    node=self.a.nodes[n]; prefix.append((node["site"],node["transition"]))
                    n=node["parent"]
                paths.append(tuple(reversed(prefix)))
            return paths
        dfs=language("dfs")
        for search in ("coverage","guided","corridor"):
            self.assertCountEqual(language(search),dfs)

    def test_corridor_deprioritized_indirect_root_is_retained(self):
        body="int (*read_value)(void)=input; void (*output)(int)=observe; output(read_value());"
        self.assertEqual(self.run_case(body,"void other(void){observe(input());}",
            dict(entries=["entry","other"]),search="corridor"),2)
        self.assertFalse(self.a.cuts)

    def test_guidance_without_direct_target_does_not_drop_indirect_call(self):
        hits=self.run_case("void (*f)(int)=observe; int x=input(); f(x);",search="guided")
        self.assertEqual(hits,1)
        self.assertFalse(self.a.cuts)

    def test_guided_keeps_separate_sibling_stores(self):
        body="int x=0; if(flag) put(&x,input()); if(!flag) observe(x);"
        self.assertEqual(self.run_case(body,"void put(int *p,int a){*p=a;}",search="guided"),0)
        self.assertTrue(self.a.sinks)
        self.assertFalse(self.a.cuts)

    def test_coverage_reaches_sibling_before_dfs_under_budget(self):
        extra="void slow(int v){" + "".join("if(v & %d) observe(0);"%(1<<i) for i in range(6)) + "}"
        body="int x=input(); if(flag) observe(x); else slow(flag);"
        self.assertEqual(self.run_case(body,extra,search="dfs",max_states=45),0)
        self.assertEqual(self.run_case(body,extra,search="coverage",max_states=45),1)
        self.assertIn("max_states",self.a.cuts)
