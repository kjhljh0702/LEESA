"""Plain loads and stores (call_extents_joins, stage "index", extent_accesses.h).

Rules under test, all in build/call-extents-joins:
  R1 (must)       a load/store whose index is a finite set of constants that
                  survive every condition able to keep them from the access,
                  all addressing bytes outside the enclosing object in one
                  direction; caller frames only where everything is unavoidable;
  R2 (potential)  an index derived from a libc numeric input whose dominating
                  constant comparisons leave out-of-bounds values;
  R3              a typed store wider than what was allocated (R1 with no index).
Each precondition has a negative control, and CorrectCodeTests is a corpus of
realistic correct C that must stay silent in both tiers.
"""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"benchmarks"))
from call_extents_joins import KIND_CLASS, TOOL, check, facts

H=('#include <string.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <assert.h>\n#include <stddef.h>\n'
   'extern int cond(void);\nextern void sink(int);\nextern void die(const char *);\n')


def run(source,suffix=".c",**options):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/("a"+suffix)).write_text(source)
        row=check(["a"+suffix],[],tmp,with_sites=True,loops=True,combined_counts=True,**options)
        if row["status"] not in ("checked","no_ast_candidate"): raise AssertionError(row)
        return row


def claims(source,suffix=".c",**options):
    """(line, kind, tier) of every plain-access fact; lines count from the end of H when the source starts with it."""
    skip=H.count("\n") if source.startswith(H) else 0
    return sorted({(f["where"][1]-skip,f["kind"],f["tier"]) for f in facts(run(source,suffix,**options)) if f["origin"]=="access"})


def tiers(source,suffix=".c"):
    return {t for _,_,t in claims(source,suffix)}


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class ConstantIndexTests(unittest.TestCase):
    def test_store_past_a_stack_array(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=10;\nif(k>=0)\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[(5,"access_write_exceeds","must")])

    def test_load_before_a_global(self):
        src=H+'static int g[4];\nint f(void){\nint k=-2;\nreturn g[k];}\n'
        self.assertEqual(claims(src),[(4,"access_read_before_start","must")])

    def test_join_drops_the_member_the_guard_excludes(self):
        # {-1, 10} under `k >= 0`: -1 cannot reach the store.
        src=H+'void f(void){\nint a[10]={0};\nint k=-1;\nif(cond())k=10;\nif(k>=0)\na[k]=1;\nsink(a[1]);}\n'
        self.assertEqual(claims(src),[(6,"access_write_exceeds","must")])

    def test_join_with_a_reachable_member_in_bounds_is_silent(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=7;\nif(cond())k=10;\nif(k>=0)\na[k]=1;\nsink(a[1]);}\n'
        self.assertEqual(claims(src),[])

    def test_members_out_of_bounds_in_two_directions_are_not_claimed(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=-1;\nif(cond())k=10;\na[k]=1;\nsink(a[1]);}\n'
        self.assertEqual(claims(src),[])

    def test_index_through_a_memory_cell(self):
        src=H+'struct cfg{int slot;};\nvoid f(void){\nstruct cfg c;\nint a[4]={0};\nc.slot=4;\nsink(0);\na[c.slot]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[(7,"access_write_exceeds","must")])

    def test_caller_frame_binds_the_index(self):
        src=H+('static void put(int *a,int k){\nif(k>=0)\na[k]=1;}\n'
               'void f(void){\nint a[10]={0};\nput(a,10);\nsink(a[0]);}\n')
        found=run(src)["accesses"]
        skip=H.count("\n")
        self.assertEqual([(r["where"][1]-skip,[[q[1]-skip for q in c["callers"]] for c in r["contexts"]]) for r in found],[(3,[[6]])])
        self.assertEqual(claims(src),[(3,"access_write_exceeds","must")])

    def test_caller_frame_needs_the_access_to_be_unavoidable(self):
        src=H+('static void put(int *a,int k){\nif(cond())\na[k]=1;}\n'
               'void f(void){\nint a[10]={0};\nput(a,10);\nsink(a[0]);}\n')
        self.assertEqual(claims(src),[])

    def test_caller_frame_needs_every_call_before_the_access_to_return(self):
        src=H+('static void put(int *a,int k){\nsink(k);\na[k]=1;}\n'
               'void f(void){\nint a[10]={0};\nput(a,10);\nsink(a[0]);}\n')
        self.assertEqual(claims(src),[])

    def test_heap_callee_with_allocation_failure_exit_and_init_loop(self):
        src=H+('static void put(int k){\nint *b=(int*)malloc(10*sizeof(int));\nif(b==NULL)exit(-1);\n'
               'for(int i=0;i<10;i++)b[i]=0;\nif(k>=0)\nb[k]=1;\nsink(b[0]);\nfree(b);}\n'
               'void f(void){\nput(10);}\n')
        self.assertEqual(claims(src),[(6,"access_write_exceeds","must")])

    def test_exit_on_a_condition_that_is_no_allocation_failure_blocks_the_caller_frame(self):
        src=H+('static void put(int k){\nint b[10]={0};\nif(cond())exit(-1);\n'
               'b[k]=1;\nsink(b[0]);}\n'
               'void f(void){\nput(10);}\n')
        self.assertEqual(claims(src),[])

    def test_unknown_call_after_a_folded_guard_is_not_claimed(self):
        # `if(k>=10) die(...)`: die() may never return, and only then is the store reached.
        src=H+'void f(void){\nint a[10]={0};\nint k=12;\nif(k>=10)\ndie("bad");\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_unknown_call_on_no_folded_way_does_not_block(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=12;\nif(cond())\ndie("bad");\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[(6,"access_write_exceeds","must")])

    def test_defined_exit_helper_makes_the_access_dead(self):
        src=H+'static void fatal(void){exit(1);}\nvoid f(void){\nint a[10]={0};\nint k=12;\nif(k>=10)\nfatal();\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_switch_case_excludes_the_context(self):
        # The default arm cannot run for t == -1 (gnuplot fig.trm shape).
        src=H+('static const int colors[9]={1,2,3,4,5,6,7,8,9};\nstatic int pick(int t){\nswitch(t){case -1: case -4: return 0;\n'
               'default: return colors[t%9];}}\nint f(void){\nreturn pick(-1);}\n')
        self.assertEqual(claims(src),[])

    def test_joined_interior_pointers_need_every_origin_before_its_start(self):
        src=H+'void f(void){\nint a[10],b[10];\nint *p=cond()?a+8:b+2;\np[-4]=0;\nsink(a[0]+b[0]);}\n'
        self.assertEqual(claims(src),[])
        src=H+'void f(void){\nint a[10],b[10];\nint *p=cond()?a+1:b+2;\np[-4]=0;\nsink(a[0]+b[0]);}\n'
        self.assertEqual(claims(src),[(4,"access_write_before_start","must")])

    def test_cyclic_root_dropped_only_by_a_dominating_pure_condition(self):
        # k is a loop-carried PHI {-1, 10}; `k >= 0` dominates the store and reads k directly.
        src=H+'void f(void){\nint a[10]={0};\nint k=-1;\nfor(int j=0;j<1;j++)k=10;\nif(k>=0)\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[(6,"access_write_exceeds","must")])

    def test_cyclic_root_with_a_condition_through_a_select_drops_nothing(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=-1;\nfor(int j=0;j<1;j++)k=10;\nint ok=cond()?k>=0:k>-1;\nif(ok)\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_cyclic_root_with_a_merging_check_drops_nothing(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=-1;\nfor(int j=0;j<1;j++)k=10;\nif(k<0)\nsink(0);\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_turned_off(self):
        src=H+'void f(void){\nint a[10]={0};\nint k=10;\na[k]=1;\nsink(a[0]);}\n'
        self.assertEqual([f for f in facts(run(src,accesses=False)) if f["origin"]=="access"],[])
        self.assertNotIn("accesses",run(src,accesses=False))


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class TypedStoreTests(unittest.TestCase):
    def test_wider_member_store_than_the_allocation(self):
        src=H+'struct two{int a,b;};\nvoid f(void){\nstruct two *p=(struct two*)malloc(4);\nif(!p)return;\np->a=1;\np->b=2;\nsink(p->a);free(p);}\n'
        self.assertEqual(claims(src),[(6,"access_write_exceeds","must")])

    def test_placement_style_construction_in_a_small_buffer(self):
        src=('#include <new>\nstruct One{int a;};\nstruct Two{int a,b;};\nextern void sink(int);\n'
             'void f(){\nchar buf[sizeof(One)];\nTwo *t=new(buf) Two;\nt->a=1;\nt->b=2;\nsink(t->a);}\n')
        self.assertEqual(claims(src,".cpp"),[(9,"access_write_exceeds","must")])

    def test_allocation_of_the_right_size_is_silent(self):
        src=H+'struct two{int a,b;};\nvoid f(void){\nstruct two *p=(struct two*)malloc(sizeof *p);\nif(!p)return;\np->a=1;\np->b=2;\nsink(p->a);free(p);}\n'
        self.assertEqual(claims(src),[])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class InputIndexTests(unittest.TestCase):
    def test_atoi_with_only_a_lower_check(self):
        src=H+'void f(const char *s){\nint a[10]={0};\nint i=atoi(s);\nif(i>=0)\na[i]=1;\nsink(a[0]);}\n'
        got=run(src)["accesses"]
        self.assertEqual(claims(src),[(5,"index_write_may_exceed","potential")])
        row=got[0]["contexts"][0]
        self.assertEqual((row["index_min"],row["index_max"]),(0,2**31-1))
        self.assertIn("does not prove the path is taken",row["statement"])

    def test_upper_check_only_may_precede(self):
        src=H+'int f(const char *s){\nint a[10]={0};\nint i=atoi(s);\nif(i<10)\nreturn a[i];\nreturn 0;}\n'
        self.assertEqual(claims(src),[(5,"index_read_may_precede","potential")])

    def test_both_checks_are_silent(self):
        src=H+'void f(const char *s){\nint a[10]={0};\nint i=atoi(s);\nif(i>=0 && i<10)\na[i]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_scanf_cell_with_its_check_on_another_read(self):
        src=H+'void f(void){\nint a[10]={0};\nint i=-1;\nif(scanf("%d",&i)!=1)return;\nif(i>=0)\na[i]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[(6,"index_write_may_exceed","potential")])
        src=H+'void f(void){\nint a[10]={0};\nint i=-1;\nif(scanf("%d",&i)!=1)return;\nif(i>=0 && i<10)\na[i]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_scanf_cell_written_again_after_the_check(self):
        # The check was made on an older value: abstain.
        src=H+'void f(void){\nint a[10]={0};\nint i=-1;\nscanf("%d",&i);\nif(i>=0 && i<10){\nscanf("%d",&i);\na[i]=1;}\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_rand_contract_keeps_the_remainder_non_negative(self):
        src=H+'void f(void){\nint a[10]={0};\na[rand()%10]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])
        src=H+'void f(void){\nint a[10]={0};\na[rand()%11]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[(3,"index_write_may_exceed","potential")])

    def test_input_through_a_caller_frame(self):
        src=H+('static void put(int i){\nint a[10]={0};\nif(i>=0)\na[i]=1;\nsink(a[0]);}\n'
               'void f(const char *s){\nput(atoi(s));}\n')
        self.assertEqual(claims(src),[(4,"index_write_may_exceed","potential")])

    def test_helper_check_abstains(self):
        src=H+('static int ok(int i){return i<10;}\nvoid f(const char *s){\nint a[10]={0};\nint i=atoi(s);\n'
               'if(i>=0 && ok(i))\na[i]=1;\nsink(a[0]);}\n')
        self.assertEqual(claims(src),[])

    def test_check_through_a_stored_copy_abstains(self):
        src=H+('static int g;\nvoid f(const char *s){\nint a[10]={0};\nint i=atoi(s);\ng=i;\n'
               'if(i>=0 && g<10)\na[i]=1;\nsink(a[0]);}\n')
        self.assertEqual(claims(src),[])

    def test_non_constant_bound_abstains(self):
        src=H+('struct t{int n;int a[10];};\nvoid f(struct t *t,const char *s){\nint i=atoi(s);\n'
               'if(i>=0 && i<t->n)\nt->a[i]=1;}\n')
        self.assertEqual(claims(src),[])

    def test_switch_on_the_index_abstains(self):
        src=H+('void f(const char *s){\nint a[10]={0};\nint i=atoi(s);\nswitch(i){case 99: return;}\n'
               'if(i>=0)\na[i]=1;\nsink(a[0]);}\n')
        self.assertEqual(claims(src),[])

    def test_input_through_a_global_cell(self):
        src=H+'static int g;\nstatic void use(void){\nint a[10]={0};\nint i=g;\nif(i>=0)\na[i]=1;\nsink(a[0]);}\nvoid f(const char *s){\ng=atoi(s);\nuse();}\n'
        self.assertEqual(claims(src),[(6,"index_write_may_exceed","potential")])

    def test_cell_value_checked_on_the_loaded_copy_is_silent(self):
        src=H+'union u{int x;int y;};\nvoid f(const char *s){\nunion u v;\nv.x=atoi(s);\nint i=v.y;\nint a[10]={0};\nif(i>=0 && i<10)\na[i]=1;\nsink(a[0]);}\n'
        self.assertEqual(claims(src),[])

    def test_another_read_of_the_cell_abstains(self):
        # The check reads the global again; the index is the earlier read.
        src=H+'static int g;\nstatic void use(void){\nint a[10]={0};\nint i=g;\nif(g>=0 && g<10)\na[i]=1;\nsink(a[0]);}\nvoid f(const char *s){\ng=atoi(s);\nuse();}\n'
        self.assertEqual(claims(src),[])

    def test_stored_value_compared_before_the_store_abstains(self):
        src=H+'static int g;\nstatic void use(void){\nint a[10]={0};\nint i=g;\nif(i>=0)\na[i]=1;\nsink(a[0]);}\nvoid f(const char *s){\nint v=atoi(s);\nif(v>=10)return;\ng=v;\nuse();}\n'
        self.assertEqual(claims(src),[])

    def test_kind_classes(self):
        for k in ("access_write_exceeds","access_write_before_start","access_read_exceeds","access_read_before_start",
                  "index_write_may_exceed","index_write_may_precede","index_read_may_exceed","index_read_may_precede"):
            self.assertIn(k,KIND_CLASS)


# Realistic correct C: no plain-access claim in any tier.
CORRECT={
 "sentinel_loop": 'static const char *names[]={"a","b","c",0};\nint count(void){int n=0;while(names[n])n++;return n;}\n',
 "sentinel_table_struct": 'struct kw{const char *s;int v;};\nstatic const struct kw kws[]={{"if",1},{"else",2},{0,0}};\n'
                          'int find(const char *w){for(int i=0;kws[i].s;i++)if(!strcmp(kws[i].s,w))return kws[i].v;return -1;}\n',
 "helper_checked_index": 'static int valid(int i){return i>=0 && i<8;}\nstatic void put(int i){int a[8]={0};if(!valid(i))return;a[i]=1;sink(a[0]);}\n'
                         'void f(const char *s){put(3);put(atoi(s));put(9);}\n',
 "enum_table": 'enum color{RED,GREEN,BLUE,NCOLORS};\nstatic int hits[NCOLORS];\nstatic void bump(enum color c){hits[c]++;}\n'
               'void f(void){bump(RED);bump(BLUE);sink(hits[GREEN]);}\n',
 "enum_names": 'enum op{ADD,SUB,MUL,OPS};\nstatic const char *const opname[OPS]={"add","sub","mul"};\nconst char *name(enum op o){return opname[o];}\n'
               'void f(void){sink(name(MUL)[0]);}\n',
 "flexible_array_member": 'struct vec{int n;int d[];};\nvoid f(void){struct vec *v=malloc(sizeof *v+4*sizeof(int));if(!v)return;v->n=4;v->d[3]=7;sink(v->d[3]);free(v);}\n',
 "struct_hack": 'struct h{int n;char d[1];};\nvoid f(void){struct h *p=malloc(sizeof(struct h)+15);if(!p)return;p->d[10]=1;p->d[15]=0;sink(p->d[10]);free(p);}\n',
 "struct_hack_in_union_storage": 'struct h{int n;char d[1];};\nunion st{struct h h;char raw[64];};\nstatic union st u;\nvoid f(void){u.h.d[40]=1;sink(u.raw[44]);}\n',
 "interior_negative_index": 'void f(void){int a[10]={0};int *mid=a+5;mid[-3]=1;mid[4]=2;sink(a[2]);}\n',
 "end_pointer_helper": 'static void back(char *end){end[-1]=0;end[-8]=1;}\nvoid f(void){char b[8];back(b+8);sink(b[0]);}\n',
 "returned_interior_pointer": 'static char *mid(char *b){return b+4;}\nvoid f(void){char b[8];mid(b)[-4]=0;mid(b)[3]=1;sink(b[0]);}\n',
 "container_of": 'struct node{struct node *next;};\nstruct item{int key;struct node link;};\n'
                 'static struct item *of(struct node *n){return (struct item*)((char*)n-offsetof(struct item,link));}\n'
                 'void f(void){struct item it;of(&it.link)->key=1;sink(it.key);}\n',
 "bit_mask_index": 'static const int tab16[16]={0};\nint f(const char *s){int x=atoi(s);return tab16[x&15]+tab16[(1<<4)-1];}\n',
 "unsigned_remainder": 'static int buckets[16];\nvoid f(const char *s){unsigned h=(unsigned)atoi(s);buckets[h%16]++;}\n',
 "unsigned_char_table": 'static const unsigned char lower[256]={0};\nint f(const char *s){int c=atoi(s);return lower[(unsigned char)c]+lower[(unsigned char)300];}\n',
 "narrowed_index": 'static int t256[256];\nvoid f(const char *s){unsigned char u=(unsigned char)atoi(s);t256[u]=1;}\n',
 "two_sided_split": 'static int lowok(int i){return i>=0;}\nstatic void put(int i){int a[10]={0};if(i<10 && lowok(i))a[i]=1;sink(a[0]);}\n'
                    'void f(const char *s){put(atoi(s));}\n',
 "assert_checked": 'void f(const char *s){int a[10]={0};int i=atoi(s);assert(i>=0 && i<10);a[i]=1;sink(a[0]);}\n',
 "abort_macro": '#define CHECK(c) do{if(!(c))abort();}while(0)\nvoid f(const char *s){int a[10]={0};int i=atoi(s);CHECK(i>=0);CHECK(i<10);a[i]=1;sink(a[0]);}\n',
 "assert_on_constant_slot": '#define SLOT 12\nvoid f(void){int a[16]={0};int k=SLOT;assert(k<16);a[k]=1;sink(a[0]);}\n',
 "dead_config_arm": 'static const int big=0;\nvoid f(void){int a[2]={0};if(big)a[5]=1;sink(a[0]);}\n',
 "sizeof_guard": 'void f(void){int a[4]={0};if(sizeof(a)/sizeof(a[0])>5)a[5]=1;sink(a[0]);}\n',
 "select_of_constants": 'void f(void){int a[8]={0};int k=cond()?3:7;a[k]=1;sink(a[0]);}\n',
 "field_cell_index": 'struct cfg{int slot;};\nstatic struct cfg g={2};\nvoid f(void){int a[4]={0};a[g.slot]=1;sink(a[0]);}\n',
 "last_element_pointer": 'void f(void){char buf[16];char *end=buf+sizeof buf;end[-1]=0;sink(buf[15]);}\n',
 "union_punning": 'union u{char c[16];int i[4];};\nvoid f(void){union u x;x.i[3]=1;x.c[15]=0;sink(x.c[12]);}\n',
 "row_major_inside_object": 'void f(void){int m[3][4]={{0}};m[2][3]=1;m[1][5]=2;sink(m[1][1]);}\n',
 "heap_with_exit_check": 'void f(void){int *p=malloc(10*sizeof(int));if(!p)exit(1);p[9]=1;sink(p[9]);free(p);}\n',
 "realloc_grows": 'void f(void){int *p=malloc(4);if(!p)return;int *q=realloc(p,40);if(!q)return;q[9]=1;sink(q[9]);free(q);}\n',
 "literal_terminator": 'int f(void){const char *s="hello";return s[5];}\n',
 "clamp_helper": 'static int clamp(int v){if(v<0)return 0;if(v>9)return 9;return v;}\nvoid f(const char *s){int a[10]={0};a[clamp(atoi(s))]=1;sink(a[0]);}\n',
 "min_select": 'void f(const char *s){int a[10]={0};int i=atoi(s);i=i<9?i:9;if(i>=0)a[i]=1;sink(a[0]);}\n',
 "unsigned_compare": 'void f(const char *s){int a[10]={0};unsigned u=(unsigned)atoi(s);if(u<10)a[u]=1;sink(a[0]);}\n',
 "scanf_checked_then_used": 'int f(void){int a[10]={0};int i;if(scanf("%d",&i)!=1)return 1;if(i<0||i>=10)return 1;a[i]=1;sink(a[0]);return 0;}\n',
 "strtol_range_check": 'void f(const char *s){int a[10]={0};char *e;long v=strtol(s,&e,10);if(v<0||v>=10)return;a[v]=1;sink(a[0]);}\n',
 "const_bound_variable": 'void f(const char *s){int a[10]={0};int n=sizeof a/sizeof *a;int i=atoi(s);if(i>=0 && i<n)a[i]=1;sink(a[0]);}\n',
 "masked_method": 'struct A{int v[4];};\nstatic int *at(struct A *a,int i){return &a->v[i&3];}\nvoid f(void){struct A a={{0}};*at(&a,7)=1;sink(a.v[3]);}\n',
 "valid_constant_argument": 'static void put(int *a,int i){a[i]=0;}\nvoid f(void){int b[10];put(b,9);put(b,0);sink(b[9]);}\n',
 "type_tag_dispatch": 'static void put(char type,const void *v,char *out){switch(type){case \'F\':{double d=*(const double*)v;out[0]=(char)d;break;}\n'
                      'case \'L\':out[0]=*(const char*)v;break;}}\nvoid wl(int f,const char *types){char out[4];char c=\'T\';put(types[f],&c,out);sink(out[0]);}\n',
 "guarded_by_parameter_count": 'static void fill(int *a,int n){if(n>1)a[1]=0;a[0]=0;}\nvoid f(void){int one[1];fill(one,1);sink(one[0]);}\n',
 "loop_over_array": 'void f(void){int a[10];for(int i=0;i<10;i++)a[i]=i;sink(a[9]);}\n',
 "countdown_loop": 'void f(void){char b[8];int i=8;while(i-->0)b[i]=0;sink(b[0]);}\n',
}


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class CorrectCodeTests(unittest.TestCase):
    def test_corpus_size(self):
        self.assertGreaterEqual(len(CORRECT),40)

    def test_correct_code_is_silent(self):
        for name,body in CORRECT.items():
            with self.subTest(name=name):
                self.assertEqual(claims(H+body),[])

    def test_correct_code_has_no_must_fact_of_any_rule(self):
        for name in ("interior_negative_index","end_pointer_helper","container_of","row_major_inside_object","struct_hack","flexible_array_member"):
            with self.subTest(name=name):
                self.assertEqual([f for f in facts(run(H+CORRECT[name])) if f["tier"]=="must"],[])


if __name__=="__main__":
    unittest.main()
