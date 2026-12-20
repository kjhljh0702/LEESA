"""Pointer origins through memory cells (call_extents_joins, stage "memory").

Rules under test, all in build/call-extents-joins:
  R1  a null reached through a parameter is skipped like a literal null;
  R2  a load is resolved to the stores that can reach it (cells in globals,
      locals, struct fields, behind char **; aggregate copies; walkable
      callees; the calling context);
  R3  an external call cannot write a local whose address never left the
      walked code;
  R4  calls through an alias or a compatible cast are calls of the function;
  R5  an indirect call whose callee cell holds one function is a call of it;
  R6  a counted loop whose base pointer is re-read in every iteration.
Each precondition has a negative control: the checker must abstain there.
"""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"benchmarks"))
import call_extents_joins
from call_extents_joins import AST, TOOL, check, facts
import juliet_buffer_full as scorer

H=('#include <string.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <setjmp.h>\n'
   'extern int cond(void);\nextern void ext(char **);\nextern void ext0(void);\n'
   'static const char T[200]="x";\nstruct two{char *a;char *b;};\n')


def full(source,suffix=".c",flags=(),**options):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/("a"+suffix)).write_text(source)
        options.setdefault("combined_counts",True)
        row=check(["a"+suffix],list(flags),tmp,with_sites=True,loops=True,**options)
        if row["status"] not in ("checked","no_ast_candidate"): raise AssertionError(row)
        return row


def contexts(source,suffix=".c",flags=(),**options):
    return [c for s in full(source,suffix,flags,**options)["calls"] for c in s["contexts"]]


def over(rows):
    return any(c["exceeds"] or c.get("joined_exceeds") for c in rows)


def stored(rows):
    """Capacities that were obtained through a memory cell."""
    return sorted(c["allocation_remaining"] for c in rows if c["destination_origin"].get("through_memory"))


def loop_flags(source,kind="exceeds",suffix=".c"):
    return [c[kind] for r in full(source,suffix)["loops"] if r["access"]=="store" for c in r["contexts"]]


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class NullThroughParameterTests(unittest.TestCase):
    PICK='static char *pick(char *fallback){char *p=fallback;if(cond())p=(char *)malloc(100);return p;}\n'

    def test_null_argument_is_skipped_like_a_literal_null(self):
        rows=contexts(H+self.PICK+'void f(void){char *p=pick(0);memcpy(p,T,150);}')
        self.assertEqual([c["allocation_remaining"] for c in rows],[100])
        self.assertTrue(over(rows))
        self.assertTrue(rows[0]["destination_origin"]["null_or_undef_origin_ignored"])

    def test_the_other_origin_still_bounds_the_claim(self):
        self.assertFalse(over(contexts(H+self.PICK+'void f(void){char *p=pick(0);memcpy(p,T,100);}')))
        # A real fallback joins: the largest capacity decides.
        rows=contexts(H+self.PICK+'void f(void){char small[10];char *p=pick(small);memcpy(p,T,50);}')
        self.assertEqual([c["allocation_remaining"] for c in rows],[100])
        self.assertFalse(over(rows))

    def test_only_null_origins_give_no_fact(self):
        rows=contexts(H+'static char *none(char *p){return p;}\nvoid f(void){memcpy(none(0),T,8);}')
        self.assertIsNone(rows[0]["allocation_remaining"])
        self.assertEqual(facts(full(H+'static char *none(char *p){return p;}\nvoid f(void){memcpy(none(0),T,8);}')),[])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class MemoryCellTests(unittest.TestCase):
    G='static char *g;\n'

    def bad(self,source,capacity=10,suffix=".c"):
        row=full(source,suffix)
        rows=[c for s in row["calls"] for c in s["contexts"]]
        self.assertTrue(over(rows),source)
        self.assertIn(capacity,stored(rows))
        found=facts(row)
        self.assertEqual({f["tier"] for f in found},{"must"})
        self.assertTrue(all(f["through_memory"] for f in found if f["origin"]=="call"))

    def silent(self,source,suffix=".c",flags=()):
        row=full(source,suffix,flags)
        self.assertEqual(facts(row),[],source)
        return [c for s in row["calls"] for c in s["contexts"]]

    def test_global_set_by_the_caller(self):
        self.bad(H+self.G+'static void sink(void){memcpy(g,T,50);}\nvoid f(void){char small[10];g=small;sink();}')
        self.silent(H+self.G+'static void sink(void){memcpy(g,T,50);}\nvoid f(void){char roomy[100];g=roomy;sink();}')

    def test_each_caller_is_its_own_context(self):
        rows=contexts(H+self.G+'static void sink(void){memcpy(g,T,50);}\n'
                      'void f(void){char small[10];g=small;sink();}\nvoid h(void){char roomy[100];g=roomy;sink();}')
        self.assertEqual(sorted((len(c["callers"]),c["allocation_remaining"],c["exceeds"]) for c in rows),
                         [(0,None,False),(1,10,True),(1,100,False)])

    def test_slot_behind_a_pointer_argument(self):
        self.bad(H+'static void sink(char **pp){memcpy(*pp,T,50);}\nvoid f(void){char small[10];char *p=small;sink(&p);}')
        self.bad(H+'static void sink(void *v){char **pp=(char **)v;memcpy(*pp,T,50);}\nvoid f(void){char small[10];char *p=small;sink(&p);}')
        self.bad(H+'static void sink(char **a){memcpy(a[2],T,50);}\nvoid f(void){char small[10];char *a[5];a[2]=small;sink(a);}')

    def test_store_inside_a_callee(self):
        self.bad(H+self.G+'static void set(char *x){g=x;}\nstatic void sink(void){memcpy(g,T,50);}\nvoid f(void){char small[10];set(small);sink();}')
        self.bad(H+'static void out(char **o){*o=(char *)malloc(10);}\nvoid f(void){char *p;out(&p);memcpy(p,T,50);}')
        # Only the path that returns stores; the other one leaves the program.
        self.bad(H+'static void out(char **o){if(cond())exit(1);*o=(char *)malloc(10);}\nvoid f(void){char *p=0;out(&p);memcpy(p,T,50);}')

    def test_aggregate_copies(self):
        self.bad(H+'void f(void){char small[10];struct two t,u;t.a=(char *)T;t.b=small;u=t;memcpy(u.b,T,50);}')
        self.bad(H+'static void sink(struct two s){memcpy(s.b,T,50);}\nvoid f(void){char small[10];struct two s;s.a=(char *)T;s.b=small;sink(s);}')
        big='struct big{char *a;char *b;char *c;long pad;};\nstatic void sink(struct big s){memcpy(s.b,T,50);}\n'
        self.bad(H+big+'void f(void){char small[10];struct big s;s.a=(char *)T;s.b=small;s.c=0;s.pad=0;sink(s);}')
        self.silent(H+big+'void f(void){char roomy[100];struct big s;s.a=(char *)T;s.b=roomy;s.c=0;s.pad=0;sink(s);}')
        # The other field of the copied struct is another cell.
        rows=self.silent(H+'void f(void){char small[10],big[100];struct two t,u;t.a=small;t.b=big;u=t;memcpy(u.b,T,50);}')
        self.assertEqual(stored(rows),[100])

    def test_union_member_and_constant_initializer(self):
        self.bad(H+'union u{char *a;char *b;};\nvoid f(void){char small[10];union u x;x.a=small;memcpy(x.b,T,50);}')
        rows=self.silent(H+'static char buf[100];\nstatic char *const slots[2]={0,buf};\nstatic void sink(char *const *s){memcpy(s[1],T,50);}\nvoid f(void){sink(slots);}')
        self.assertIn(100,[c["allocation_remaining"] for c in rows])

    def test_zero_fill_is_a_null_origin(self):
        rows=contexts(H+'void f(void){char small[10];struct two t;memset(&t,0,sizeof t);if(cond())t.b=small;memcpy(t.b,T,50);}')
        self.assertEqual(stored(rows),[10])
        self.assertTrue(rows[0]["destination_origin"]["null_or_undef_origin_ignored"])

    def test_every_reaching_store_is_joined(self):
        rows=self.silent(H+'static void sink(char **pp){memcpy(*pp,T,50);}\nvoid f(void){char small[10],big[100];char *p=small;if(cond())p=big;sink(&p);}')
        self.assertEqual(stored(rows),[100])
        rows=self.silent(H+'static void maybe(char **o,char *b,int c){if(c)*o=b;}\nstatic void sink(char **pp){memcpy(*pp,T,50);}\n'
                         'void f(void){char small[10],big[100];char *p=small;maybe(&p,big,cond());sink(&p);}')
        self.assertEqual(stored(rows),[100])
        # One origin does not resolve: no fact at all.
        rows=self.silent(H+'extern char *far(void);\nstatic void sink(char **pp){memcpy(*pp,T,50);}\n'
                         'void f(void){char small[10];char *p=small;if(cond())p=far();sink(&p);}')
        self.assertEqual(stored(rows),[])

    def test_callee_that_overwrites_before_the_use(self):
        rows=self.silent(H+'static char *g2;\nstatic char room[200];\nstatic void sink(void){g2=room;memcpy(g2,T,50);}\nvoid f(void){char small[10];g2=small;sink();}')
        self.assertEqual(set(stored(rows)),{200})

    def test_unknown_code_may_have_written_a_global(self):
        sink='static void sink(void){memcpy(g,T,50);}\n'
        for body in ('g=small;ext0();sink();','g=small;puts("x");sink();','g=small;fp();sink();','ext(&g);g=small;ext0();sink();'):
            with self.subTest(body=body):
                rows=self.silent(H+self.G+sink+'void f(void (*fp)(void)){char small[10];%s}'%body)
                self.assertEqual(stored(rows),[])
        # A function that cannot write memory, and an allocation, leave the cell alone.
        self.bad(H+self.G+sink+'void f(void){char small[10];g=small;if(strlen(T)>3)free(malloc(4));sink();}')
        # Externally visible globals are no different while no unknown code runs.
        self.bad(H+'char *shared;\nstatic void sink(void){memcpy(shared,T,50);}\nvoid f(void){char small[10];shared=small;sink();}')

    def test_local_whose_address_left_is_exposed(self):
        self.silent(H+'void f(void){char small[10];char *p=small;ext(&p);memcpy(p,T,50);}')
        # The address went out earlier: a later unknown call may still write it.
        self.silent(H+'void f(void){char small[10];char *p;ext(&p);p=small;ext0();memcpy(p,T,50);}')
        self.silent(H+'static char **keep;\nvoid f(void){char small[10];char *p=small;keep=&p;ext0();memcpy(p,T,50);}')
        # Stored after the last unknown call: nothing ran in between.
        self.bad(H+'void f(void){char small[10];char *p;ext(&p);p=small;memcpy(p,T,50);}')

    def test_local_whose_address_stayed_is_not_touched_by_unknown_code(self):
        keep='static void touch(char **pp){(void)pp;}\n'
        self.bad(H+keep+'void f(void){char small[10];char *p=small;touch(&p);ext0();puts("x");memcpy(p,T,50);}')
        # Nor by a store through a pointer that cannot hold its address.
        self.bad(H+keep+'void f(char **unk){char small[10];char *p=small;touch(&p);*unk=(char *)T;memcpy(p,T,50);}')

    def test_unidentified_store_into_an_exposed_cell_abstains(self):
        self.silent(H+'void f(char **unk){char small[10];char *p;ext(&p);p=small;*unk=(char *)T;memcpy(p,T,50);}')

    def test_variable_index_and_partial_writes_abstain(self):
        sink='static void sink(char **a){memcpy(a[2],T,50);}\n'
        self.silent(H+sink+'void f(int i){char small[10],big[100];char *a[5];a[2]=small;a[i]=big;sink(a);}')
        self.bad(H+sink+'void f(void){char small[10],big[100];char *a[5];a[2]=small;a[3]=big;sink(a);}')
        self.silent(H+sink+'void f(void){char small[10];char *a[5];a[2]=small;((char *)&a[2])[1]=1;sink(a);}')
        self.silent(H+sink+'void f(void){char small[10];char *a[5],*b[5];b[0]=(char *)T;a[2]=small;memcpy((char *)a+12,b,8);sink(a);}')
        self.silent(H+sink+'void f(void){char small[10];char *a[5],*b[5];b[0]=(char *)T;b[1]=(char *)T;a[2]=small;memcpy((char *)a+18,b,16);sink(a);}')
        # A whole-cell copy from another slot is followed to that slot.
        self.bad(H+sink+'void f(void){char small[10],big[100];char *a[5],*b[5];b[0]=small;a[2]=big;memcpy(&a[2],&b[0],sizeof(char *));sink(a);}')
        self.silent(H+sink+'void f(size_t n){char small[10];char *a[5],*b[5];a[2]=small;memcpy(a,b,n);sink(a);}')
        # An integer written over the cell is not a pointer definition.
        self.silent(H+sink+'void f(long v){char small[10];char *a[5];a[2]=small;*(long *)&a[2]=v;sink(a);}')

    def test_field_sensitivity(self):
        rows=self.silent(H+'static void sink(struct two *t){memcpy(t->b,T,50);}\nvoid f(void){char small[10],big[100];struct two t;t.a=small;t.b=big;sink(&t);}')
        self.assertEqual(stored(rows),[100])

    def test_volatile_and_thread_local_cells_abstain(self):
        self.silent(H+'static void sink(char *volatile *pp){memcpy(*pp,T,50);}\nvoid f(void){char small[10];char *volatile p=small;sink(&p);}')
        self.silent(H+'static void sink(char **pp){memcpy(*pp,T,50);}\nvoid f(void){char small[10];char *p;char *volatile *v=&p;*v=small;sink(&p);}')
        self.silent(H+'static __thread char *t;\nstatic void sink(void){memcpy(t,T,50);}\nvoid f(void){char small[10];t=small;sink();}')

    def test_uninitialized_cell_abstains(self):
        self.silent(H+'static void sink(char **pp){memcpy(*pp,T,50);}\nvoid f(void){char small[10];char *p;if(cond())p=small;sink(&p);}')

    def test_objects_of_returned_callees_are_not_identified(self):
        # Two heap slots from one allocation site are different objects.
        self.silent(H+'static void init(char ***out){*out=(char **)malloc(sizeof(char *));}\n'
                    'void f(void){char small[10],big[100];char **s1,**s2;init(&s1);init(&s2);*s1=big;*s2=small;memcpy(*s1,T,50);}')
        # A callee's stack object is gone: no capacity, no claim.
        rows=self.silent(H+'static void wr(char **o){char local[10];*o=local;}\nvoid f(void){char *p;wr(&p);memcpy(p,T,50);}')
        self.assertEqual(stored(rows),[])

    def test_recursion_and_replaceable_bodies_abstain(self):
        self.silent(H+self.G+'static void sink(void){memcpy(g,T,50);}\nstatic void down(int n){if(n)down(n-1);}\nvoid f(void){char small[10];g=small;down(3);sink();}')
        weak='__attribute__((weak)) void setp(char **s,char *v){*s=v;}\n'
        self.silent(H+weak+'void f(void){char small[10],big[100];char *p=big;setp(&p,small);memcpy(p,T,50);}')
        plain='void setp(char **s,char *v){*s=v;}\n'
        self.bad(H+plain+'void f(void){char small[10],big[100];char *p=big;setp(&p,small);memcpy(p,T,50);}')
        # Position-independent code: another definition may be loaded in its place.
        self.assertEqual(facts(full(H+plain+'void f(void){char small[10],big[100];char *p=big;setp(&p,small);memcpy(p,T,50);}',flags=["-fPIC"])),[])

    def test_setjmp_abstains(self):
        keep='static void touch(char **pp){(void)pp;}\nstatic jmp_buf env;extern void jump(void);\n'
        self.silent(H+keep+'void f(void){char small[10],big[100];char *p=small;touch(&p);if(setjmp(env)==0){p=big;jump();}else memcpy(p,T,50);}')

    def test_paths_through_a_call_that_never_returns_do_not_count(self):
        keep='static void touch(char **pp){(void)pp;}\nstatic void die(void){exit(2);}\n'
        for stop in ('die();','abort();'):
            with self.subTest(stop=stop):
                # The store of the small buffer is followed by a call that does not come back.
                rows=self.silent(H+keep+'void f(void){char small[10],big[100];char *p=big;touch(&p);if(cond()){p=small;%s}memcpy(p,T,50);}'%stop)
                self.assertEqual(stored(rows),[100])
                # Here it is the other path that ends: only the small buffer arrives.
                self.bad(H+keep+'void f(void){char small[10],big[100];char *p=big;touch(&p);if(cond()){p=small;}else{%s}memcpy(p,T,50);}'%stop)
        # A helper that may return is no such stop.
        rows=self.silent(H+keep+'static void maybe_die(void){if(cond())exit(2);}\n'
                         'void f(void){char small[10],big[100];char *p=big;touch(&p);if(cond()){p=small;maybe_die();}memcpy(p,T,50);}')
        self.assertEqual(stored(rows),[100])

    def test_cell_in_a_heap_object(self):
        body='void f(void){char small[10];char **slot=(char **)malloc(sizeof *slot);if(!slot)return;*slot=small;%smemcpy(*slot,T,50);free(slot);}'
        self.bad(H+body%'puts("x");')
        self.silent(H+body%'ext(slot);')
        # Freed, or not yet written: no fact.
        self.silent(H+'void f(void){char small[10];char **slot=(char **)malloc(sizeof *slot);if(!slot)return;*slot=small;free(slot);memcpy(*slot,T,50);}')
        self.silent(H+'void f(void){char **slot=(char **)calloc(1,sizeof *slot);if(!slot)return;memcpy(*slot,T,50);free(slot);}')

    def test_cell_read_inside_a_returning_helper(self):
        rows=contexts(H+self.G+'static char *get(void){return g;}\nvoid f(void){char small[10];g=small;memcpy(get(),T,50);}')
        self.assertTrue(over(rows))
        self.assertEqual([(c["allocation_remaining"],c["destination_origin"].get("through_return"),c["destination_origin"].get("through_memory")) for c in rows],[(10,True,True)])
        self.silent(H+self.G+'static char *get(void){return g;}\nvoid f(void){char small[10];g=small;ext0();memcpy(get(),T,50);}')

    def test_memory_can_be_turned_off(self):
        source=H+self.G+'static void sink(void){memcpy(g,T,50);}\nvoid f(void){char small[10];g=small;sink();}'
        self.assertTrue(facts(full(source)))
        self.assertEqual(facts(full(source,memory=False)),[])

    def test_source_read_through_a_cell(self):
        row=full(H+'static const char *name;\nstatic void sink(char *o){memcpy(o,name,32);}\nvoid f(char *o){name="root";sink(o);}')
        found=facts(row)
        self.assertEqual([(f["kind"],f["tier"],f["through_memory"]) for f in found],[("read_exceeds","must",True)])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class CallTargetTests(unittest.TestCase):
    def test_unprototyped_declaration_binds_like_a_direct_call(self):
        rows=contexts(H+'void sink();\nvoid f(void){char small[10];sink(small);}\nvoid sink(char *d){memcpy(d,T,50);}')
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])

    def test_mismatched_arguments_do_not_bind(self):
        for call in ('sink();','sink(1L);'):
            with self.subTest(call=call):
                rows=contexts(H+'void sink();\nvoid f(void){char small[10];small[0]=0;%s}\nvoid sink(char *d){memcpy(d,T,50);}'%call)
                self.assertEqual([c for c in rows if c["callers"]],[])
                self.assertFalse(over(rows))

    def linked(self,call):
        """The sink is defined in another unit and declared without a prototype here."""
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp)/"a.c").write_text('void sink();\nvoid f(void){char small[10];small[0]=0;%s}\n'%call)
            (Path(tmp)/"b.c").write_text(H+'void sink(char *d){memcpy(d,T,50);}\n')
            row=check(["a.c","b.c"],[],tmp,combined_counts=True)
            if row["status"]!="checked": raise AssertionError(row)
            return [c for s in row["calls"] for c in s["contexts"]]

    def test_call_into_another_unit_through_a_cast(self):
        rows=self.linked('sink(small);')
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])
        for call in ('sink();','sink(small,1);','sink(1L);'):
            with self.subTest(call=call):
                rows=self.linked(call)
                self.assertEqual([c for c in rows if c["callers"]],[])
                self.assertFalse(over(rows))

    def test_alias_of_a_definition(self):
        alias='static void real(char *d){memcpy(d,T,50);}\nvoid pub(char *d) __attribute__((alias("real")));\n'
        rows=contexts(H+alias+'void f(void){char small[10];pub(small);}')
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])
        weak='static void real(char *d){memcpy(d,T,50);}\nvoid pub(char *d) __attribute__((weak,alias("real")));\n'
        rows=contexts(H+weak+'void f(void){char small[10];pub(small);}')
        self.assertEqual([c for c in rows if c["callers"]],[])

    def test_constant_function_table(self):
        table='static void h(char *d){memcpy(d,T,50);}\nstatic void k(char *d){(void)d;}\nstatic void (*const table[2])(char *)={k,h};\n'
        rows=contexts(H+table+'void f(void){char small[10];table[1](small);}')
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])
        rows=contexts(H+table+'void f(void){char small[10];table[0](small);}')
        self.assertFalse(over(rows))
        rows=contexts(H+table+'void f(int i){char small[10];table[i](small);}')
        self.assertFalse(over(rows))

    def test_mutable_function_cell(self):
        cell='static void h(char *d){memcpy(d,T,50);}\nstatic void (*hook)(char *);\n'
        rows=contexts(H+cell+'void f(void){char small[10];hook=h;hook(small);}')
        self.assertTrue(over(rows))
        for body in ('hook=h;ext0();hook(small);','if(cond())hook=h;hook(small);','hook(small);'):
            with self.subTest(body=body):
                self.assertFalse(over(contexts(H+cell+'void f(void){char small[10];%s}'%body)))


CXX=('#include <cstring>\n#include <cstdlib>\nstatic const char T[200]="x";\n')


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class CxxMemoryTests(unittest.TestCase):
    BASE=CXX+('struct Base{virtual void act(char *d) const=0;virtual ~Base(){}};\n'
              'struct Small:Base{void act(char *d) const{std::memcpy(d,T,50);}};\n'
              'struct Other:Base{void act(char *d) const{(void)d;}};\n')

    def test_virtual_call_on_an_object_built_here(self):
        rows=contexts(self.BASE+'void f(){char small[10];Small s;const Base &b=s;b.act(small);}',".cpp")
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])
        self.assertFalse(over(contexts(self.BASE+'void f(){char small[10];Other o;const Base &b=o;b.act(small);}',".cpp")))

    def test_virtual_call_on_an_object_of_unknown_type(self):
        rows=contexts(self.BASE+'void use(const Base &b,char *d){b.act(d);}\nvoid f(){char roomy[100];Small s;use(s,roomy);}',".cpp")
        self.assertFalse(over(rows))
        rows=contexts(self.BASE+'void use(const Base &b,char *d){b.act(d);}\nvoid f(){char small[10];Small s;use(s,small);}',".cpp")
        self.assertEqual([c for c in rows if c["callers"]],[])

    HOLD=CXX+'struct Holder{char *d;Holder(char *x):d(x){}~Holder(){std::memcpy(d,T,50);}};\n'

    def test_member_set_by_the_constructor_and_used_by_the_destructor(self):
        rows=contexts(self.HOLD+'void f(){char small[10];Holder h(small);}',".cpp")
        self.assertEqual(stored(rows),[10])
        self.assertTrue(over(rows))
        self.assertFalse(over(contexts(self.HOLD+'void f(){char roomy[100];Holder h(roomy);}',".cpp")))
        # A heap object: the constructor is invoked, the destructor runs in delete.
        rows=contexts(self.HOLD+'void f(){char small[10];Holder *h=new Holder(small);delete h;}',".cpp")
        self.assertEqual(stored(rows),[10])
        self.assertTrue(over(rows))

    def test_reference_out_parameter(self):
        rows=contexts(CXX+'static void fill(char *&out){out=(char *)std::malloc(10);}\nvoid f(){char *p;fill(p);std::memcpy(p,T,50);std::free(p);}',".cpp")
        self.assertEqual(stored(rows),[10])
        self.assertTrue(over(rows))
        rows=contexts(CXX+'static void fill(char *&out){out=(char *)std::malloc(100);}\nvoid f(){char *p;fill(p);std::memcpy(p,T,50);std::free(p);}',".cpp")
        self.assertFalse(over(rows))

    def test_escaped_object_is_not_devirtualised(self):
        rows=contexts(self.BASE+'extern void ext(Base *);\nvoid f(){char small[10];Small s;ext(&s);const Base &b=s;b.act(small);}',".cpp")
        self.assertEqual([c for c in rows if c["callers"]],[])

    def test_invoked_callee_is_a_caller_context(self):
        guard='struct Guard{~Guard();};\nstatic void put(char *d){std::memcpy(d,T,50);}\n'
        rows=contexts(CXX+guard+'void f(){Guard g;char small[10];put(small);}',".cpp")
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])

    def test_inline_function_is_a_caller_context(self):
        rows=contexts(CXX+'inline void put(char *d){std::memcpy(d,T,50);}\nvoid f(){char small[10];put(small);}',".cpp")
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(10,True)])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class ReloadedBaseLoopTests(unittest.TestCase):
    KEEP='static void touch(char **pp){(void)pp;}\n'

    def test_base_read_from_a_cell_in_every_iteration(self):
        body='void f(void){char a[%d];char *p=a;char **pp=&p;touch(pp);for(int i=0;i<50;i++)(*pp)[i]=0;}'
        self.assertEqual(loop_flags(H+self.KEEP+body%10),[True])
        self.assertEqual(loop_flags(H+self.KEEP+body%100),[False])
        row=full(H+self.KEEP+body%10)
        self.assertEqual([(f["kind"],f["tier"],f["through_memory"]) for f in facts(row)],[("loop_write_exceeds","must",True)])
        self.assertTrue(all(r["reloaded_base"] for r in row["loops"] if r["access"]=="store"))

    def test_base_that_moves_inside_the_loop_abstains(self):
        self.assertEqual(loop_flags(H+self.KEEP+'void f(void){char a[10];char *p=a;char **pp=&p;touch(pp);for(int i=0;i<50;i++){(*pp)[i]=0;*pp=*pp+1;}}'),[False])
        self.assertEqual(loop_flags(H+self.KEEP+'void f(void){char a[10];char *p=a;char **pp=&p;touch(pp);for(int i=0;i<50;i++){(*pp)[i]=0;ext(pp);}}'),[])

    def test_global_base_and_out_parameter(self):
        rows=loop_flags(H+'static char *g;\nstatic void fill(void){for(int i=0;i<50;i++)g[i]=0;}\nvoid f(void){char a[10];g=a;fill();}')
        self.assertEqual(sorted(rows),[False,True])
        rows=loop_flags('#include <cstdlib>\nstatic void make(char *&d){d=new char[10];}\nvoid f(){char *d;make(d);for(int i=0;i<50;i++)d[i]=0;}',suffix=".cpp")
        self.assertEqual(rows,[True])

    def test_plain_loops_are_not_marked_reloaded(self):
        row=full(H+'void f(void){char a[10];for(int i=0;i<50;i++)a[i]=0;}')
        self.assertEqual([(r["reloaded_base"],c["exceeds"],bool(c.get("through_memory"))) for r in row["loops"] for c in r["contexts"]],[(False,True,False)])

    def test_start_before_the_object(self):
        self.assertEqual(loop_flags(H+self.KEEP+'void f(void){char a[16];char *p=a-8;char **pp=&p;touch(pp);for(int i=0;i<4;i++)(*pp)[i]=0;}',"before_start"),[True])
        self.assertEqual(loop_flags(H+self.KEEP+'void f(void){char a[16];char *p=a+8;char **pp=&p;touch(pp);for(int i=1;i<=4;i++)(*pp)[-i]=0;}',"before_start"),[False])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class StoredGuardTests(unittest.TestCase):
    """A capacity kept next to its pointer guards the transfer: the same cells are read for the branch."""
    B='struct buf{char *data;size_t cap;};\n'
    USE='if(b.cap>=32)memcpy(b.data,T,32);}'

    def test_guard_on_a_stored_capacity_is_folded(self):
        for body in ('void f(void){char small[8];struct buf b;b.data=small;b.cap=sizeof small;if(cond())puts("x");',
                     'static void init(struct buf *b,char *d,size_t n){b->data=d;b->cap=n;}\nvoid f(void){char small[8];struct buf b;init(&b,small,sizeof small);',
                     'void f(void){char small[8],mid[16];struct buf b;if(cond()){b.data=small;b.cap=8;}else{b.data=mid;b.cap=16;}',
                     'void f(size_t *p){char small[8];struct buf b;b.data=small;b.cap=sizeof small;*p=64;if(cond())puts("x");'):
            with self.subTest(body=body):
                row=full(H+self.B+body+self.USE)
                self.assertEqual(facts(row),[])
                self.assertEqual([bool(s.get("ir_unreachable")) for s in row["sites"] if s["api"]=="memcpy"],[True])

    def test_same_guard_on_joined_values(self):
        # The SSA form of the same pattern: each (pointer, capacity) pair fails the test.
        row=full(H+'void f(void){char small[8],mid[16];char *d;size_t cap;if(cond()){d=small;cap=8;}else{d=mid;cap=16;}if(cap>=32)memcpy(d,T,32);}')
        self.assertEqual(facts(row),[])
        row=full(H+'void f(void){char small[8],mid[16];char *d;size_t cap;if(cond()){d=small;cap=8;}else{d=mid;cap=48;}if(cap>=32)memcpy(d,T,32);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})
        # A value that changes in a loop has no finite set.
        row=full(H+'void f(void){char small[8];size_t cap=8;while(cond())cap=cap*2;if(cap>=32)memcpy(small,T,32);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_guard_through_a_getter(self):
        room='static size_t room(const struct buf *b){return b->cap;}\nstatic size_t left(const struct buf *b,size_t used){return b->cap-used;}\n'
        for test in ('room(&b)>=32','left(&b,4)>=28','room(&b)<32?0:1'):
            with self.subTest(test=test):
                row=full(H+self.B+room+'void f(void){char small[8];struct buf b;b.data=small;b.cap=sizeof small;if(cond())puts("x");if(%s)memcpy(b.data,T,32);}'%test)
                self.assertEqual(facts(row),[])
        # The getter reports enough room, or its argument is not known: the claim stays.
        for body in ('void f(void){char small[8];struct buf b;b.data=small;b.cap=64;if(room(&b)>=32)memcpy(b.data,T,32);}',
                     'void f(size_t used){char small[8];struct buf b;b.data=small;b.cap=40;if(left(&b,used)>=32)memcpy(b.data,T,32);}'):
            with self.subTest(body=body):
                self.assertEqual({f["tier"] for f in facts(full(H+self.B+room+body))},{"must"})

    def test_guard_that_passes_keeps_the_claim(self):
        for body,capacity in (('void f(void){char small[8];struct buf b;b.data=small;b.cap=64;if(cond())puts("x");',8),
                              ('void f(void){char small[8],mid[16];struct buf b;if(cond()){b.data=small;b.cap=8;}else{b.data=mid;b.cap=48;}',16),
                              ('void f(void){char small[8];struct buf b;b.data=small;b.cap=8;if(cond())b.cap=64;',8)):
            with self.subTest(body=body):
                row=full(H+self.B+body+self.USE)
                self.assertEqual({f["tier"] for f in facts(row)},{"must"})
                self.assertEqual(stored([c for s in row["calls"] for c in s["contexts"]]),[capacity])

    def test_guard_in_the_caller_removes_the_frame(self):
        fill='static void fill32(char *d){memcpy(d,T,32);}\n'
        row=full(H+self.B+fill+'void f(void){char small[8];struct buf b;b.data=small;b.cap=sizeof small;if(cond())puts("x");if(b.cap>=32)fill32(b.data);}')
        self.assertEqual(facts(row),[])
        row=full(H+self.B+fill+'void f(void){char small[8];struct buf b;b.data=small;b.cap=64;if(cond())puts("x");if(b.cap>=32)fill32(b.data);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_constant_global_field(self):
        row=full(H+self.B+'static const struct buf fixed={0,8};\nvoid f(void){char small[8];if(fixed.cap>=32)memcpy(small,T,32);}')
        self.assertEqual(facts(row),[])
        row=full(H+self.B+'static const struct buf fixed={0,64};\nvoid f(void){char small[8];if(fixed.cap>=32)memcpy(small,T,32);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_capacity_that_unknown_code_may_change_is_not_folded(self):
        for body in ('extern void grow(struct buf *);\nvoid f(void){char small[8];struct buf b;b.data=small;b.cap=8;grow(&b);',
                     'static struct buf b;\nvoid f(void){static char small[8];b.data=small;b.cap=8;ext0();',
                     'static struct buf b;\nvoid f(void){static char small[8];b.data=small;if(cond())b.cap=8;'):
            with self.subTest(body=body):
                row=full(H+self.B+body+self.USE)
                self.assertEqual([bool(s.get("ir_unreachable")) for s in row["sites"] if s["api"]=="memcpy"],[False])

    def test_length_guard_on_a_string_kept_in_a_cell(self):
        keep='static void touch(const char **pp){(void)pp;}\n'
        guarded=H+keep+'void f(char *o){const char *s="root";touch(&s);if(strlen(s)>=32)memcpy(o,s,32);else strcpy(o,s);}'
        # The memory walk on its own (string contents off): the guard excludes the origin.
        rows=contexts(guarded,strings=False)
        self.assertFalse(rows[0]["read_exceeds"])
        self.assertTrue(rows[0]["source_length_guard_excludes_origins"])
        # With string contents (stage "strings") the guard folds: the call never runs at all.
        row=full(guarded)
        self.assertEqual([c for s in row["calls"] for c in s["contexts"]],[])
        self.assertEqual([s["status"] for s in row["calls"]],["unreachable_site"])
        self.assertEqual(facts(row),[])
        rows=contexts(H+keep+'void f(char *o){const char *s="root";touch(&s);if(strlen(s)<32)memcpy(o,s,32);}')
        self.assertTrue(rows[0]["read_exceeds"])
        self.assertTrue(rows[0]["source_through_memory"])


@unittest.skipUnless(TOOL.is_file(),"build/call-extents-joins not built")
class GuardHelperTests(unittest.TestCase):
    """A call that cannot return for the arguments it is given ends the path like a call that never returns."""
    B='struct buf{char *data;size_t cap;};\nstatic void die(const char *m){fputs(m,stderr);exit(1);}\n'
    NEED=B+('static void need(struct buf *b,size_t n){if(b->cap<n)die("small");}\n'
            'static void need2(size_t cap,size_t n){if(cap<n)die("small");}\n'
            'static void ensure(struct buf *b,size_t n){need(b,n);}\n')
    INIT='char small[8];struct buf b;b.data=small;b.cap=sizeof small;'

    def test_site_behind_a_guard_that_exits_for_this_capacity(self):
        for body in ('void f(void){'+self.INIT+'need(&b,32);memcpy(b.data,T,32);}',
                     'void f(void){char small[8];need2(sizeof small,32);memcpy(small,T,32);}',
                     'void f(void){'+self.INIT+'ensure(&b,32);memcpy(b.data,T,32);}',
                     'void f(void){'+self.INIT+'if(cond())puts("x");need(&b,32);for(int i=0;i<32;i++)b.data[i]=0;}'):
            with self.subTest(body=body):
                row=full(H+self.NEED+body)
                self.assertEqual(facts(row),[])
                self.assertTrue(all(s.get("ir_unreachable") for s in row["sites"] if s["api"]=="memcpy" and s["line"]>14))
                # The call that was judged not to return is listed for audit.
                self.assertEqual([g[1] for g in row["guard_stops"]],[15])

    def test_guard_that_lets_this_call_through_keeps_the_claim(self):
        for body in ('void f(void){char small[8];struct buf b;b.data=small;b.cap=64;need(&b,32);memcpy(b.data,T,32);}',
                     'void f(void){'+self.INIT+'need(&b,8);memcpy(b.data,T,32);}',
                     'void f(size_t n){char small[8];need2(n,32);memcpy(small,T,32);}',
                     'void f(void){char small[8];need2(64,32);memcpy(small,T,32);}'):
            with self.subTest(body=body):
                row=full(H+self.NEED+body)
                self.assertEqual({f["tier"] for f in facts(row)},{"must"})
                self.assertEqual(row["guard_stops"],[])

    def test_helpers_that_are_no_such_guard(self):
        for helper in ('static void note(size_t cap,size_t n){if(cap<n)puts("small");}\n',
                       'static void note(size_t cap,size_t n){if(cap<n&&cond())die("small");}\n',
                       '__attribute__((weak)) void note(size_t cap,size_t n){if(cap<n)die("small");}\n',
                       'extern void note(size_t cap,size_t n);\n'):
            with self.subTest(helper=helper):
                row=full(H+self.B+helper+'void f(void){char small[8];note(sizeof small,32);memcpy(small,T,32);}')
                self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_call_behind_the_guard_donates_no_caller_frame(self):
        fill='static void fill(char *d){memcpy(d,T,32);}\n'
        rows=contexts(H+self.NEED+fill+'void f(void){char small[8];need2(sizeof small,32);fill(small);}')
        self.assertEqual([c for c in rows if c["callers"]],[])
        self.assertFalse(over(rows))
        rows=contexts(H+self.NEED+fill+'void f(void){char small[8];need2(64,32);fill(small);}')
        self.assertEqual([(c["allocation_remaining"],c["exceeds"]) for c in rows if c["callers"]],[(8,True)])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class MemoryScoringTests(unittest.TestCase):
    """The Juliet scorer says which hits exist only through a memory cell."""
    CELL=('#include <string.h>\nstatic const char T[64]="t";\nstatic char *cell;\n#ifndef OMITBAD\n'
          'static void bad_sink(void){memcpy(cell,T,50);}\nvoid bad(void){char small[10];cell=small;bad_sink();}\n#endif\n'
          '#ifndef OMITGOOD\nstatic void good_sink(void){memcpy(cell,T,50);}\nvoid good(void){char roomy[100];cell=roomy;good_sink();}\n#endif\n')
    PLAIN=('#include <string.h>\nstatic const char T[64]="t";\n#ifndef OMITBAD\n\nvoid bad(void){char small[10];memcpy(small,T,50);}\n#endif\n'
           '#ifndef OMITGOOD\nvoid good(void){char roomy[100];memcpy(roomy,T,50);}\n#endif\n')

    def score(self,name,source,**extra):
        with tempfile.TemporaryDirectory() as tmp:
            suite=Path(tmp).resolve()
            (suite/"testcasesupport").mkdir()
            (suite/name).write_text(source)
            return scorer.one((name,121,[str(suite/name)],[(name,5,121)]),suite,call_extents_joins.check,dict(loops=True,**extra))

    def test_hit_through_a_cell_is_marked(self):
        row=self.score("CWE121_Stack__cell_memcpy_45.c",self.CELL)
        self.assertEqual((row["bad"]["warn"],row["bad"]["flaw_only_through_memory"],row["bad"]["kind_matches_cwe"]),(True,True,True))
        self.assertEqual((row["good"]["warn"],row["good"]["warn_subobject"],row["good"]["warn_potential"]),(False,False,False))
        self.assertEqual(scorer.count([row])["bad_at_flaw_only_through_memory"],1)
        # Without the memory rules the case is a miss, not a different warning.
        off=self.score("CWE121_Stack__cell_memcpy_45.c",self.CELL,memory=False)
        self.assertEqual((off["bad"]["warn"],off["bad"]["warned"],off["good"]["warn"]),(False,[],False))

    def test_plain_hit_is_not_marked(self):
        row=self.score("CWE121_Stack__plain_memcpy_01.c",self.PLAIN)
        self.assertEqual((row["bad"]["warn"],row["bad"]["flaw_only_through_memory"]),(True,False))
        self.assertEqual(scorer.count([row])["bad_at_flaw_only_through_memory"],0)


if __name__=="__main__":
    unittest.main()
