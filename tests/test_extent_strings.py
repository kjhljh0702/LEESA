"""String copy calls and must string-length facts (call_extents_joins, stage "strings").

Rules under test (extent_strings.h, call_extents_joins.py):
  R0  recognition by name, exact prototype and element width;
  R1  written / read extents of strcpy, strncpy, strcat, strncat and the wide
      block transfers, from lower bounds of the string lengths;
  R2  verdicts per calling context: exceeds, write_before_start,
      dest_access_before_start, read_before_start, read_exceeds;
  F   one length-fact engine: a forward must-dataflow over the bytes of one
      object; exact lengths feed memcpy/memmove counts, sprintf/snprintf "%s"
      and loop trip counts;
  G   a claim that rests on string contents needs the site to be reached
      whatever memory holds ("facts_usable");
  P   lengths that hold only where the string was written at all give
      "potential" facts, never "must".
Each precondition has a negative control: the checker must abstain there.
"""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"benchmarks"))
import call_extents_joins
from call_extents_joins import AST, TOOL, check, facts, string_extents
import debian_extent_joins
import juliet_buffer_full as scorer

H=('#include <string.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <wchar.h>\n#include <setjmp.h>\n'
   'extern int cond(void);\nextern void ext(char *);\nextern void ext0(void);\nextern void note(const char *);\n'
   'extern int fits(const char *,size_t);\nextern char *other(void);\nextern int flag;\nchar *g_ptr;size_t g_len;\n')
# A 100-byte buffer holding a 99-character string, and a 50-byte destination.
LONG='char b[100],d[50];memset(b,\'A\',99);b[99]=0;'
WIDE='wchar_t b[100],d[50];wmemset(b,L\'A\',99);b[99]=0;'


def full(source,suffix=".c",flags=(),**options):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/("a"+suffix)).write_text(source)
        options.setdefault("combined_counts",True)
        options.setdefault("loops",True)
        row=check(["a"+suffix],["-w",*flags],tmp,with_sites=True,**options)
        if row["status"] not in ("checked","no_ast_candidate"): raise AssertionError(row)
        return row


def kinds(source,tier="must",origin=None,**options):
    """Sorted fact kinds of one tier (of one origin: ast, call, loop, string)."""
    return sorted({f["kind"] for f in facts(full(source,**options)) if f["tier"]==tier and origin in (None,f["origin"])})


def body(text,tier="must",origin=None,**options):
    return kinds(H+"void f(void){"+text+"}\n",tier,origin,**options)


def records(source,**options):
    return full(source,**options)["strings"]


def record(text,**options):
    rows=records(H+"void f(void){"+text+"}\n",**options)
    if len(rows)!=1: raise AssertionError(rows)
    return rows[0]


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class ExtentFormulaTests(unittest.TestCase):
    def test_written_and_read_elements_per_kind(self):
        self.assertEqual(string_extents("c",None,7,0),(8,8))
        self.assertEqual(string_extents("n",99,0,0),(99,1))
        self.assertEqual(string_extents("n",99,150,0),(99,99))
        self.assertEqual(string_extents("n",None,150,0),(None,0))
        self.assertEqual(string_extents("a",None,7,6),(14,8))
        # strncat: at most n source elements, then always one terminator; never n+1.
        self.assertEqual(string_extents("A",100,99,0),(100,100))
        self.assertEqual(string_extents("A",100,150,0),(101,100))
        self.assertEqual(string_extents("A",None,150,3),(4,0))
        self.assertEqual(string_extents("m",12,0,0),(12,12))
        self.assertEqual(string_extents("m",None,0,0),(None,0))


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class StringCopyTests(unittest.TestCase):
    def test_counted_copy_longer_than_the_destination(self):
        r=record('char d[50],s[100];s[0]=0;strncpy(d,s,99);')
        self.assertEqual((r["api"],r["kind"],r["width"]),("strncpy","n",1))
        c=r["contexts"][0]
        self.assertEqual((c["count"],c["written_elements"],c["exceeds"],c["tier"]),(99,99,True,"must"))
        # Exactly the capacity is no overflow (a missing terminator is another defect).
        self.assertEqual(body('char d[50],s[100];s[0]=0;strncpy(d,s,50);'),[])

    def test_wide_count_given_in_bytes(self):
        r=record('wchar_t d[50],s[10];s[0]=0;wcsncpy(d,s,sizeof d);')
        self.assertEqual((r["width"],r["contexts"][0]["count"],r["contexts"][0]["exceeds"]),(4,200,True))
        self.assertEqual(body('wchar_t d[50],s[10];s[0]=0;wcsncpy(d,s,50);'),[])

    def test_copy_of_a_string_longer_than_the_destination(self):
        self.assertEqual(body(LONG+'stpcpy(d,b);',origin="string"),["exceeds"])
        self.assertEqual(body('wchar_t d[4];wcscpy(d,L"abcdefg");'),["exceeds"])
        self.assertEqual(body(WIDE+'wcscpy(d,b);'),["exceeds"])
        # 49 characters and the terminator fit 50 bytes exactly.
        self.assertEqual(body('char b[100],d[50];memset(b,\'A\',49);b[49]=0;strcpy(d,b);'),[])
        self.assertEqual(body('wchar_t d[8];wcscpy(d,L"abcdefg");'),[])

    def test_append_counts_the_destination_string(self):
        r=record('char d[8];memset(d,\'x\',6);d[6]=0;strcat(d,"ab");')
        c=r["contexts"][0]
        self.assertEqual((c["dest_length"]["min"],c["source_length"]["min"],c["written_elements"],c["exceeds"]),(6,2,9,True))
        self.assertEqual(body('char d[9];memset(d,\'x\',6);d[6]=0;strcat(d,"ab");'),[])
        # An unknown destination length counts as 0.
        self.assertEqual(body('char d[8];d[0]=0;strcat(d,"abcdefg");'),[])
        self.assertEqual(body('char d[8];d[0]=0;strcat(d,"abcdefgh");'),["exceeds"])

    def test_counted_append_writes_the_terminator_beyond_the_count(self):
        self.assertEqual(body('char d[100],s[200];d[0]=0;memset(s,\'C\',150);s[150]=0;strncat(d,s,sizeof d);'),["exceeds"])
        self.assertEqual(body('char d[100],s[200];d[0]=0;memset(s,\'C\',150);s[150]=0;strncat(d,s,sizeof d-1);'),[])
        # A source shorter than the count bounds the write.
        self.assertEqual(body('char d[100],s[100];d[0]=0;memset(s,\'C\',99);s[99]=0;strncat(d,s,100);'),[])
        self.assertEqual(body('char d[10];d[0]=0;strncat(d,"0123456789abc",10);'),["exceeds"])
        self.assertEqual(body('char d[11];d[0]=0;strncat(d,"0123456789abc",10);'),[])

    def test_wide_block_transfer(self):
        self.assertEqual(body('wchar_t d[8],s[16];s[0]=0;wmemcpy(d,s,9);'),["exceeds"])
        self.assertEqual(body('wchar_t d[8],s[16];s[0]=0;wmemmove(d,s,8);'),[])
        self.assertEqual(body('wchar_t d[32],s[8];s[0]=0;wmemcpy(d,s,9);'),["read_exceeds"])

    def test_destination_before_its_object(self):
        self.assertEqual(body('char b[100];char *p=b-8;strcpy(p,"x");'),["write_before_start"])
        self.assertEqual(body('char *b=malloc(100);char s[10];if(!b)return;s[0]=0;strncpy(b-8,s,1);'),["write_before_start"])
        self.assertEqual(body('wchar_t b[10];wcscpy(b-2,L"x");'),["write_before_start"])
        # Nothing is written with a count of 0, and an offset that is taken back is no offset.
        self.assertEqual(body('char b[100],s[10];s[0]=0;strncpy(b-8,s,0);'),[])
        self.assertEqual(body('char b[100];char *p=b+8;strcpy(p-8,"x");'),[])

    def test_append_to_a_pointer_before_its_object_is_a_read_first(self):
        self.assertEqual(body('char b[100];b[0]=0;strcat(b-8,"x");'),["dest_access_before_start"])
        self.assertEqual(call_extents_joins.KIND_CLASS["dest_access_before_start"],"under_read")

    def test_source_before_its_object(self):
        self.assertEqual(body('char b[100],d[100];b[0]=0;strcpy(d,b-8);'),["read_before_start"])
        self.assertEqual(body('char b[100],d[100];b[0]=0;strncpy(d,b-8,4);'),["read_before_start"])
        self.assertEqual(body('char b[100],d[100];b[0]=0;strncpy(d,b-8,0);'),[])

    def test_source_that_is_not_terminated_inside_its_object(self):
        self.assertEqual(body('char s[8],d[64];memset(s,\'A\',8);strcpy(d,s);'),["read_exceeds"])
        self.assertEqual(body('char s[8],d[64];memset(s,\'A\',7);s[7]=0;strcpy(d,s);'),[])

    def test_claim_in_the_calling_context_only(self):
        source=H+('static void sink(wchar_t *d,const wchar_t *s){wcscpy(d,s);}\n'
                  'void big(void){wchar_t d[50],s[100];wmemset(s,L\'C\',99);s[99]=0;sink(d,s);}\n'
                  'void small(void){wchar_t d[50],s[100];wmemset(s,L\'C\',9);s[9]=0;sink(d,s);}\n')
        r=records(source)[0]
        verdict={len(c["callers"]) and c["callers"][0][1]:c["exceeds"] for c in r["contexts"]}
        self.assertEqual(verdict,{0:False,15:True,16:False})

    def test_two_origins_give_no_length_and_the_larger_capacity(self):
        self.assertEqual(body('char d[8];strcpy(d,flag?"ab":"a very long literal string");'),[])
        self.assertEqual(body('char a[4],c[64];char *d=flag?a:c;strcpy(d,"0123456789");'),[])
        r=record(LONG+'char *q=b;if(flag)q=other();strcpy(d,q);')
        self.assertNotIn("source_length",r["contexts"][0])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class RecognitionTests(unittest.TestCase):
    def test_checked_variants_are_the_same_calls(self):
        source=H+('extern char *__strcpy_chk(char *,const char *,size_t);\n'
                  'extern char *__strncat_chk(char *,const char *,size_t,size_t);\n'
                  'void f(void){char d[4];__strcpy_chk(d,"abcdefg",4);}\n'
                  'void g(void){char d[10];d[0]=0;__strncat_chk(d,"0123456789abc",10,10);}\n')
        rows=records(source)
        self.assertEqual([(r["api"],r["kind"],r["contexts"][0]["exceeds"]) for r in rows],
                         [("__strcpy_chk","c",True),("__strncat_chk","A",True)])

    def test_a_function_defined_in_the_program_is_not_the_library_one(self):
        source=('typedef unsigned long size_t;\n'
                'char *strcpy(char *d,const char *s){return d;}\n'
                'void f(void){char d[4];strcpy(d,"abcdefg");}\n')
        self.assertEqual(records(source,flags=["-fno-builtin"]),[])

    def test_no_builtin_and_wrong_prototype_are_not_recognised(self):
        self.assertEqual(records(H+'void f(void){wchar_t d[4];wcscpy(d,L"abcdefg");}\n',flags=["-fno-builtin"]),[])
        source='extern int wcscpy(char *,const char *);\nvoid f(void){char d[4];wcscpy(d,"abcdefg");}\n'
        self.assertEqual(records(source),[])

    def test_element_width_is_the_module_wchar_size(self):
        source=H+'void f(void){wchar_t d[4];wcscpy(d,L"abcdefg");}\nvoid g(void){wchar_t d[8];wcscpy(d,L"abcdefg");}\n'
        rows=records(source,flags=["-fshort-wchar"])
        self.assertEqual([(r["width"],r["contexts"][0]["exceeds"]) for r in rows],[(2,True),(2,False)])

    def test_plain_name_of_a_checked_variant(self):
        self.assertEqual(call_extents_joins.plain_name("__strncpy_chk"),"strncpy")
        self.assertEqual(call_extents_joins.plain_name("wcscpy"),"wcscpy")


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class LengthFactTests(unittest.TestCase):
    """The engine: what keeps a length, and every way to lose it."""
    def length(self,text):
        c=record(text)["contexts"][0]
        f=c.get("source_length")
        return (f["min"],f["exact"]) if f else None

    def test_fill_and_terminator_give_an_exact_length(self):
        self.assertEqual(self.length(LONG+'strcpy(d,b);'),(99,True))
        self.assertEqual(self.length(WIDE+'wcscpy(d,b);'),(99,True))
        self.assertEqual(self.length('char b[100]="0123456789",d[50];strcpy(d,b);'),(10,True))
        self.assertEqual(self.length('wchar_t b[11]=L"0123456789",d[50];wcscpy(d,b);'),(10,True))
        self.assertEqual(self.length('char d[50];strcpy(d,"0123456789"+3);'),(7,True))

    def test_a_missing_terminator_gives_a_lower_bound(self):
        self.assertEqual(self.length('char b[8],d[50];memset(b,\'A\',8);strcpy(d,b);'),(8,False))
        self.assertEqual(self.length('char b[100],d[50];memset(b,\'A\',20);strcpy(d,b);'),(20,False))

    def test_an_earlier_terminator_wins(self):
        self.assertEqual(self.length(LONG+'b[10]=0;strcpy(d,b);'),(10,True))
        self.assertEqual(self.length(LONG+'char *q=b+5;*q=0;strcpy(d,b);'),(5,True))
        self.assertEqual(self.length(LONG+'memset(b+20,0,4);strcpy(d,b);'),(20,True))
        self.assertEqual(self.length(LONG+'memcpy(b,"hi",3);strcpy(d,b);'),(2,True))
        self.assertEqual(self.length(LONG+'strcpy(d,b+60);'),(39,True))

    def test_wide_elements_are_scanned_bytewise(self):
        # A zeroed low byte of 'A' makes element 10 zero; one zero byte elsewhere does not.
        self.assertEqual(self.length(WIDE+'((char*)b)[40]=0;wcscpy(d,b);'),(10,True))
        self.assertEqual(self.length(WIDE+'((char*)b)[41]=0;wcscpy(d,b);'),(99,True))

    def test_a_store_at_an_unknown_index_or_of_an_unknown_value(self):
        self.assertIsNone(self.length('int i=cond();'+LONG+'b[i]=0;strcpy(d,b);'))
        self.assertEqual(self.length('char c=(char)cond();'+LONG+'b[7]=c;strcpy(d,b);'),(7,False))
        self.assertEqual(self.length('volatile char v[100];char d[50];memset((char*)v,\'A\',99);v[99]=0;v[3]=0;strcpy(d,(char*)v);'),(3,False))

    def test_paths_that_disagree(self):
        self.assertEqual(self.length(LONG+'if(cond())b[10]=0;strcpy(d,b);'),(10,False))
        self.assertIsNone(self.length('char b[100],d[50];b[0]=0;if(flag){memset(b,\'A\',99);b[99]=0;}strcpy(d,b);'))
        self.assertEqual(self.length('char b[100],d[50];if(flag){memset(b,\'A\',99);b[99]=0;}else{memset(b,\'A\',9);b[9]=0;}strcpy(d,b);'),(9,False))

    def test_a_loop_that_rewrites_the_string(self):
        self.assertIsNone(self.length('char b[100],d[50];for(int i=0;i<3;i++){memset(b,\'C\',99);b[99]=0;b[i]=0;}strcpy(d,b);'))
        # After a loop that runs at least once only the loop's own writes count.
        self.assertEqual(self.length('char b[100],d[50];b[0]=0;for(int i=0;i<1;i++){memset(b,\'C\',99);b[99]=0;}strcpy(d,b);'),(99,True))

    def test_library_writes_into_the_string_make_it_unknown(self):
        rows=records(H+'void f(void){'+LONG+'strcpy(b,"short");strcpy(d,b);}\n')
        self.assertNotIn("source_length",rows[1]["contexts"][0])
        rows=records(H+'void f(void){'+LONG+'strcat(b+40,"x");strcpy(d,b);}\n')
        self.assertEqual(rows[1]["contexts"][0]["source_length"],{"min":40,"exact":False})

    def test_an_unknown_call_that_receives_the_buffer(self):
        self.assertIsNone(self.length(LONG+'ext(b);strcpy(d,b);'))
        self.assertIsNone(self.length(LONG+'ext(b+50);strcpy(d,b);'))
        # A call that cannot know the address changes nothing.
        self.assertEqual(self.length(LONG+'ext0();strcpy(d,b);'),(99,True))
        self.assertEqual(self.length(LONG+'ext(d);strcpy(d,b);'),(99,True))

    def test_an_escaped_address_is_exposed_to_calls_and_unknown_stores(self):
        self.assertIsNone(self.length(LONG+'g_ptr=b;ext0();strcpy(d,b);'))
        self.assertIsNone(self.length(LONG+'char *slot[1];slot[0]=b;ext((char*)slot);strcpy(d,b);'))
        source=H+'void f(char *q){'+LONG+'g_ptr=b;*q=0;strcpy(d,b);}\n'
        self.assertNotIn("source_length",records(source)[0]["contexts"][0])
        # Before the escape a foreign pointer cannot point into the buffer.
        source=H+'void f(char *q){'+LONG+'*q=0;strcpy(d,b);}\n'
        self.assertEqual(records(source)[0]["contexts"][0]["source_length"],{"min":99,"exact":True})
        # An escape does not hide writes to other objects.
        self.assertEqual(self.length(LONG+'char o[4];g_ptr=b;o[0]=0;strcpy(d,b);'),(99,True))

    def test_walked_callees(self):
        cut=H+'static void cut(char *s){s[5]=0;}\nstatic void leave(char *s){(void)s;}\n'
        self.assertEqual(records(cut+'void f(void){'+LONG+'cut(b);strcpy(d,b);}\n')[0]["contexts"][0]["source_length"],{"min":5,"exact":True})
        self.assertEqual(records(cut+'void f(void){'+LONG+'leave(b);strcpy(d,b);}\n')[0]["contexts"][0]["source_length"],{"min":99,"exact":True})
        fill=H+'static void fill(char *s){memset(s,\'C\',9);s[9]=0;}\n'
        self.assertEqual(records(fill+'void f(void){'+LONG+'fill(b);strcpy(d,b);}\n')[0]["contexts"][0]["source_length"],{"min":9,"exact":True})
        twice=H+'static void two(char *s,char *q){q[0]=0;}\n'
        self.assertEqual(records(twice+'void f(void){'+LONG+'two(b,b+10);strcpy(d,b);}\n')[0]["contexts"][0]["source_length"],{"min":10,"exact":True})
        # A callee that never returns ends the path.
        stop=H+'static void stop(char *s){s[1]=0;exit(1);}\n'
        self.assertEqual(records(stop+'void f(void){'+LONG+'if(flag)stop(b);strcpy(d,b);}\n')[0]["contexts"][0]["source_length"],{"min":99,"exact":True})

    def test_a_pointer_kept_in_a_cell(self):
        source=H+('static char *cell;\nstatic void sink(void){char d[50];strcpy(d,cell);}\n'
                  'void f(void){char b[100];memset(b,\'A\',99);b[99]=0;cell=b;sink();}\n')
        rows=records(source)[0]["contexts"]
        self.assertEqual([c.get("source_length") for c in rows],[None,{"min":99,"exact":True}])
        self.assertEqual(kinds(source,origin="string"),["exceeds"])
        # The string is written through the cell as well.
        source=H+('struct box{char *p;};\nstatic void fill(struct box *x){memset(x->p,\'A\',99);x->p[99]=0;}\n'
                  'void f(void){char b[100],d[50];struct box x;x.p=b;fill(&x);strcpy(d,x.p);}\n')
        self.assertEqual(records(source)[0]["contexts"][0]["source_length"],{"min":99,"exact":True})

    def test_one_object_per_activation(self):
        # The same allocation site in a cycle stands for many objects.
        source=H+('void f(void){char d[50];for(int i=0;i<2;i++){char *p=malloc(100);if(!p)return;'
                  'memset(p,\'A\',99);p[99]=0;wchar_t x[2];(void)x;strcat(d,p);free(p);}}\n')
        self.assertNotIn("source_length",records(source)[0]["contexts"][0])
        source=H+('static char *mk(void){char *p=malloc(100);if(!p)exit(1);return p;}\n'
                  'void f(void){char d[50];char *p=mk(),*q=mk();memset(p,\'A\',99);p[99]=0;memset(q,\'A\',9);q[9]=0;strcpy(d,q);}\n')
        self.assertNotIn("source_length",records(source)[0]["contexts"][0])

    def test_heap_objects(self):
        self.assertEqual(self.length('char d[50];char *p=malloc(100);if(!p)return;memset(p,\'A\',99);p[99]=0;strcpy(d,p);'),(99,True))
        self.assertIsNone(self.length('char d[50];char *p=calloc(100,1);if(!p)return;strcpy(d,p);'))
        # realloc keeps what the old block held: nothing is known.
        source=H+'void f(char *old){char d[50];char *p=realloc(old,100);if(!p)return;if(cond()){memset(p,\'A\',99);p[99]=0;}strcpy(d,p);}\n'
        self.assertNotIn("source_length",records(source)[0]["contexts"][0])
        self.assertEqual(kinds(source,"potential"),[])
        self.assertIsNone(self.length('char d[50];char *p=malloc(100);if(!p)return;memset(p,\'A\',99);p[99]=0;free(p);strcpy(d,p);'))

    def test_setjmp_and_inline_assembly_lose_everything(self):
        source=H+'jmp_buf env;\nvoid f(void){'+LONG+'if(setjmp(env)){strcpy(d,b);return;}b[3]=0;ext0();}\n'
        self.assertNotIn("source_length",records(source)[0]["contexts"][0])
        self.assertIsNone(self.length(LONG+'__asm__("nop");strcpy(d,b);'))

    def test_mutable_global_buffers_give_no_fact(self):
        source=H+'static char g[100];\nvoid f(void){char d[50];memset(g,\'A\',99);g[99]=0;strcpy(d,g);}\n'
        self.assertNotIn("source_length",records(source)[0]["contexts"][0])

    def test_oversized_objects_are_not_tracked(self):
        self.assertIsNone(self.length('char b[8192],d[50];memset(b,\'A\',99);b[99]=0;strcpy(d,b);'))


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class ReachedSiteTests(unittest.TestCase):
    """A length is used only where the site is reached whatever memory holds."""
    def usable(self,source,line=None):
        rows=[c for r in records(source) for c in r["contexts"] if line is None or (c["callers"] and c["callers"][0][1]==line)]
        return [c.get("facts_usable") for c in rows]

    def test_length_checks_in_front_of_the_copy(self):
        self.assertEqual(body(LONG+'if(strlen(b)<sizeof d)strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'if(strlen(b)>=sizeof d)return;strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'if(strlen(b)>=sizeof d)abort();strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'if(!fits(b,sizeof d))return;strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'size_t n=strlen(b);if(n<sizeof d)memcpy(d,b,n);'),[])
        self.assertEqual(body(WIDE+'if(wcslen(b)<50)wcscpy(d,b);'),[])

    def test_a_check_that_always_fails_makes_the_ast_site_unreachable(self):
        row=full(H+'void f(void){'+LONG+'if(strlen(b)>=sizeof d)abort();strcpy(d,b);}\n')
        site=[s for s in row["sites"] if s["api"]=="strcpy"][0]
        self.assertEqual((site["status"],site.get("ir_unreachable"),site.get("length_check_excludes")),("exceeds_capacity",True,True))
        self.assertEqual(facts(row),[])
        self.assertTrue(row["strings"][0]["never_runs"])
        # A check the string passes leaves the site alone.
        row=full(H+'void f(void){'+LONG+'if(strlen(b)>=200)abort();strcpy(d,b);}\n')
        self.assertFalse(row["strings"][0]["never_runs"])
        self.assertEqual(sorted({f["kind"] for f in facts(row)}),["ast_exceeds_capacity"])

    def test_checks_in_a_callee_or_in_front_of_the_call(self):
        put=H+'static void put(wchar_t *d,size_t cap,const wchar_t *s){if(wcslen(s)>=cap)return;wcscpy(d,s);}\n'
        self.assertEqual(kinds(put+'void f(void){'+WIDE+'put(d,50,b);}\n'),[])
        opaque=H+'static void put(wchar_t *d,size_t cap,const wchar_t *s){if(!fits((const char*)s,cap))return;wcscpy(d,s);}\n'
        self.assertEqual(kinds(opaque+'void f(void){'+WIDE+'put(d,50,b);}\n'),[])
        sink=H+'static void sink(wchar_t *s){wchar_t d[50];wcscpy(d,s);}\n'
        self.assertEqual(kinds(sink+'void f(void){'+WIDE.replace(",d[50]","")+'sink(b);}\n'),["exceeds"])
        self.assertEqual(kinds(sink+'void f(void){'+WIDE.replace(",d[50]","")+'if(wcslen(b)<50)sink(b);}\n'),[])
        self.assertEqual(kinds(sink+'void f(void){'+WIDE.replace(",d[50]","")+'if(cond())sink(b);}\n'),[])

    def test_conditions_that_cannot_depend_on_memory_pass(self):
        self.assertEqual(kinds(H+'void f(int ok){'+WIDE+'if(ok)wcscpy(d,b);}\n'),["exceeds"])
        self.assertEqual(body('wchar_t d[50];wchar_t *b=malloc(400);if(!b)return;wmemset(b,L\'A\',99);b[99]=0;wcscpy(d,b);'),["exceeds"])
        self.assertEqual(body('wchar_t d[50];wchar_t *b=malloc(400);if(b==NULL){exit(-1);}wmemset(b,L\'A\',99);b[99]=0;wcscpy(d,b);'),["exceeds"])
        # A cell with one reaching store stands for the value stored.
        source=H+('struct box{wchar_t *p;};\n'
                  'void f(void){wchar_t d[50];struct box x;x.p=malloc(400);if(x.p==NULL)exit(-1);wmemset(x.p,L\'A\',99);x.p[99]=0;wcscpy(d,x.p);}\n')
        self.assertEqual(kinds(source),["exceeds"])
        self.assertEqual(kinds(source.replace("if(x.p==NULL)","if(x.p==NULL||cond())")),[])

    def test_conditions_that_may_depend_on_memory_do_not(self):
        self.assertEqual(body(WIDE+'if(g_len<50)wcscpy(d,b);'),[])
        self.assertEqual(body(WIDE+'if(cond())wcscpy(d,b);'),[])
        self.assertEqual(body(WIDE+'int ok=0;if(wcslen(b)<50)ok=1;if(ok)wcscpy(d,b);'),[])
        self.assertEqual(body(WIDE+'for(int i=0;b[i];i++)if(i>=50)return;wcscpy(d,b);'),[])

    def test_a_parameter_is_followed_into_the_caller(self):
        # The helper exits on its parameter: plain only if the argument is.
        need=H+'static void need(int ok){if(!ok)exit(1);}\n'
        self.assertEqual(kinds(need+'void f(int ok){'+WIDE+'need(ok);wcscpy(d,b);}\n'),["exceeds"])
        self.assertEqual(kinds(need+'void f(void){'+WIDE+'need(wcslen(b)<50);wcscpy(d,b);}\n'),[])
        self.assertEqual(kinds(need+'void f(void){'+WIDE+'need(cond());wcscpy(d,b);}\n'),[])
        # An object of an outer frame: the frames down to the site are gated, the one above is not.
        sink=H+'static void sink(wchar_t *s){wchar_t d[50];wcscpy(d,s);}\nstatic void mid(wchar_t *s){sink(s);}\n'
        self.assertEqual(self.usable(sink+'void f(void){'+WIDE+'mid(b);}\n',15),[None,True])
        self.assertEqual(self.usable(sink+'void f(void){'+WIDE+'if(cond())return;mid(b);}\n',15),[None,False])
        outer=sink+'static void top(void){'+WIDE+'mid(b);}\nvoid f(void){if(cond())return;top();}\n'
        self.assertEqual(self.usable(outer,15),[None,True,True])

    def test_calls_on_the_way_that_may_not_return(self):
        self.assertEqual(body(WIDE+'ext0();wcscpy(d,b);'),["exceeds"])
        self.assertEqual(body(WIDE+'note("copying");wcscpy(d,b);'),["exceeds"])
        # The length was left where the unknown function can read it.
        self.assertEqual(body(WIDE+'g_len=wcslen(b);ext0();wcscpy(d,b);'),[])
        self.assertEqual(body('static size_t kept;'+WIDE+'kept=wcslen(b);ext0();wcscpy(d,b);'),[])
        self.assertEqual(body(WIDE+'ext((char*)(wcslen(b)<50?"y":"n"));wcscpy(d,b);'),[])
        self.assertEqual(body(WIDE+'fits("x",wcslen(b));wcscpy(d,b);'),[])
        # Handing on after the call, or into a stack object nobody else sees, changes nothing.
        self.assertEqual(body(WIDE+'ext0();g_len=wcslen(b);wcscpy(d,b);'),["exceeds"])
        self.assertEqual(body(WIDE+'size_t n[1];n[0]=wcslen(b);ext0();wcscpy(d,b);'),["exceeds"])

    def test_an_unknown_function_reached_because_of_a_length(self):
        # error(1,0,...) does not come back: the copy runs only for short strings.
        self.assertEqual(body(LONG+'if(strlen(b)>=sizeof d)note("too long");strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'size_t n=strlen(b);if(n>=sizeof d)note("too long");memcpy(d,b,n+1);'),[])
        self.assertEqual(body(WIDE+'if(wcslen(b)>=50){note("too long");}wcscpy(d,b);'),[])
        # An arm that meets the unknown function and one that does not, chosen by memory.
        self.assertEqual(body(WIDE+'if(g_len)note("x");wcscpy(d,b);'),[])
        self.assertEqual(body(WIDE+'for(size_t i=0;i<g_len;i++)note("x");wcscpy(d,b);'),[])
        # Controls: chosen by a parameter, met on every way, or met after the choice on both arms.
        self.assertEqual(kinds(H+'void f(int ok){'+WIDE+'if(ok)note("x");wcscpy(d,b);}\n'),["exceeds"])
        self.assertEqual(body(WIDE+'note("x");wcscpy(d,b);'),["exceeds"])
        self.assertEqual(body(WIDE+'size_t k=0;if(g_len)k=1;note("x");wcscpy(d,b);'),["exceeds"])

    def test_a_constant_written_because_of_what_memory_holds(self):
        # `if(b[60]!=0) flag=1; ext0();`: whether the store ran tells ext0()
        # a byte of b, and ext0() may exit on flag (repair round 1, defect 1).
        self.assertEqual(body(LONG+'if(b[60]!=0)flag=1;ext0();strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'if(b[60]!=0){flag=1;}else{flag=2;}ext0();strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'switch(b[70]){case 0:break;default:flag=1;}ext0();strcpy(d,b);ext(d);'),[])
        self.assertEqual(body(LONG+'if(b[60]!=0)flag=1;ext0();memcpy(d,b,strlen(b)+1);ext(d);'),[])
        self.assertEqual(body(LONG+'if(cond())b[60]=0;if(b[60]!=0)flag=1;ext0();strcpy(d,b);'),[])
        self.assertEqual(body(LONG+'for(int i=0;b[i];i++)flag=1;ext0();strcpy(d,b);'),[])
        # The store in a walked callee called on the branch.
        self.assertEqual(kinds(H+'static void setf(int v){flag=v;}\n'
                               'void f(void){'+LONG+'if(b[60]!=0)setf(1);ext0();strcpy(d,b);}\n'),[])
        # Across frames: the object and the branch in f, the outsider in f or in the sink.
        self.assertEqual(kinds(H+'static void sink(char*s){char d[50];strcpy(d,s);ext(d);}\n'
                               'void f(void){char b[100];memset(b,\'A\',99);b[99]=0;if(b[60])flag=1;ext0();sink(b);}\n'),[])
        self.assertEqual(kinds(H+'static void sink(char*s){char d[50];ext0();strcpy(d,s);ext(d);}\n'
                               'void f(void){char b[100];memset(b,\'A\',99);b[99]=0;if(b[60])flag=1;sink(b);}\n'),[])
        # Controls: a plain condition, a write on every way, a write ahead of
        # the choice, a choice that only writes an unseen local, no outsider.
        self.assertEqual(kinds(H+'void f(int ok){'+LONG+'if(ok)flag=1;ext0();strcpy(d,b);}\n'),["exceeds"])
        self.assertEqual(body(LONG+'int k=0;if(b[60]!=0)k=1;flag=2;ext0();strcpy(d,b);'),["exceeds"])
        self.assertEqual(body(LONG+'flag=2;int k=0;if(b[60]!=0)k=1;ext0();strcpy(d,b);'),["exceeds"])
        self.assertEqual(body(LONG+'int k=0;if(b[60]!=0)k=1;ext0();strcpy(d,b);'),["exceeds"])
        self.assertEqual(body(LONG+'if(b[60]!=0)flag=1;puts("x");strcpy(d,b);'),["exceeds"])
        self.assertEqual(body(LONG+'note("copying");strcpy(d,b);'),["exceeds"])

    def test_a_helper_that_exits_on_a_plain_condition(self):
        source=H+('static void get(wchar_t **p){*p=malloc(400);if(*p==NULL)exit(-1);(*p)[0]=0;}\n'
                  'void f(void){wchar_t *d;wchar_t s[100];get(&d);wmemset(s,L\'C\',99);s[99]=0;wcscat(d,s);}\n')
        self.assertEqual(kinds(source),[])
        source=source.replace("malloc(400)","malloc(200)")
        self.assertEqual(kinds(source),["exceeds"])
        # The helper's exit hangs on what a string holds.
        source=H+('static void need(const wchar_t *s){if(wcslen(s)>=50)exit(1);}\n'
                  'void f(void){'+WIDE+'need(b);wcscpy(d,b);}\n')
        self.assertEqual(kinds(source),[])

    def test_claims_without_string_contents_need_no_gate(self):
        self.assertEqual(body('wchar_t d[50],s[100];s[0]=0;if(cond())wcsncpy(d,s,99);'),["exceeds"])
        self.assertEqual(body('wchar_t b[100];if(cond())wcscpy(b-8,L"x");'),["write_before_start"])
        c=record('wchar_t d[50],s[100];s[0]=0;if(cond())wcsncpy(d,s,99);')["contexts"][0]
        self.assertNotIn("facts_usable",c)


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class LengthDerivedCountTests(unittest.TestCase):
    def contexts(self,text):
        return [c for s in full(H+"void f(void){"+text+"}\n")["calls"] for c in s["contexts"]]

    def test_copy_count_from_a_string_length(self):
        # A wide buffer: the AST checker has no length for it.
        rows=self.contexts(WIDE+'memcpy(d,b,wcslen(b)*sizeof(wchar_t));')
        self.assertEqual([(c["count_lower"],c["allocation_remaining"],c["exceeds"],c["tier"]) for c in rows],[(396,200,True,"must")])
        self.assertEqual(rows[0]["string_count"],{"value":396,"basis":"must"})
        self.assertEqual(body('wchar_t b[100],d[50];wmemset(b,L\'A\',49);b[49]=0;memmove(d,b,wcslen(b)*sizeof(wchar_t));'),[])
        self.assertEqual(body('wchar_t b[11]=L"0123456789",d[10];memcpy(d,b,(wcslen(b)+1)*sizeof(wchar_t));'),["exceeds","joined_exceeds"])
        self.assertEqual(body('wchar_t b[11]=L"0123456789",d[11];memcpy(d,b,(wcslen(b)+1)*sizeof(wchar_t));'),[])

    def test_read_past_the_source(self):
        text='wchar_t s[50],d[100];wmemset(s,L\'A\',49);s[49]=0;wmemset(d,L\'C\',99);d[99]=0;memcpy(d,s,wcslen(d)*sizeof(wchar_t));'
        self.assertEqual(body(text),["read_exceeds"])

    def test_the_length_is_the_one_at_the_strlen_call(self):
        self.assertEqual(body(WIDE+'size_t n=wcslen(b);b[3]=0;memcpy(d,b,n*sizeof(wchar_t));'),["exceeds","joined_exceeds"])
        self.assertEqual(body(WIDE+'b[3]=0;size_t n=wcslen(b);memcpy(d,b,n*sizeof(wchar_t));'),[])

    def test_arithmetic_is_modular(self):
        # (unsigned char) of 300 is 44.
        text='wchar_t b[301],d[50];wmemset(b,L\'A\',300);b[300]=0;memcpy(d,b,(unsigned char)wcslen(b));'
        rows=self.contexts(text)
        self.assertEqual((rows[0]["count_lower"],rows[0]["exceeds"]),(44,False))

    def test_only_an_exact_length_is_a_count(self):
        rows=self.contexts('wchar_t b[100],d[50];wmemset(b,L\'A\',99);b[99]=cond()?0:L\'x\';memcpy(d,b,wcslen(b)*sizeof(wchar_t));')
        self.assertIsNone(rows[0]["count_lower"])
        self.assertNotIn("string_count",rows[0])
        self.assertIsNone(rows[0]["tier"])
        # A terminator written on one path only: exact where it was written at all.
        rows=self.contexts('wchar_t b[100],d[50];wmemset(b,L\'A\',99);if(cond())b[99]=0;memcpy(d,b,wcslen(b)*sizeof(wchar_t));')
        self.assertEqual((rows[0]["count_lower"],rows[0]["string_count"],rows[0]["tier"]),(None,{"value":396,"basis":"if_initialized"},"potential"))

    def test_count_bound_through_a_caller(self):
        source=H+('static void sink(wchar_t *d,const wchar_t *s,size_t n){memcpy(d,s,n*sizeof(wchar_t));}\n'
                  'void f(void){'+WIDE+'sink(d,b,wcslen(b));}\n'
                  'void g(void){'+WIDE+'if(wcslen(b)<50)sink(d,b,wcslen(b));}\n')
        rows=[c for s in full(source)["calls"] for c in s["contexts"]]
        self.assertEqual({len(c["callers"]) and c["callers"][0][1]:c["exceeds"] for c in rows},{0:False,15:True,16:False})

    def test_string_copy_count_from_a_length(self):
        self.assertEqual(body(WIDE+'wcsncpy(d,b,wcslen(b));'),["exceeds"])
        self.assertEqual(body(WIDE+'d[0]=0;wcsncat(d,b,wcslen(b));'),["exceeds"])
        self.assertEqual(body('wchar_t b[100],d[50];wmemset(b,L\'A\',49);b[49]=0;d[0]=0;wcsncat(d,b,wcslen(b));'),[])
        c=record(WIDE+'wcsncpy(d,b,wcslen(b));')["contexts"][0]
        self.assertEqual((c["string_count"],c["facts_usable"]),({"value":99,"basis":"must"},True))

    def test_formatted_string_alone(self):
        self.assertEqual(body(LONG+'snprintf(d,strlen(b),"%s",b);',origin="call"),["exceeds"])
        self.assertEqual(body(LONG+'snprintf(d,sizeof d,"%s",b);'),[])
        self.assertEqual(body(LONG+'if(cond())b[60]=0;sprintf(d,"%s",b);',origin="call"),["exceeds"])
        self.assertEqual(body(LONG+'if(cond())b[40]=0;sprintf(d,"%s",b);',origin="call"),[])
        # Any other format is left to the AST checker.
        rows=self.contexts(LONG+'snprintf(d,strlen(b),"%s!",b);')
        self.assertFalse(any("string_count" in c for c in rows))


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class StringBoundLoopTests(unittest.TestCase):
    def loops(self,text):
        return [(r["access"],c["iterations"],c["high"],c["exceeds"],c["tier"]) for r in full(H+"void f(void){"+text+"}\n")["loops"]
                if r.get("string_bound") for c in r["contexts"]]

    def test_loop_bounded_by_a_string_length(self):
        text=LONG+'size_t i,n=strlen(b);for(i=0;i<n;i++)d[i]=b[i];'
        self.assertEqual(self.loops(text),[("load",99,99,False,None),("store",99,99,True,"must")])
        self.assertEqual(body(text),["loop_write_exceeds"])
        text='char b[11]="0123456789",d[10];size_t i,n=strlen(b);for(i=0;i<n+1;i++)d[i]=b[i];'
        self.assertEqual(body(text),["loop_write_exceeds"])
        self.assertEqual(body(text.replace("d[10]","d[11]")),[])

    def test_read_loop_past_the_source(self):
        text='char s[50],d[100];size_t i,n;memset(s,\'A\',49);s[49]=0;memset(d,\'C\',99);d[99]=0;n=strlen(d);for(i=0;i<n;i++)d[i]=s[i];'
        self.assertEqual(body(text),["loop_read_exceeds"])

    def test_second_exit_bounds_the_trip_count(self):
        self.assertEqual(body(LONG+'size_t i,n=strlen(b);for(i=0;i<n&&i<sizeof d;i++)d[i]=b[i];'),[])
        self.assertEqual(body(LONG+'size_t i,n=strlen(b);for(i=0;i<n;i++){if(i>=sizeof d)break;d[i]=b[i];}'),[])

    def test_loop_behind_a_length_check_or_a_call_that_may_exit(self):
        self.assertEqual(body(LONG+'size_t i,n=strlen(b);if(n<sizeof d)for(i=0;i<n;i++)d[i]=b[i];'),[])
        self.assertEqual(body(LONG+'size_t i,n=strlen(b);if(!fits(b,n))return;for(i=0;i<n;i++)d[i]=b[i];'),[])
        self.assertEqual(self.loops(LONG+'size_t i,n=strlen(b);if(cond())for(i=0;i<n;i++)d[i]=b[i];'),[])

    def test_length_taken_in_every_iteration_is_no_trip_count(self):
        self.assertEqual(self.loops(LONG+'size_t i;for(i=0;i<strlen(b);i++)d[i]=b[i];'),[])

    def test_constant_loops_are_unchanged(self):
        rows=full(H+'void f(void){int d[4];for(int i=0;i<8;i++)d[i]=i;}\n')["loops"]
        self.assertEqual([(r.get("string_bound"),r["iterations"],r["contexts"][0]["exceeds"]) for r in rows],[(None,8,True)])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class PotentialTierTests(unittest.TestCase):
    def test_fill_under_an_unknown_condition(self):
        text='wchar_t b[100],d[50];if(flag){wmemset(b,L\'A\',99);b[99]=0;}wcscpy(d,b);'
        self.assertEqual(body(text),[])
        self.assertEqual(body(text,"potential"),["exceeds_or_uninitialized_read"])
        c=record(text)["contexts"][0]
        self.assertEqual(c["source_length"],{"min":0,"exact":False,"if_initialized":{"min":99,"exact":True}})
        self.assertEqual((c["exceeds"],c["exceeds_if_initialized"],c["tier"]),(False,True,"potential"))

    def test_heap_object_and_copy_count(self):
        text='wchar_t d[50];wchar_t *b=malloc(400);if(!b)return;if(flag){wmemset(b,L\'A\',99);b[99]=0;}memcpy(d,b,wcslen(b)*sizeof(wchar_t));'
        self.assertEqual(body(text),[])
        self.assertEqual(body(text,"potential"),["exceeds_or_uninitialized_read"])

    def test_loop_bounded_by_such_a_length(self):
        text='char b[100],d[50];size_t i,n;if(flag){memset(b,\'A\',99);b[99]=0;}n=strlen(b);for(i=0;i<n;i++)d[i]=b[i];'
        self.assertEqual(body(text),[])
        self.assertEqual(body(text,"potential"),["loop_write_exceeds_or_uninitialized_read"])

    def test_other_writes_on_the_other_path_are_no_such_fact(self):
        self.assertEqual(body('wchar_t b[100],d[50];b[0]=0;if(flag){wmemset(b,L\'A\',99);b[99]=0;}wcscpy(d,b);',"potential"),[])
        # calloc memory is zero, not unwritten.
        self.assertEqual(body('wchar_t d[50];wchar_t *b=calloc(100,4);if(!b)return;if(flag){wmemset(b,L\'A\',99);}wcscpy(d,b);',"potential"),[])
        # Both arms write: a real lower bound, nothing potential beyond it.
        text='wchar_t b[100],d[50];if(flag){wmemset(b,L\'A\',99);b[99]=0;}else{wmemset(b,L\'A\',9);b[9]=0;}wcscpy(d,b);'
        self.assertEqual((body(text),body(text,"potential")),([],[]))

    def test_the_gate_applies_to_potential_claims_too(self):
        self.assertEqual(body('wchar_t b[100],d[50];if(flag){wmemset(b,L\'A\',99);b[99]=0;}if(wcslen(b)<50)wcscpy(d,b);',"potential"),[])

    def test_a_never_stored_internal_flag_is_folded(self):
        source=H+'static int on=1;\nvoid f(void){wchar_t b[100],d[50];if(on){wmemset(b,L\'A\',99);b[99]=0;}wcscpy(d,b);}\n'
        self.assertEqual(kinds(source),["exceeds"])
        stored=source.replace("void f(void)","void set(int v){on=v;}\nvoid f(void)")
        self.assertEqual((kinds(stored),kinds(stored,"potential")),([],["exceeds_or_uninitialized_read"]))
        taken=source.replace("void f(void)","int *where(void){return &on;}\nvoid f(void)")
        self.assertEqual(kinds(taken),[])
        visible=source.replace("static int on=1;","int on=1;")
        self.assertEqual(kinds(visible),[])

    def test_a_dead_arm_behind_such_a_flag_is_not_a_site(self):
        source=H+'static const char T[200]="x";\nstatic int off=0;\nvoid f(void){char d[8];if(off)memcpy(d,T,100);}\n'
        self.assertEqual(facts(full(source)),[])
        self.assertNotEqual(facts(full(source.replace("static int off=0;","int off=0;"))),[])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class ReportingTests(unittest.TestCase):
    def test_one_fact_for_a_call_the_ast_checker_also_flags(self):
        row=full(H+'void f(void){char d[4];strcpy(d,"abcdefg");}\n')
        r=row["strings"][0]
        self.assertEqual((r["ast_status"],r["ast_claims_overflow"],r["contexts"][0]["exceeds"]),("exceeds_capacity",True,True))
        self.assertEqual([(f["kind"],f["origin"]) for f in facts(row)],[("ast_exceeds_capacity","ast")])
        # Where the AST checker has the call but no claim, the record reports.
        row=full(H+'void f(void){char b[8],d[4];memset(b,\'A\',8);strcpy(d,b);}\n')
        self.assertEqual((row["strings"][0]["ast_status"],row["strings"][0]["ast_claims_overflow"]),("length_unresolved",False))
        self.assertEqual(sorted((f["kind"],f["origin"]) for f in facts(row)),[("exceeds","string"),("read_exceeds","string")])

    def test_string_contents_follow_the_loops_option(self):
        source=H+'void f(void){'+WIDE+'memcpy(d,b,wcslen(b)*sizeof(wchar_t));wcscpy(d,b);}\n'
        off=full(source,loops=False)
        self.assertNotIn("strings",off)
        self.assertEqual(facts(off),[])
        self.assertEqual([(c["count_lower"],c["tier"]) for s in off["calls"] for c in s["contexts"]],[(None,None)])
        self.assertFalse(any("string_count" in c or "facts_usable" in c for s in off["ir_sites"] for c in s["contexts"]))
        on=full(source,loops=False,strings=True)
        self.assertEqual(sorted({f["kind"] for f in facts(on)}),["exceeds","joined_exceeds"])
        self.assertEqual(sorted({f["kind"] for f in facts(full(source))}),["exceeds","joined_exceeds"])
        self.assertEqual(facts(full(source,strings=False)),[])

    def test_string_only_unit_is_checked(self):
        row=full(H+'void f(void){wchar_t d[4];wcscpy(d,L"abcdefg");}\n')
        self.assertEqual((row["status"],row["sites"],len(row["strings"])),("checked",[],1))

    def test_through_memory_is_reported_per_pointer(self):
        source=H+('static char *cell;\nstatic void sink(void){char d[50];strcpy(d,cell-8);}\n'
                  'void f(void){char b[100];b[0]=0;cell=b;sink();}\n')
        found=[f for f in facts(full(source))]
        self.assertEqual([(f["kind"],f["tier"],f["through_memory"]) for f in found],[("read_before_start","must",True)])

    def test_juliet_scorer_counts_string_records(self):
        with tempfile.TemporaryDirectory() as tmp:
            suite=Path(tmp).resolve()
            (suite/"testcasesupport").mkdir()
            name="CWE121_Stack__dest_wchar_t_declare_cpy_01.c"
            (suite/name).write_text('#include <wchar.h>\n#ifndef OMITBAD\nvoid bad(void){wchar_t d[4];\nwcscpy(d,L"abcdefg");}\n#endif\n'
                                    '#ifndef OMITGOOD\nvoid good(void){wchar_t d[8];\nwcscpy(d,L"abcdefg");}\n#endif\n')
            row=scorer.one((name,121,[str(suite/name)],[(name,4,121)]),suite,call_extents_joins.check,dict(loops=True))
        self.assertEqual(row["status"],"checked")
        bad,good=row["bad"],row["good"]
        self.assertEqual((bad["warn"],bad["flaw_kinds"],bad["flaw_origins"],bad["flaw_string_calls"]),(True,["exceeds"],["string"],["wcscpy"]))
        self.assertEqual((bad["no_candidate_at_flaw"],bad["nothing_examined"],bad["string_calls"],bad["kind_matches_cwe"]),(False,False,1,True))
        self.assertEqual((good["warn"],good["warn_potential"],good["nothing_examined"],good["string_calls"]),(False,False,False,1))
        self.assertEqual(scorer.count([row])["bad_at_flaw_only_string_records"],1)

    def test_juliet_scorer_keeps_potential_facts_apart(self):
        with tempfile.TemporaryDirectory() as tmp:
            suite=Path(tmp).resolve()
            (suite/"testcasesupport").mkdir()
            name="CWE121_Stack__src_wchar_t_declare_cpy_09.c"
            fill='wchar_t b[100],d[50];if(flag){wmemset(b,L\'A\',%d);b[%d]=0;}\nwcscpy(d,b);'
            (suite/name).write_text('#include <wchar.h>\nextern int flag;\n#ifndef OMITBAD\nvoid bad(void){'+fill%(99,99)+'}\n#endif\n'
                                    '#ifndef OMITGOOD\nvoid good(void){'+fill%(49,49)+'}\n#endif\n')
            row=scorer.one((name,121,[str(suite/name)],[(name,5,121)]),suite,call_extents_joins.check,dict(loops=True))
        self.assertEqual((row["bad"]["warn"],row["bad"]["warn_potential"],row["bad"]["flaw_kinds_potential"]),(False,True,["exceeds_or_uninitialized_read"]))
        self.assertEqual((row["good"]["warn"],row["good"]["warn_potential"]),(False,False))

    def test_debian_script_counts_string_records_by_tier(self):
        row=full(H+'void f(void){wchar_t d[4];wcscpy(d,L"abcdefg");}\n'
                   'void g(void){wchar_t b[100],d[50];if(flag){wmemset(b,L\'A\',99);b[99]=0;}wcscpy(d,b);}\n')
        flagged=debian_extent_joins.flagged(row)
        self.assertEqual(sorted(sorted(v) for v in flagged["must"].values()),[["exceeds"]])
        self.assertEqual(sorted(sorted(v) for v in flagged["potential"].values()),[["exceeds_or_uninitialized_read"]])
        self.assertEqual(flagged["subobject"],{})


if __name__=="__main__":
    unittest.main()
