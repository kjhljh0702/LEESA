from pathlib import Path
import tempfile
import unittest

from call_extents import check, corroborate


def run(sources):
    with tempfile.TemporaryDirectory() as tmp:
        for name,src in sources.items():
            (Path(tmp)/name).write_text(src)
        row=check(list(sources),[],tmp)
        if row["status"]!="checked": raise AssertionError(row)
        return [c for s in row["calls"] for c in s["contexts"]]


class CallExtentTests(unittest.TestCase):
    def test_two_translation_units_and_distinct_callers(self):
        callers=run({"write.c":'#include <string.h>\nvoid cp(char *p,const char *s,unsigned long n){memcpy(p,s,n);}',
                     "caller.c":'void cp(char *,const char *,unsigned long);\nvoid a(void){char d[4];cp(d,"hello",6);}\nvoid b(void){char d[9];cp(d,"hello",6);}'})
        self.assertFalse(callers[0]["exceeds"])
        self.assertEqual(sorted((c["allocation_remaining"],c["count_lower"],c["exceeds"]) for c in callers if c["callers"]),
                         [(4,6,True),(9,6,False)])

    def test_chain_and_correlated_actuals_include_width_and_nul(self):
        calls=run({"a.c":'#include <stdio.h>\nstatic void fmt(char*d,const char*s){sprintf(d,"[%4s]",s);}\n'
                   'static void relay(char*d,const char*s){fmt(d,s);}\n'
                   'void pair(void){char a[8],b[32];relay(a,"xy");relay(b,"123456789");}'})
        actual=[c for c in calls if len(c["callers"])==2]
        self.assertEqual(sorted((c["allocation_remaining"],c["count_lower"]) for c in actual),[(8,7),(32,12)])
        self.assertFalse(any(c["exceeds"] for c in calls))

    def test_array_capacity_is_not_length_and_struct_is_not_member(self):
        calls=run({"a.c":'#include <stdio.h>\nstruct B{char d[4];char tail[90];};\n'
                   'void unknown(char*);void f(void){struct B b;char s[60];unknown(s);sprintf(b.d,"%s",s);}'})
        c,=calls
        a,=c["open_strings"]
        self.assertEqual(a["allocation_remaining"],60)
        self.assertNotIn("literal_bytes",a)
        self.assertEqual(c["count_lower"],1)
        self.assertFalse(c["exceeds"])

    def test_conditional_sink_cannot_assume_unrelated_caller(self):
        calls=run({"a.c":'#include <string.h>\nstatic void cp(char*d,int on){if(on){memcpy(d,"abcde",6);}}\n'
                   'void a(void){char d[3];cp(d,0);}'})
        self.assertTrue(calls)
        self.assertFalse(any(c["callers"] or c["exceeds"] for c in calls))

    def test_reconvergence_allows_context_but_a_cycle_does_not(self):
        header='#include <string.h>\nextern void first(void), second(void);\n'
        for control,expected in (("if(on) first();else second();",True),
                                 ("while(on) first();",False)):
            calls=run({"a.c":header+'static void cp(char*d,int on){'+control+'memcpy(d,"abcde",6);}\n'
                       'void a(int x){char d[3];cp(d,x);}'})
            self.assertEqual(any(c["exceeds"] for c in calls),expected)

    def test_duplicate_emitted_site_abstains(self):
        s=dict(file="a.c",line=3,column=5,api="sprintf")
        i=dict(where=["a.c",3,5],api="sprintf",contexts=[])
        result,=corroborate([s],[i,i],".")
        self.assertEqual(result["status"],"missing_or_ambiguous_site")

    def test_joined_copy_count_never_combines_capacities_across_callers(self):
        s=dict(file="test.c",line=2,column=7,api="memcpy",min_write="7",max_write="7")
        def context(cap,count=None):
            r=dict(callers=[],pointers={"0":{"allocation_remaining":cap}})
            if count is not None: r["count"]=count
            return r
        i=dict(where=["test.c",2,7],api="memcpy",contexts=[context(4),context(8),context(4,3)],
               direct_callers=0,capped=False,unavoidable_block=True)
        site,=corroborate([s],[i],".",combined_counts=True)
        self.assertEqual([(c["joined_lower"],c["joined_exceeds"],c["count_conflict"]) for c in site["contexts"]],
                         [(7,True,False),(7,False,False),(None,False,True)])
        self.assertTrue(all(not c["exceeds"] for c in site["contexts"]))
        self.assertFalse(corroborate([s,s],[i],".",combined_counts=True)[0]["contexts"])
