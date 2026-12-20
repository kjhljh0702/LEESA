"""Tiered scoring of the extent checker: benchmarks/juliet_buffer_full.py and debian_extent_joins.py."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
import call_extents
import call_extents_joins
from call_extents_joins import AST, TOOL
import debian_extent_joins
import juliet_buffer_full as scorer

HEAD='#include <string.h>\nstatic const char T[64]="t";\n'
# Line 3 is the flaw line of every bad body; the good body is on line 6.
CASE=HEAD+'#ifndef OMITBAD\nvoid bad(void){%s}\n#endif\n#ifndef OMITGOOD\nvoid good(void){%s}\n#endif\n'
OVERRUN=('struct S{char first[16];void *a;void *b;} s;memcpy(s.first,T,sizeof(s));',
         'struct S{char first[16];void *a;void *b;} s;memcpy(s.first,T,sizeof(s.first));')
LOOP=('int d[4];for(int i=0;i<8;i++)d[i]=i;','int d[8];for(int i=0;i<8;i++)d[i]=i;')
PLAIN=('char d[8];memcpy(d,T,16);','char d[16];memcpy(d,T,16);')
# An API no rule models. (strcat was the example until string copy calls became IR records.)
OPAQUE=('char d[8];strtok(d,T);','char d[80];d[0]=0;strtok(d,T);')


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class JulietScoringTests(unittest.TestCase):
    def score(self,name,cwe,bodies,flaw=4,joins=True):
        with tempfile.TemporaryDirectory() as tmp:
            suite=Path(tmp).resolve()
            (suite/"testcasesupport").mkdir()
            (suite/name).write_text(CASE%bodies)
            case=(name,cwe,[str(suite/name)],[(name,flaw,cwe)])
            if joins: return scorer.one(case,suite,call_extents_joins.check,dict(loops=True))
            return scorer.one(case,suite,call_extents.check)

    def test_case_names_parse_for_every_file_kind(self):
        for name,expected in (("CWE121_Stack_Based_Buffer_Overflow__CWE193_char_alloca_loop_81.h",("CWE193_char_alloca_loop","81")),
                              ("CWE121_Stack_Based_Buffer_Overflow__CWE193_char_alloca_loop_81_bad.cpp",("CWE193_char_alloca_loop","81")),
                              ("CWE121_Stack_Based_Buffer_Overflow__CWE193_char_alloca_loop_01.c",("CWE193_char_alloca_loop","01")),
                              ("CWE122_Heap_Based_Buffer_Overflow__cpp_CWE805_int_memcpy_54a.cpp",("cpp_CWE805_int_memcpy","54")),
                              ("CWE127_Buffer_Underread__wchar_t_alloca_loop_83.h",("wchar_t_alloca_loop","83")),
                              ("CWE126_Buffer_Overread__malloc_char_memcpy_67a.c",("malloc_char_memcpy","67"))):
            self.assertEqual(scorer.variant(name),expected)
        self.assertEqual(scorer.variant("notes.txt"),("notes.txt",""))

    def test_member_crossing_transfer_is_scored_in_the_subobject_tier_only(self):
        row=self.score("CWE121_Stack__type_overrun_memcpy_01.c",121,OVERRUN)
        self.assertEqual(row["status"],"checked")
        self.assertEqual((row["bad"]["warn"],row["bad"]["warn_subobject"],row["bad"]["warn_potential"]),(False,True,False))
        self.assertEqual(row["bad"]["warned"],[])
        self.assertEqual([p[1] for p in row["bad"]["warned_subobject"]],[4])
        self.assertEqual((row["good"]["warn"],row["good"]["warn_subobject"],row["good"]["warn_potential"]),(False,False,False))
        # The original checker calls the same transfer a plain overflow.
        old=self.score("CWE121_Stack__type_overrun_memcpy_01.c",121,OVERRUN,joins=False)
        self.assertEqual((old["bad"]["warn"],old["good"]["warn"]),(True,False))

    def test_must_hit_needs_the_flaw_line_and_good_counts_any_line(self):
        row=self.score("CWE121_Stack__plain_memcpy_01.c",121,PLAIN)
        self.assertEqual((row["bad"]["warn"],row["bad"]["other_line_warning"],row["good"]["warn"]),(True,False,False))
        self.assertEqual(row["bad"]["flaw_site_apis"],["memcpy"])
        self.assertTrue(row["bad"]["kind_matches_cwe"])
        off=self.score("CWE121_Stack__plain_memcpy_01.c",121,PLAIN,flaw=2)
        self.assertEqual((off["bad"]["warn"],off["bad"]["other_line_warning"]),(False,True))
        swapped=self.score("CWE121_Stack__plain_memcpy_01.c",121,PLAIN[::-1])
        self.assertEqual((swapped["bad"]["warn"],swapped["good"]["warn"]),(False,True))

    def test_loop_record_is_a_candidate_at_the_flaw_line(self):
        row=self.score("CWE121_Stack__demo_loop_01.c",121,LOOP)
        bad=row["bad"]
        self.assertEqual((bad["warn"],bad["flaw_site_apis"],bad["flaw_loop_accesses"],bad["no_candidate_at_flaw"]),(True,[],["store"],False))
        self.assertEqual(bad["flaw_kinds"],["loop_write_exceeds"])
        self.assertEqual((bad["candidate_sites"],bad["loop_accesses"],bad["nothing_examined"]),(0,1,False))
        self.assertFalse(row["good"]["warn"])
        counted=scorer.count([row])
        self.assertEqual((counted["bad_at_flaw"],counted["bad_no_candidate_at_flaw"],counted["bad_no_ast_site_at_flaw"]),(1,0,1))

    def test_nothing_to_examine_is_recorded_per_side(self):
        row=self.score("CWE121_Stack__demo_strcat_01.c",121,OPAQUE)
        self.assertEqual((row["bad"]["nothing_examined"],row["good"]["nothing_examined"],row["bad"]["no_candidate_at_flaw"]),(True,True,True))
        counted=scorer.count([row])
        self.assertEqual((counted["bad_nothing_examined"],counted["good_nothing_examined"],counted["bad_no_candidate_at_flaw"]),(1,1,1))

    def test_string_copy_call_is_examined(self):
        row=self.score("CWE121_Stack__demo_strcat_01.c",121,('char d[8];strcat(d,T);','char d[80];d[0]=0;strcat(d,T);'))
        self.assertEqual((row["bad"]["nothing_examined"],row["good"]["nothing_examined"],row["bad"]["no_candidate_at_flaw"]),(False,False,False))
        self.assertEqual((row["bad"]["flaw_string_calls"],row["bad"]["warn"],row["good"]["warn"]),(["strcat"],False,False))

    def test_kind_is_compared_with_the_case_cwe(self):
        match=self.score("CWE121_Stack__demo_loop_01.c",121,LOOP)
        other=self.score("CWE126_Buffer_Overread__demo_loop_01.c",126,LOOP)
        self.assertEqual((other["bad"]["warn"],other["bad"]["kind_matches_cwe"]),(True,False))
        table=scorer.kind_table([match,other])
        self.assertEqual(table["class_by_cwe"],{"121":{"write_overflow":1},"126":{"write_overflow":1}})
        self.assertEqual([m["case"] for m in table["mismatched_hits"]],["CWE126_Buffer_Overread__demo_loop_01.c"])
        counted=scorer.count([match,other])
        self.assertEqual((counted["bad_at_flaw"],counted["bad_at_flaw_kind_match"],counted["bad_at_flaw_kind_mismatch"]),(2,1,1))

    def test_family_table_covers_unchecked_and_header_named_cases(self):
        checked=self.score("CWE121_Stack__demo_loop_01.c",121,LOOP)
        header=dict(case="CWE121_Stack__demo_loop_81.h",cwe=121,status="missing_or_ambiguous_file")
        header["functional"],header["flow"]=scorer.variant(header["case"])
        other=dict(case="CWE122_Heap__other_copy_83.h",cwe=122,status="no_translation_unit")
        other["functional"],other["flow"]=scorer.variant(other["case"])
        table=scorer.families([checked,header,other])
        self.assertEqual([(f["cwe"],f["functional"],f["manifest_cases"],f["not_checked"],f["pairs"],f["bad_at_flaw"]) for f in table],
                         [(121,"demo_loop",2,1,1,1),(122,"other_copy",1,1,0,0)])
        self.assertEqual(sum(f["manifest_cases"] for f in table),3)

    def test_compare_separates_reclassified_from_lost(self):
        rows=[self.score("CWE121_Stack__type_overrun_memcpy_01.c",121,OVERRUN),
              self.score("CWE121_Stack__plain_memcpy_01.c",121,PLAIN),
              self.score("CWE121_Stack__demo_loop_01.c",121,LOOP),
              self.score("CWE121_Stack__demo_strcat_01.c",121,OPAQUE)]
        hits={"CWE121_Stack__type_overrun_memcpy_01.c":True,"CWE121_Stack__plain_memcpy_01.c":True,
              "CWE121_Stack__demo_loop_01.c":False,"CWE121_Stack__demo_strcat_01.c":True}
        with tempfile.TemporaryDirectory() as tmp:
            old=Path(tmp)/"rows.json"
            old.write_text(json.dumps([dict(case=k,status="checked",bad=dict(warn=v),good=dict(warn=False)) for k,v in hits.items()]))
            got=scorer.compare(rows,old)
        self.assertEqual(got["lost_to_subobject_tier"],["CWE121_Stack__type_overrun_memcpy_01.c"])
        self.assertEqual(got["lost_to_subobject_tier_by_functional"],{"type_overrun_memcpy":1})
        self.assertEqual(got["lost"],["CWE121_Stack__demo_strcat_01.c"])
        self.assertEqual(got["lost_now_in_other_tier"],[])
        self.assertEqual(got["gained"],["CWE121_Stack__demo_loop_01.c"])
        self.assertEqual((got["kept"],got["gained_by_cwe"],got["gained_by_flow"],got["good_gained"]),(1,{"121":1},{"01":1},[]))

    def test_only_a_member_crossing_raw_transfer_counts_as_reclassified(self):
        crossing=self.score("CWE121_Stack__type_overrun_memcpy_01.c",121,OVERRUN)
        self.assertEqual(crossing["bad"]["flaw_kinds_subobject"],["ast_exceeds_subobject","crosses_subobject"])
        self.assertTrue(scorer.member_crossing(crossing))
        # A must hit demoted to another tier for any other reason stays a lost hit.
        def demoted(**changes):
            row=json.loads(json.dumps(self.score("CWE121_Stack__plain_memcpy_01.c",121,PLAIN)))
            row["bad"].update(warn=False,warned=[],flaw_kinds=[],**changes)
            return row
        other_kind=demoted(warn_subobject=True,flaw_kinds_subobject=["loop_write_crosses_row"])
        no_transfer=demoted(warn_subobject=True,flaw_kinds_subobject=["crosses_subobject"],flaw_site_apis=["strcpy"])
        other_tier=demoted(warn_potential=True,flaw_kinds_subobject=[])
        other_tier["case"]="CWE121_Stack__plain_memcpy_02.c"; no_transfer["case"]="CWE121_Stack__plain_memcpy_03.c"
        for row in (other_kind,no_transfer,other_tier): self.assertFalse(scorer.member_crossing(row))
        with tempfile.TemporaryDirectory() as tmp:
            old=Path(tmp)/"rows.json"
            old.write_text(json.dumps([dict(case=r["case"],status="checked",bad=dict(warn=True),good=dict(warn=False))
                                       for r in (crossing,other_kind,no_transfer,other_tier)]))
            got=scorer.compare([crossing,other_kind,no_transfer,other_tier],old)
        self.assertEqual(got["lost_to_subobject_tier"],["CWE121_Stack__type_overrun_memcpy_01.c"])
        self.assertEqual(got["lost"],["CWE121_Stack__plain_memcpy_01.c","CWE121_Stack__plain_memcpy_02.c","CWE121_Stack__plain_memcpy_03.c"])
        self.assertEqual(got["lost_now_in_other_tier"],got["lost"])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"extent checker clones not built")
class DebianScoringTests(unittest.TestCase):
    def test_flagged_lines_are_kept_apart_by_tier(self):
        source=HEAD+('struct S{char first[16];void *a;void *b;};\n'
                     'void f(void){struct S s;memcpy(s.first,T,sizeof(s));}\n'
                     'void g(void){char d[8];memcpy(d,T,16);}\n'
                     'void h(void){int d[4];for(int i=0;i<8;i++)d[i]=i;}\n'
                     'void k(void){char d[8];memset(d,0,16);}\n')
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp)/"a.c").write_text(source)
            after=call_extents_joins.check(["a.c"],[],tmp,with_sites=True,combined_counts=True,loops=True)
            before=call_extents.check(["a.c"],[],tmp,with_sites=True,combined_counts=True)
        new=debian_extent_joins.flagged(after)
        self.assertEqual({k[1]:v for k,v in new["must"].items()},
                         {5:["ast_exceeds_capacity","exceeds","joined_exceeds"],6:["loop_write_exceeds"],7:["ast_exceeds_capacity"]})
        self.assertEqual({k[1]:v for k,v in new["subobject"].items()},{4:["ast_exceeds_subobject","crosses_subobject"]})
        self.assertEqual(new["potential"],{})
        # The baseline is scored with the same definition; it has no loop rule and one tier.
        old=debian_extent_joins.flagged(before)
        self.assertEqual(sorted(k[1] for k in old["must"]),[4,5,7])
        self.assertEqual((old["subobject"],old["potential"]),({},{}))


if __name__=="__main__":
    unittest.main()
