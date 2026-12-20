import hashlib
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from compare_recovery import tally
from configured_header_replay import dependencies
from juliet_suite import analyze, failed_build_ids, inventory, order, summary
from juliet_paired_review import observations
from paired_alarm_review import check_coordinates, evidence_stage, join_source_inventory
from unsearched_cfg import describe


class AccountingTests(unittest.TestCase):
    def test_header_replay_requires_actual_object_and_ignores_phony_rules(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            for name in ("file.c","a b.h","other.h"):
                (root/name).touch()
            dep=root/"out.d"
            dep.write_text("out.o: file.c "+chr(92)+"\n a"+chr(92)+" b.h\nother.h:\n")
            self.assertEqual(dependencies(dep,root,root/"out.o"),{root/"file.c",root/"a b.h"})
            with self.assertRaises(ValueError): dependencies(dep,root,root/"wrong.o")

    def test_single_entry_is_never_counted_as_a_pair(self):
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/"unit.c"
            src.write_text("void bad(void){}\nint main(void){bad(); return 0;}\n")
            task=(("unit",1,[str(src)],[]),Path(tmp),"python",100)
            self.assertEqual(analyze(task)["status"],"wrapper_unresolved")
            result=analyze((*task,[],None,True))
            self.assertEqual(result["status"],"bad_only")
            self.assertIn("bad",result)
            self.assertNotIn("good",result)

    def test_platform_retry_excludes_completed_and_unresolved_entries(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"cases.sqlite3"
            names=[("one",),("two",),("three",)]
            meta=dict(root=tmp,manifest="a",source_tree="b",backend="native",max_states=12,clang="cc")
            with sqlite3.connect(path) as db:
                db.execute("create table meta(id integer primary key,settings text)")
                db.execute("insert into meta values(1,?)",(json.dumps(meta),))
                db.execute("create table cases(id text primary key,result text)")
                db.executemany("insert into cases values(?,?)",
                    [(k[0],json.dumps({"status":s})) for k,s in zip(names,["build_error","evaluated","wrapper_unresolved"])])
            self.assertEqual(failed_build_ids(path,meta,names),{"one"})
            with self.assertRaises(ValueError): failed_build_ids(path,meta,names+[("missing",)])
            with self.assertRaises(ValueError): failed_build_ids(path,dict(meta,source_tree="other"),names)

    def test_typed_line_match_cannot_be_inferred_from_flow_or_a_different_cwe(self):
        row=dict(status="evaluated",flaws=[["x.c",10,190]],
                 bad=dict(flow_sites=[["x.c",10]],arithmetic_sites=[["x.c",10,191]],lifetime_sites=[]),
                 good=dict(flow_sites=[],arithmetic_sites=[],lifetime_sites=[]))
        self.assertEqual(observations(row),{"evaluated","bad_flow_at_line"})

    def test_structural_replay_does_not_invent_value_flow_or_cross_function_edges(self):
        def block(name,edges,line,callee=None):
            return dict(id=name,successors=edges,instructions=[dict(file="/x.c",line=line,callee=callee)])
        graph={"f":{"blocks":[block("entry",["next"],1,"h"),block("next",[],2),block("dead",[],3)]},
               "h":{"blocks":[block("entry",[],4)]}}
        def check(a,b):
            return describe(graph,("/x.c",a),("/x.c",b))
        self.assertEqual(check(1,2)["min_block_edges"],1)
        self.assertEqual(check(3,3)["structural"],"no_same_function_block_route")
        self.assertEqual(check(1,4)["structural"],"different_functions")
        self.assertTrue(check(1,4)["source_calls_sink"])
        self.assertFalse(check(1,4)["sink_calls_source"])
        self.assertEqual(check(4,8)["structural"],"missing_ir")

    def test_source_inventory_cannot_upgrade_a_blocked_flow(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            inv=root/"source"
            inv.mkdir()
            raw=b"example ledger"
            (root/"alarms.json").write_bytes(raw)
            (inv/"summary.json").write_text(json.dumps(dict(input_ledger_sha256=hashlib.sha256(raw).hexdigest())))
            (inv/"alarms.json").write_text(json.dumps([dict(package="sample",alarm=1,label=1,
                source_status="inspected",sink_signals=[["malloc","size_arithmetic"]],
                native_search=False,native_status="compile_error")]))
            row=dict(package="sample",alarm=1,gt="true",searched=False,status="compile_error",exact_flow=False)
            self.assertEqual(join_source_inventory(inv,root,[row]),{"inspected":1})
            self.assertTrue(row["sink_syntax_signal"])
            self.assertFalse(row["exact_flow"])
            (root/"alarms.json").write_bytes(b"other run")
            with self.assertRaises(ValueError):
                join_source_inventory(inv,root,[row])

    def test_exclusive_evidence_stage_is_not_a_vulnerability_verdict(self):
        self.assertEqual(evidence_stage({"status":"compile_error"}),"compile_error")
        self.assertEqual(evidence_stage({"status":"no_endpoint_ir","source_ir":False,"sink_ir":True}),
                         "missing_ir_source")
        r={"status":"bounded_no_match","source_ir":True,"sink_ir":True,
           "source_rule":True,"sink_rule":True,"source_visited":True,"sink_visited":False}
        self.assertEqual(evidence_stage(r),"not_visited_sink")
        self.assertEqual(evidence_stage(dict(r,sink_visited=True)),"both_visited_without_modeled_flow")

    def test_coordinates_are_checked_against_gt_not_only_against_the_other_run(self):
        record = {"source_contexts":[{"role":"gt_sink","resolved_path":"/a/y.c","line":5},
                                     {"role":"gt_source","resolved_path":"/a/x.c","line":1}],
                  "gt":{"src":{"file":"x.c"},"sink":{"file":"y.c"}}}
        row = dict(source=["/a/x.c",1],sink=["/a/y.c",5])
        check_coordinates(row,record)
        with self.assertRaises(ValueError):
            check_coordinates(dict(row,sink=["/a/x.c",5]),record)
        alternate = dict(root="/b",source=["/b/x.c",1],sink=["/b/y.c",5],
                         original_ends=[row["source"],row["sink"]])
        check_coordinates(alternate,record)
        with self.assertRaises(ValueError):
            check_coordinates(dict(alternate,source=["/a/x.c",1]),record)

    def test_search_visits_and_match_are_different(self):
        rows = [dict(status="no_endpoint_ir", label=1, analysis_ran=True, source_visited=True),
                dict(status="bounded_no_match", label=1, analysis_ran=True, source_ir=True,
                     sink_ir=True, source_visited=True, sink_visited=True),
                dict(status="compile_error", label=1)]
        counts = tally(rows)
        self.assertEqual([counts[k] for k in ("n","searched","both_endpoint_locations_visited",
                                               "exact_true","compile_error")], [3,2,1,0,1])

    def test_missing_input_keeps_its_denominator(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"manifest.xml").write_text('<suite><testcase><file path="CWE415_example.c">'
                '<flaw name="CWE-415: synthetic" line="3"/></file></testcase></suite>')
            cases, _ = inventory(root)
            row = analyze((cases[0],root,"python",100))
            self.assertEqual(row["status"], "missing_or_ambiguous_file")
            with sqlite3.connect(":memory:") as db:
                db.execute("create table cases(result text)")
                db.execute("insert into cases values (?)", (json.dumps(row),))
                result = summary(cases,db)
            self.assertEqual(result["total"], {"manifest":1,"missing_or_ambiguous_file":1})
            self.assertEqual(result["attempted"], 1)

    def test_join_flaws_after_analysis_and_separate_driver_mains(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = []
            for role in ("good","bad"):
                src = root/(role+".c")
                src.write_text("void "+role+"(void) {}\nint main(void){"+role+"(); return 0;}\n")
                files.append(str(src))
            def measured(labels):
                return analyze((("example",415,files,labels),root,"python",500))
            first = measured([("bad.c",1,415)])
            altered = measured([("nowhere",444,190)])
            self.assertEqual(first["status"],"evaluated")
            self.assertTrue(first["separate_drivers"])
            for role in ("bad","good"):
                self.assertEqual(first[role],altered[role])

    def test_order_is_stratified_and_independent_of_labels(self):
        cases = [(str(i),c,[],[]) for i,c in enumerate((190,190,190,415,415))]
        self.assertEqual(order(cases),order(cases[::-1]))
        self.assertEqual([c[1] for c in order(cases)],[190,415,190,415,190])
