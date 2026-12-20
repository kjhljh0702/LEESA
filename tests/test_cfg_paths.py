import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cfg_paths import block_visits, flow_blocks, query, select
from frontend import ROOT, load


def graph(**edges):
    return [dict(id=k, successors=v) for k, v in edges.items()]


class BlockPathsTests(unittest.TestCase):
    def test_object_suffix_requires_bitcode_not_machine_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/"unit.c"; obj=Path(tmp)/"unit.o"
            src.write_text("int value(void) { return 3; }\n")
            subprocess.run(["clang-10","-emit-llvm","-c",src,"-o",obj],check=True)
            self.assertTrue(load([obj],[])["value"]["blocks"])
            subprocess.run(["clang-10","-c",src,"-o",obj],check=True)
            with self.assertRaisesRegex(ValueError,"no standalone LLVM IR"):
                load([obj],[])

    def test_cycle_and_duplicate_switch_target(self):
        blocks = graph(a=["b","c","b"], b=["a","d"], c=["d"], d=[])
        r = query(blocks,"a","d",2,40)
        self.assertEqual(r["shortest_path"],["a","b","d"])
        self.assertEqual(r["simple_paths"],[["a","b","d"],["a","c","d"]])
        self.assertEqual(r["corridor_successors"]["b"],["a","d"])
        self.assertTrue(r["enumeration_complete"])
        r = query(blocks,"a","d",1,40)
        self.assertEqual(r["stop_reason"],"max_paths")

    def test_budget_does_not_change_reachability_or_shortest_path(self):
        blocks = graph(a=["b","c"], b=["d"], c=[], d=["c"])
        r = query(blocks,"a","c",32,1)
        self.assertEqual(r["simple_paths"],[])
        self.assertTrue(r["reachable"])
        self.assertEqual(r["shortest_path"],["a","c"])
        self.assertEqual(r["stop_reason"],"max_steps")
        self.assertEqual(query(blocks,"a","c",0,5)["stop_reason"],"max_paths")

    def test_entry_reachability_and_zero_edge_paths(self):
        blocks = graph(a=[], b=["c"], c=[])
        self.assertFalse(query(blocks,"b","c",2,4)["start_reachable_from_entry"])
        r = query(blocks,"a","c",2,4)
        self.assertFalse(r["reachable"])
        self.assertTrue(r["enumeration_complete"])
        self.assertFalse(r["corridor_successors"])
        self.assertEqual(query(blocks,"a","a",1,1)["simple_paths"],[["a"]])

    def test_iterative_enumeration_exceeds_python_recursion_depth(self):
        blocks = [dict(id=str(i), successors=[str(i+1)] if i < 2000 else []) for i in range(2001)]
        r = query(blocks,"0","2000",1,2000)
        self.assertTrue(r["enumeration_complete"])
        self.assertEqual(len(r["simple_paths"][0]),2001)

    def test_line_selection_never_guesses(self):
        blocks = [dict(id=b,instructions=[dict(directory=d,file="sample.c",line=8),{}])
                  for b,d in (("a","src"),("b","src"),("c","lib"))]
        with self.assertRaisesRegex(ValueError,"2 blocks"):
            select(blocks,None,"src/sample.c:8")
        with self.assertRaisesRegex(ValueError,"0 blocks"):
            select(blocks,None,"sample.c:8")
        self.assertEqual(select(blocks,None,"lib/sample.c:8"),"c")

    def test_cpp_example_works_without_source_or_sink_rules(self):
        src = ROOT/"examples/main.cpp"
        run = subprocess.run([sys.executable,str(ROOT/"cfg_paths.py"),"paths",str(src),
                              "--function","_Z7inspecti","--from-line",str(src)+":5",
                              "--to-line",str(src)+":8"],check=True,capture_output=True,text=True)
        r = json.loads(run.stdout)
        self.assertEqual(sorted(map(len,r["simple_paths"])),[2,3])
        self.assertTrue(r["enumeration_complete"])

    def test_saved_ir_has_same_block_paths(self):
        f = ROOT/"examples/output/functions.json"
        p = json.loads(f.read_text())
        bs = p["_Z7inspecti"]["blocks"]
        argv = [sys.executable,str(ROOT/"cfg_paths.py"),"paths",str(f),"--function","_Z7inspecti",
                "--from-block",bs[0]["id"],"--to-block",bs[-1]["id"]]
        result = json.loads(subprocess.check_output(argv))
        self.assertEqual(sorted(map(len,result["simple_paths"])),[2,3])

    def test_flow_visits_preserve_calls_and_resumed_block(self):
        r = flow_blocks(ROOT/"examples/output", "A00000")
        self.assertFalse(r["truncated"])
        self.assertEqual(r["feasibility"], "unknown")
        via = next(p for p in r["paths"] if any(v["function"] == "twice" for v in p))
        i = next(i for i,v in enumerate(via) if v["function"] == "twice")
        self.assertEqual(via[i]["transition"], "CALL")
        self.assertEqual(via[i+1]["transition"], "RETURN")
        self.assertEqual(via[i-1]["block"], via[i+1]["block"])

    def test_self_loop_visits_are_distinct(self):
        nodes = {i:dict(site=("f","%0",0),context=0,transition=t)
                 for i,t in enumerate(["ENTRY","BRANCH:0","BRANCH:0"])}
        self.assertEqual(len(block_visits(nodes,[0,1,2])),3)
