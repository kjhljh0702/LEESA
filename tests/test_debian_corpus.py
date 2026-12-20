import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from benchmarks.debian_corpus import audit_prefixes, compile_unit, corpus, group_units, include_dir, isolated, profile, snapshot, unit_for
from benchmarks.jammy_profiles import configure_overlay, flags_for
from benchmarks.compare_build_coverage import compare


class CorpusTests(unittest.TestCase):
    def test_retry_scope_uses_api_order_not_ground_truth_coordinates(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);src=root/"unit.c";obj=root/"unit.bc"
            src.write_text("extern int getchar(void); extern void *malloc(__SIZE_TYPE__);\n"
                           "void *first(void){int n=getchar();return malloc(n);}\n"
                           "void *last(void){void *p=malloc(8);getchar();return p;}\n")
            self.assertTrue(compile_unit(root,src,obj,"","")["ok"])
            script,_=snapshot(tmp,"python",True)
            req=dict(stage="analyze",objects=[str(obj)],timeout=5,backend="python",max_states=1,
                     root_retry=True,ordered_retry=True,coordinates=[])
            for coords in ([],[[[str(src),3],[str(src),2]]]):
                result=isolated(dict(req,coordinates=coords),script)
                self.assertTrue(result["ok"],result)
                stats=result["stats"]
                self.assertEqual((stats["entry_count"],stats["retry_candidate_roots"],
                                  stats["retry_ordered_roots"],stats["retry_roots"]),(2,2,1,1))

    def test_prefix_audit_is_ordered_and_never_joins_siblings_or_roots(self):
        nodes=[dict(parent=p,site=s) for p,s in
               [(None,"entry"),(0,"src"),(0,"other_branch"),(None,"other_root"),
                (1,"dst"),(0,"unused_src"),(5,"dst2"),(1,"other")]]
        run=SimpleNamespace(nodes=nodes,src={(1,"tag"):True},sinks={i:True for i in (2,3,4,6)})
        observations={(s,t):set() for s,t in (("src","dst"),("src","other_branch"),("src","other_root"),
            ("unused_src","dst2"),("dst","src"),("src","other"))}
        audit_prefixes(run,lambda site:site,observations)
        self.assertEqual(observations[("src","dst")],{"ordered_locations","ordered_active_endpoints"})
        self.assertEqual(observations[("unused_src","dst2")],{"ordered_locations"})
        self.assertEqual(observations[("src","other")],{"ordered_locations"})
        for t in (("src","other_branch"),("src","other_root"),("dst","src")):
            self.assertFalse(observations[t])

    def test_posix_executable_name_role_excludes_argv_and_local_lookalikes(self):
        program={f:dict(args=["a","b","c"],variadic=False,blocks=[]) for f in ("execvp","posix_spawnp","execl")}
        program["execl"]["blocks"]=[{"id":"entry"}]
        self.assertFalse(profile(program)[1])
        rules=profile(program,posix_endpoints=True)[1]
        self.assertEqual({(r["function"],r["kind"],r["index"]) for r in rules},
                         {("execvp","pointee",0),("posix_spawnp","pointee",1)})

    def test_payload_evidence_requires_the_designated_source_cell_on_this_prefix(self):
        nodes=[dict(parent=p,site=loc) for p,loc in [(None,"a"),(0,"b"),(1,"write"),(None,"other")]]
        run=SimpleNamespace(nodes=nodes,src={(0,"data"):"a",(1,"data"):"b"},sinks={2:"sprintf"},
                            write_payload_reads={2:[(2,True,{(1,"data")})]})
        observations={(s,"write"):set() for s in ("a","b","other")}
        audit_prefixes(run,lambda site:site,observations)
        self.assertIn("payload_cell_has_source",observations["a","write"])
        self.assertNotIn("payload_cell_matches_source",observations["a","write"])
        self.assertIn("payload_cell_matches_source",observations["b","write"])
        self.assertFalse(observations["other","write"])

    def test_worker_snapshot_is_self_contained(self):
        import hashlib
        import subprocess
        import sys
        with tempfile.TemporaryDirectory() as tmp:
            script,hashes=snapshot(tmp,"python")
            for p,digest in hashes.items():
                self.assertEqual(hashlib.sha256((script.parents[1]/p).read_bytes()).hexdigest(),digest)
            subprocess.run([sys.executable,str(script),"--help"],check=True,cwd=tmp,stdout=subprocess.PIPE)

    def test_sdk_headers_are_opt_in_and_cannot_fake_config(self):
        with tempfile.TemporaryDirectory() as tmp:
            base=Path(tmp)
            root,sdk=base/"project",base/"sdk"
            root.mkdir()
            sdk.mkdir()
            src=root/"main.c"
            src.write_text("#include <leesa_test_sdk.h>\nint get(void){return FLAG;}")
            (sdk/"leesa_test_sdk.h").write_text("#define FLAG 7\n")
            args=(root,src,base/"o.bc","","")
            self.assertFalse(compile_unit(*args)["ok"])
            self.assertTrue(compile_unit(*args,sdk_dirs=[str(sdk)])["ok"])
            src.write_text("#include <config.h>\n")
            (sdk/"config.h").write_text("/* not this project's configuration */")
            self.assertFalse(compile_unit(*args,sdk_dirs=[str(sdk)])["ok"])
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def put(self, rel, body=""):
        p = self.root/rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body)
        return p

    def test_keep_cross_tree_row_but_do_not_link_it(self):
        row = dict(package="A",alarm_index=1,gt=dict(label=1),
                   function_body=dict(meta=dict(source_root_dir=str(self.root/"A"))),
                   source_contexts=[dict(role="gt_source",resolved_path=str(self.root/"A/a.c"),line=1),
                                    dict(role="gt_sink",resolved_path=str(self.root/"B/a.c"),line=2)])
        manifest=self.put("gt.json",json.dumps(dict(records=[row])))
        self.assertEqual(corpus(manifest)[0]["status"],"source_tree_mismatch")

    def test_xsane_overlay_replaces_only_named_header_without_mutating_sources(self):
        original=self.put("xsane-0.999/include/config.h","#error stale configuration\n")
        root=original.parents[1]
        src=self.put("xsane-0.999/src/sample.c",'#include "../include/config.h"\nint f(void){return V_MINOR;}\n')
        sdk=self.root/"sdk"
        overlay=self.root/"vfs.json"
        config=self.put("generated.h",'#define PACKAGE "xsane"\n#define VERSION "0.998"\n')
        with self.assertRaises(ValueError): configure_overlay(root,config,overlay)
        config.write_text('#define PACKAGE "xsane"\n#define VERSION "0.999"\n#define HAVE_DCGETTEXT 1\n')
        configure_overlay(root,config,overlay)
        self.assertEqual(flags_for(root,src,sdk),[])
        args=(root,src,self.root/"result.bc","","")
        result=compile_unit(*args,project_flags=flags_for(root,src,sdk,overlay))
        self.assertTrue(result["ok"],result)
        self.assertFalse(result["plain"])
        self.assertEqual(original.read_text(),"#error stale configuration\n")

    def test_unsuccessful_configured_build_does_not_discard_plain_baseline(self):
        src=self.put("hello.c","int f(void){return 1;}\n")
        result=compile_unit(self.root,src,self.root/"result.bc","","",project_flags=["-include","absent.h"])
        self.assertTrue(result["plain"])
        self.assertFalse(result["ok"])

    def test_build_comparison_is_paired_and_rejects_different_endpoints(self):
        s=dict(gt_sha256="abc",budget=dict(max_states=10),backend="native",scope="unit",
               rows=1,sdk_dirs=[],worker_files_sha256={"engine.py":"xyz"})
        row=dict(package="p",alarm=0,label=1,source=["a.c",2],sink=["b.c",3],status="compile_error")
        for name in ("old","new"):
            self.put(name+"/summary.json",json.dumps(s))
        self.put("old/alarms.json",json.dumps([row]))
        row.update(status="exact_flow",analysis_ran=True)
        self.put("new/alarms.json",json.dumps([row]))
        report=compare(self.root/"old",self.root/"new")
        self.assertEqual(report["totals"],{"compiled_row_gained":1,"exact_true_gained":1,"searched_gained":1})
        row["sink"]=["b.c",4]
        self.put("new/alarms.json",json.dumps([row]))
        with self.assertRaisesRegex(ValueError,"changed ground truth"):
            compare(self.root/"old",self.root/"new")

    def test_do_not_resolve_headers_from_old_patch_trees_or_nested_config(self):
        self.put(".pc/patch/inc/lib.h")
        self.put("src/inc/lib.h")
        self.assertEqual(include_dir(self.root,"lib.h"),self.root/"src/inc")
        self.put("vendor/lib.h")
        self.assertIsNone(include_dir(self.root,"lib.h"))
        self.put("vendor/config.h")
        self.assertIsNone(include_dir(self.root,"config.h"))

    def test_header_is_not_a_translation_unit(self):
        header=self.put("sub/decl.h")
        self.assertEqual(unit_for(self.root,header),(None,"no_direct_including_unit"))
        a=self.put("sub/a.c",'#include "decl.h"')
        self.assertEqual(unit_for(self.root,header),(a,None))
        self.put("sub/b.cpp",'#include "decl.h"')
        self.assertEqual(unit_for(self.root,header),(None,"ambiguous_including_unit"))

    def test_ambiguous_header_requires_actual_compiler_include(self):
        header=self.put("sub/decl.h","int declared(void);\n")
        other=self.put("sub/other.c",'#include "decl.h"\n')
        active=self.put("sub/a.c",'#include "decl.h"\nint f(void){return 1;}\n')
        skipped=self.put("sub/b.c",'#if 0\n#include "decl.h"\n#endif\nint g(void){return 1;}\n')
        rows=[dict(root=str(self.root), package="p", source=[str(header),1],sink=[str(p),2])
              for p in (active, skipped)]
        groups,units=group_units(rows,paired_headers=True)
        self.assertNotIn(other,units)
        for src,expected in ((active,[str(header)]),(skipped,[])):
            required=groups[(src,)][0]["required_header"]
            result=compile_unit(self.root,src,self.root/"out.bc","","",required_headers=[required])
            self.assertTrue(result["ok"])
            self.assertEqual(result["verified_headers"],expected)

    def test_root_fair_queue_rotates_and_reactivates_empty_root(self):
        from worklist import CoverageQueue, RootFairQueue
        queue=RootFairQueue(CoverageQueue,None)
        def push(fn,i):
            queue.append({"stack":[dict(fn=fn,block=0,i=i)]})
        def pop():
            return queue.pop()["stack"][0]["fn"]
        push("a",0)
        push("a",1)
        push("b",0)
        self.assertEqual((pop(),pop()),("a","b"))
        push("b",1)
        self.assertEqual((pop(),pop()),("a","b"))
        self.assertEqual(len(queue),0)
