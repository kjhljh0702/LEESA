from collections import Counter
from itertools import combinations
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from backends import engine_for
from engine import Analysis, EMPTY
from export import export
from frontend import load
import test_leesa as reference

try:
    native = engine_for("native")
except RuntimeError:
    native = None


@unittest.skipUnless(native, "optional native backend not built")
class NativeEngineTests(reference.EngineTests):
    engine = native


@unittest.skipUnless(native, "optional native backend not built")
class DifferentialTests(unittest.TestCase):
    def test_alias_shapes(self):
        ref=Analysis.__new__(Analysis)
        opt=native.__new__(native)
        ref.notes=Counter()
        opt.notes=Counter()
        keys=[(b,i) for b in ("A","B","*") for i in (None,0,4)]
        mem={k:EMPTY._replace(defs=frozenset([n]),symbol=n%2) for n,k in enumerate(keys)}
        for size in (0,1,2,3):
            for subset in combinations(keys,size):
                ptr=EMPTY._replace(addresses=frozenset(subset))
                self.assertEqual(ref.read(mem,ptr),opt.read(mem,ptr))
        self.assertEqual(ref.notes,opt.notes)

    def test_graph_export_identical_across_backends(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            src=root/"fixture.c"
            src.write_text("int input(void); void print_int(int); int ident(int i){return i;} "
                           "void entry(int flag){int a[2]={0}; a[0]=input(); "
                           "if(flag)a[1]=ident(a[0]); print_int(a[1]); print_int(a[0]);}")
            p=load([src],[])
            cfg=dict(entries=["entry"],sources=[dict(function="input",kind="return_value")],
                     sinks=[dict(function="print_int",kind="argument",index=0)])
            for policy in ("dfs","coverage","guided","corridor"):
                results=[]
                for backend in (Analysis,native):
                    limits=SimpleNamespace(timeout=10,max_states=200,max_depth=256,
                                max_loop_unroll=2,max_recursion_depth=3,search=policy,max_paths=50,dot=False)
                    a=backend(p,cfg,limits)
                    a.run()
                    dest=root/policy/backend.__name__
                    export(a,dest)
                    results.append({str(f.relative_to(dest)):f.read_bytes() for f in dest.rglob("*.json")})
                self.assertEqual(*results)
