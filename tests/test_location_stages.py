from pathlib import Path
import sys
import tempfile
import unittest

from frontend import load
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"benchmarks"))
from location_stages import replay, stage
from juliet_lifetime_coordinates import classify, check_pair


class LocationStagesTests(unittest.TestCase):
    def test_comparison_retains_annotation_identity_after_json_roundtrip(self):
        a=dict(case="one.c",cwe=415,status="evaluated",flaws=[["one.c",2,415]])
        check_pair(a,dict(a,flaws=[("one.c",2,415)]))
        for b in (dict(a,cwe=416),dict(a,flaws=[("one.c",3,415)]),dict(a,status="build_error")):
            with self.assertRaises(ValueError): check_pair(a,b)

    def test_token_presence_lowering_and_promotion_are_separate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            header=root/"defs.h"
            header.write_text("#define CONST_VAL 3\n")
            for ext in ("c","cpp"):
                src=root/("src."+ext)
                src.write_text('#include "defs.h"\nextern void use(int);\nint f(void) {\n'
                               '#if 0\nreturn 99;\n#endif\n/* blank */\n'
                               'int x = CONST_VAL;\nuse(x);\nreturn 0;\n}\n')
                entered,pp,non_delimiter,(raw,calls),(optimized,opt_calls)=replay((str(src),tmp,()))
                self.assertIn(str(header),entered)
                pos=lambda line:(str(src),line)
                lookup=lambda p:stage(p[0] in entered,p in pp,p in raw,p in optimized)
                self.assertEqual(lookup((str(header),1)),"no_expanded_token_at_line")
                self.assertEqual(lookup((str(root/"other.h"),9)),"file_not_observed")
                for line in (5,7): self.assertEqual(lookup(pos(line)),"no_expanded_token_at_line")
                self.assertEqual(lookup(pos(2)),"token_without_ir_location")
                self.assertEqual(lookup(pos(8)),"removed_by_promotion")
                self.assertEqual(lookup(pos(9)),"present_after_promotion")
                self.assertNotIn(pos(8),calls)
                self.assertIn(pos(9),calls & opt_calls)
                self.assertIn(pos(11),pp-non_delimiter)
                self.assertIn(pos(9),non_delimiter)

    def test_default_remains_promoted_and_callback_is_never_given_raw_bitcode(self):
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/"f.c"
            src.write_text("int f(int a){int b=a;return b;}\n")
            def ops(**kw):
                return [i["op"] for b in load([src],[],**kw)["f"]["blocks"] for i in b["instructions"]]
            self.assertEqual(ops(),ops(promote=True))
            self.assertNotIn("alloca",ops())
            self.assertIn("alloca",ops(promote=False))
            with self.assertRaises(ValueError):
                load([src],[],promote=False,inspect_ssa=lambda *_:None)

    def test_first_release_is_evidence_not_terminal_or_nearest_location(self):
        role=dict(lifetime_sites=[("b.c",12,415)],lifetime_pairs=[("a.c",10,"b.c",12,415)])
        self.assertEqual(classify([("b.c",12,415)],role),"terminal")
        self.assertEqual(classify([("a.c",10,415)],role),"first_release_only")
        for wrong in (("a.c",11,415),("x.c",10,415),("a.c",10,416)):
            self.assertEqual(classify([wrong],role),"unmatched")
        with self.assertRaises(ValueError):
            classify([],dict(role,lifetime_sites=[]))
