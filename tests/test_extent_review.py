from pathlib import Path
import sys
import json
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"benchmarks"))
from compiler_extent_review import compile_unit, diagnose
from write_extent_audit import classify, sha
from write_checks import check_inputs


class CompilerExtentTests(unittest.TestCase):
    def test_truncation_is_not_an_overflow_warning(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            f=root/"a.c"
            f.write_text('#include <stdio.h>\nextern void consume(char *);\n'
                         'void f(void){char d[3];\n'
                         'snprintf(d,sizeof d,"%s","hello");consume(d);\n'
                         'sprintf(d,"%s","hello");consume(d);}\n')
            result=diagnose(f,[],root)
            self.assertEqual(result["status"],"compiled")
            self.assertEqual({(s[0],s[1]) for s in result["warnings"]},{(str(f),5)})

    def test_replay_overlay_never_modifies_original(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/"src"
            root.mkdir()
            (root/"sub").mkdir()
            f=root/"sub/a.c"; original=root/"size.h"
            original.write_text('#error incorrect header\n')
            f.write_text('#include "../size.h"\nint f(void){return N;}\n')
            header=Path(tmp)/"configured.h";header.write_text('#define N 4\n')
            overlay=Path(tmp)/"vfs.json"
            overlay.write_text(json.dumps({"version":0,"use-external-names":False,"roots":[
                {"type":"file","name":str(original),"external-contents":str(header)}]}))
            res=compile_unit(dict(file=str(f),cwd=str(root),flags=["-ivfsoverlay",str(overlay)],sha256=sha(f)))
            self.assertEqual(res["status"],"compiled")
            self.assertTrue(res["verified_clang_preprocessing"])
            self.assertEqual(original.read_text(),'#error incorrect header\n')

    def test_compile_failure_and_multiple_calls_are_not_negatives(self):
        self.assertEqual(classify([]),"no_modeled_write_at_line")
        self.assertEqual(classify([{"status":"fits_capacity"},{"status":"unknown_capacity"}]),"mixed_calls")
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/"missing.c"
            self.assertEqual(diagnose(src,[],Path(tmp))["status"],"compile_error")

    def test_optional_check_separates_bitcode_and_compiler_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            src=Path(tmp)/"sample.c"
            src.write_text('#include <string.h>\nvoid f(void){char d[4];memset(d,0,4);}\n')
            c,bc=check_inputs([src,src.with_suffix(".bc")],[])["units"]
            self.assertEqual(c["bounds"]["sites"][0]["status"],"fits_capacity")
            self.assertEqual(c["compiler"],{"status":"compiled","warnings":[]})
            self.assertEqual(bc["status"],"requires_source_translation_unit")
