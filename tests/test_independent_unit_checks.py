import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from debian_unit_checks import classify, inspect_unit
from engine import Analysis


class UnitCheckTests(unittest.TestCase):
    def test_enclosing_function_retry_starts_at_entry_not_at_annotation(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "control.c"
            path.write_text("static int zero(void) { return 0; }\n"
                            "int first(void) {\n"
                            "  if (zero()) return 7;\n"
                            "  return 9;\n}\n"
                            "int independent(int x) { return x + 2; }\n")
            build = dict(file=str(path), cwd=tmp, sha256=hashlib.sha256(path.read_bytes()).hexdigest(), flags=[])
            marked = str(path), 4
            with patch("debian_unit_checks.engine_for", return_value=Analysis):
                base, many = inspect_unit((build, 200, 10))
                trial, focused = inspect_unit((build, 200, 10, {marked}))
                _, limited = inspect_unit((build, 1, 10, {marked}))
            self.assertEqual((base["status"], trial["status"]), ("evaluated", "evaluated"))
            self.assertEqual(trial["entries"], 1)
            self.assertEqual(focused[marked], (True, []))
            self.assertEqual(limited[marked], (False, []))
            self.assertTrue(many[str(path), 6][0])
            self.assertFalse(focused[str(path), 6][0])

    def test_same_line_different_kind_is_not_a_hit(self):
        self.assertFalse(classify("Free.", ["use_after_release"]))
        self.assertFalse(classify("IntOverflow.", ["integer_underflow"]))
        self.assertFalse(classify("IntOverflow.", []))
        self.assertTrue(classify("IntUnderflow.", ["integer_underflow"]))
