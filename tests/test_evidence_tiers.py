import unittest
from benchmarks.evidence_tiers import indexed, metrics, tier


class EvidenceTierTests(unittest.TestCase):
    def test_ties_are_not_decided_by_manifest_order(self):
        pairs=[(2,1),(2,0),(1,1),(0,0)]
        result=metrics(pairs)
        self.assertEqual(result,metrics(reversed(pairs)))
        self.assertEqual(result["auc"],0.625)
        self.assertAlmostEqual(result["average_precision"],(0.5+2/3)/2)
        self.assertEqual(metrics([(0,0),(0,1)])["auc"],0.5)

    def test_review_only_does_not_cross_executables(self):
        self.assertEqual(tier("separate_executables",False,False,["size_arithmetic"]),0)
        self.assertEqual(tier("absent_from_mlock_executable",False,False,["nonliteral_format"]),0)
        self.assertEqual(tier("no_endpoint_ir",False,False,["size_arithmetic"]),1)
        self.assertEqual(tier("no_endpoint_ir",False,True,[]),2)

    def test_reject_duplicate_and_single_class(self):
        with self.assertRaises(ValueError):
            indexed([dict(package="a",alarm=0)]*2)
        with self.assertRaises(ValueError):
            metrics([(1,1)])
