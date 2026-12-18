"""Run from lean/ with python3 -B -m unittest test_seven_polygon_turn."""

from itertools import product
import re
import unittest

if __package__:
    from . import check_seven_polygon_turn as check
else:
    import check_seven_polygon_turn as check


def direct_count(rows, heading, length):
    """Enumerate short words on the raw automaton in ordinary x,y coordinates."""
    total = 0
    for word in product(range(3), repeat=length):
        state, d, x, y = 0, heading, 0, 0
        for turn in word:
            state = rows[state][turn]
            if state == -1:
                break
            d = (d + turn - 1) % 4
            dx, dy = ((1, 0), (0, 1), (-1, 0), (0, -1))[d]
            x += dx
            y += dy
        else:
            if d != 2:
                i = (length + x + y) // 2 + 76 * ((length + x - y) // 2)
                total += 1 << (120 * i)
    return total


class PolygonTurnTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = check.transitions(check.DATA.read_text())
        cls.small = check.quotient(cls.rows)

    def test_decode_and_refine(self):
        self.assertEqual(len(self.rows), 1645)
        self.assertEqual(self.rows[0], (1, 549, 1097))
        self.assertEqual(self.rows[10], (-1, -1, 76))  # Spans blocks 0 and 1.
        self.assertEqual(self.rows[-1], (1580, 1583, -1))
        self.assertEqual(sum(row.count(-1) for row in self.rows), 1128)
        self.assertEqual(len(self.small), 493)
        # A right rejection and a left rejection must not merge.
        rows = [(1, 2, 0), (0, 0, -1), (-1, 0, 0), (0, 0, -1)]
        self.assertEqual(check.quotient(rows), rows[:3])

    def test_reject_corruption(self):
        source = check.DATA.read_text()
        damaged = re.sub(r"\| 154 => \d+", "| 154 => 2047", source, count=1)
        with self.assertRaisesRegex(ValueError, "Invalid state"):
            check.transitions(damaged)
        with self.assertRaises(ValueError):
            next(check.packed_layers(self.small, 76))

    def test_short_words(self):
        for j, layer in enumerate(check.packed_layers(self.small, 6)):
            for h, packed in enumerate(layer):
                with self.subTest(length=j, heading=h):
                    self.assertEqual(packed, direct_count(self.rows, h, j))

    def test_lean_caps_and_mass(self):
        counts, maxima = check.endpoint_counts(self.small)
        source = (check.PROOFS / "CheckerboardSevenPolygonMass.lean").read_text()
        table = re.search(r"def\s+closingCaps\s*:\s*List\s+ℕ\s*:=\s*\[([\s\d,]+)\]", source)
        self.assertIsNotNone(table)
        expected = [int(c) for c in table[1].strip().rstrip(",").split(",")]
        self.assertEqual(len(expected), 29)
        self.assertEqual(counts, expected)
        self.assertIn(f"def closingTailCap : ℕ := {max(maxima)}", source)
        self.assertEqual(maxima, (2602471044928975836134, 2598351202823867552343,
                                  2594483533975575653536, 2598351202823867552343))
        self.assertEqual(check.budgets(counts), (29421, 2890, 2761))

    def test_root_schedule_and_audit(self):
        source = (check.PROOFS / "CheckerboardSevenPolygonCertificate.lean").read_text()
        audit = (check.PROOFS.parent / "CheckerboardSevenPolygonCertificateAudit.lean").read_text()
        expected = [(str(k), '0') for k in check.LENGTHS] + [('55', str(h)) for h in range(4)]
        for suffix in ("", "eq_"):
            roots = re.findall(r"ClosingBatch\.packedRoot_" + suffix + r"(\d+)_(\d+)", source)
            self.assertEqual(roots, expected)
        self.assertEqual(source.count("decide +kernel"), 1)
        names = r"ClosingBatch\.packedRoot_eq_\d+_\d+"
        roots = re.findall(names, source)
        self.assertEqual(len(set(roots)), 32)  # (55, 0) has two consumers.
        # Check consumers of the root equalities separately from the
        # trace into the recurrence, where one such equality is the caller.
        consumers = re.findall(r"``PEPSProofs\.ReadoutBorn\.closing(?:Centers|Strips)_verified,\s*"
                               r"``PEPSProofs\.ReadoutBorn\.(" + names + r")", audit)
        self.assertCountEqual(roots, consumers)

    def test_closing_recurrence_trace(self):
        audit = (check.PROOFS.parent / "CheckerboardSevenPolygonCertificateAudit.lean").read_text()
        edges = re.findall(r"\(``PEPSProofs\.ReadoutBorn\.([\w.]+),\s*"
                           r"``PEPSProofs\.ReadoutBorn\.([\w.]+)\)", audit)
        row = "ClosingBatch.packedProof_19_0_0"
        self.assertIn(("ClosingBatch.packedRoot_eq_19_0", row), edges)
        for bridge, rule in (("packedShiftMemo_cert", "packedTerminalColumn_some"),
                             ("packedPlusMemo_cert", "packedTerminalCount_succ_certificate")):
            certificate = "TenReturnData." + bridge
            self.assertIn((row, certificate), edges)
            self.assertIn((certificate, rule), edges)

    def test_full_parameter_entry(self):
        star = check.PROOFS.parent / "StarCertificate"
        source = (star / "ThroughSeven.lean").read_text()
        self.assertIn("checkerboard_joint_all_parameters", source)
        self.assertNotIn("PolygonCounts", source)
        for theorem in ("certifiedSpinChecks", "seven_windows", "polygonSeries_seven",
                        "SevenBoundary.routed_cuts", "checkerboard_joint_except_seven"):
            self.assertIn("``" + theorem, source)
        self.assertIn("'CheckerboardSevenPolygonCertificate'", (star / "verify.py").read_text())


if __name__ == "__main__":
    unittest.main()
