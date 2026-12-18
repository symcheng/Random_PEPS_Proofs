"""Small checks for the D = 7 generator. The complete Lean audit runs separately."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import emit_seven_spin_blocks as gen
else:
    import emit_seven_spin_blocks as gen

rows, src = gen.ROWS, gen.SRC

reps, sizes = rows["orbit_data"]()
bodies = gen._cached_rows(src)


def reference_length(w):
    # Sort by transpositions, independently of the paper's cycle traversal.
    p = list(w)
    n = 0
    for i in range(8):
        if p[i] != i:
            k = p.index(i)
            p[k], p[i] = p[i], p[k]
            n += 1
    return n


def reference_slot(w, mask, left):
    # Mimic Lean's packedDelete by swapping destination labels.
    z = list(w)
    for i in reversed(range(8)):
        if not mask & (1 << (i // 2)):
            k = z.index(i)
            z[k], z[i] = z[i], z[k]
    order = sorted(range(8), key=z.__getitem__) if left else z
    return reference_length(z), int("".join(map(str, order)), 8)


class Endpoints(unittest.TestCase):
    def test_layout(self):
        cycle = (1, 2, 3, 4, 5, 6, 7, 0)
        self.assertNotEqual(gen.endpoint(cycle, True), gen.endpoint(cycle, False))
        for w in (cycle, reps[0], reps[77], (2, 4, 1, 5, 7, 6, 0, 3)):
            for left in (True, False):
                code = gen.endpoint(w, left)
                self.assertLess(code, 2**435)
                self.assertEqual(code % 8, reference_length(w))
                for i in range(16):
                    block = (code >> (3+27*i)) & (2**27-1)
                    self.assertEqual((block % 8, block >> 3), reference_slot(w, i, left))

    def test_cache_sample(self):
        for b in (77, 0, 2):
            words = gen._unpack_row(b, bodies[b], reps[b], sizes[b])
            self.assertEqual(len(words), sizes[b])
            self.assertEqual(min(words), reps[b])
            for w in words:
                self.assertEqual(gen.endpoint(w, False) >> 411, int("".join(map(str, w)), 8))
        self.assertEqual(gen._unpack_row(0, bodies[0], reps[0], sizes[0])[0], (5,1,7,3,4,0,6,2))
        self.assertEqual(gen._unpack_row(77, bodies[77], reps[77], sizes[77]), [reps[77]])

    def test_invalid_endpoints(self):
        for w in ((), (0,)*8, (1,2,3,4,5,6,7,8), (False,1,2,3,4,5,6,7)):
            with self.assertRaises(ValueError):
                gen.endpoint(w, True)
        with self.assertRaises(ValueError):
            gen.endpoint(reps[0], 1)

    def test_bad_row(self):
        chunks = bodies[0].split(",")
        packed = int(chunks[0])
        swapped = (packed >> 48 << 48) | ((packed & 0xffffff) << 24) | (packed >> 24 & 0xffffff)
        for bad in (chunks[1:], chunks[::-1], [chunks[1]] + chunks[1:],
                    [str(swapped)] + chunks[1:], [str(1 << 96)] + chunks[1:],
                    ["0"] + chunks[1:], ["-1"] + chunks[1:], ["abc"] + chunks[1:]):
            with self.assertRaises(ValueError):
                gen._unpack_row(0, ",".join(bad), reps[0], sizes[0])

    def test_bad_index(self):
        data = (src / "ReadoutWickEightSixCachedOrbitData.lean").read_text()
        for invalid in (data.replace("cachedOrbit000, cachedOrbit001", "cachedOrbit001, cachedOrbit000"),
                        data.replace("cachedOrbit077", "cachedOrbit078", 1),
                        data.replace("cachedOrbit077,", "")):
            with patch.object(Path, "read_text", return_value=invalid), self.assertRaises(ValueError):
                gen._cached_rows(src)

    def test_bad_metadata(self):
        for words, lengths in ((reps[:-1], sizes), (reps, sizes[:-1]), (reps[::-1], sizes),
                               ([reps[1]] + reps[1:], sizes), (reps, [0] + sizes[1:])):
            with self.assertRaises(ValueError):
                gen.packed_inputs(src, words, lengths)

    def test_moment_blocks(self):
        ids = (77, 79, 80)
        sample = [reps[i] for i in ids]
        lengths = [sizes[i] for i in ids]
        children = [gen._unpack_row(i, bodies[i], reps[i], sizes[i]) for i in ids]
        expected = []
        for a, x in enumerate(sample):
            for b, orbit in enumerate(children):
                if rows["direct"](lengths, a, b):
                    nums = [7**14 * sum(map(abs, rows["BOND"]["sectors"](7, x, w))) for w in orbit]
                    self.assertTrue(all(k.denominator == 1 for k in nums))
                    expected.append((a, b, list(map(int, nums))))
        self.assertEqual(len(expected), 6)
        # Replace only the 148-row input reader. The full public arithmetic
        # path runs on the three tiny, independently decoded cached orbits.
        with patch.object(gen, "_child_orbits", return_value=children):
            for size in (8, 1, 5, 16):
                result = list(gen.moment_blocks(src, sample, lengths, size))
                self.assertEqual([(a, b) for a, b, _ in result], [(a, b) for a, b, _ in expected])
                for (_, _, blocks), (_, _, nums) in zip(result, expected):
                    self.assertEqual(len(blocks), (len(nums)+size-1)//size)
                    for i, pair in enumerate(blocks):
                        segment = nums[i*size:(i+1)*size]
                        self.assertEqual(pair, (sum(segment), sum(k*k for k in segment)))
                    self.assertEqual(tuple(map(sum, zip(*blocks))), (sum(nums), sum(k*k for k in nums)))

    def test_bad_block_size(self):
        for n in (None, 0, -1, 1.5, True):
            with self.assertRaises(ValueError):
                next(gen.moment_blocks(src, reps, sizes, n))


class ProofGeneration(unittest.TestCase):
    def test_triangle(self):
        shape = [1, 1]
        data = [[(4, 16), (2, 4)], [(0, 0), (1, 1)]]
        valid = [(0, 0, [(4, 16)]), (0, 1, [(2, 4)]), (1, 1, [(1, 1)])]
        self.assertEqual(gen.checked_blocks(data, shape, valid)[0][1], [(2, 4)])
        for bad in (valid[:-1], valid + valid[:1], valid + [(1, 0, [(0, 0)])],
                    [(0, 0, [(4, 15)])] + valid[1:], [(0, 0, [(3, 16)])] + valid[1:],
                    [(0, 0, [(1, 1), (3, 15)])] + valid[1:]):
            with self.assertRaises(ValueError):
                gen.checked_blocks(data, shape, bad)

    def test_lean_cases(self):
        count = 0
        for a in range(148):
            proof = gen.parent_proof(a, sizes)
            self.assertIn(f"parentChecks candidateMoments {a} := by", proof)
            self.assertEqual(proof.count("    · "), 148)
            self.assertIn("  decide +kernel\n\nend ", proof)
            for b in range(148):
                use = f"leftOk{a:03} rightOk{b:03} blocks{a:03}_{b:03}"
                self.assertEqual(proof.count(use), int(rows["direct"](sizes, a, b)))
            count += proof.count("pairCheck_of_blocks")
        self.assertEqual(count, 11026)
        self.assertNotIn("checkedEnds_split", gen.endpoint_proofs(77, 1))
        self.assertEqual(gen.endpoint_proofs(8, 384).count("checkedEnds_split"), 15)

    def test_invalid_source(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            path = directory / "Inputs.lean"
            path.write_text("-- private file\n")
            with self.assertRaises(ValueError):
                gen.module(directory, "Inputs", [], "")
            self.assertEqual(path.read_text(), "-- private file\n")
            other = directory / "Trial.lean"
            gen.module(directory, "Trial", [], "-- test")
            stamp = other.stat().st_ino
            gen.module(directory, "Trial", [], "-- test")
            self.assertEqual(other.stat().st_ino, stamp)
            gen.module(directory, "Trial", [], "-- update")
            self.assertIn("-- update", other.read_text())


if __name__ == "__main__":
    unittest.main()
