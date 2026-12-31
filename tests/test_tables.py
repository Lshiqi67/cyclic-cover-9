"""Black-box checks for tools/check_tables.py, including damaged inputs."""

import hashlib
import re
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / "tools" / "check_tables.py"
TABLE = (ROOT / "src" / "Table.lean").read_text(encoding="utf-8-sig")
UPPER = (ROOT / "src" / "Upper.lean").read_text(encoding="utf-8-sig")
PAIR = re.compile(r"\((0x[\da-fA-F]+),\s*(0x[\da-fA-F]+)\)")
DIGEST = "f1109165917d4ea3f9097882a9bb23ed844697c9b3e491f489656a52ef78e1ef"


def windows(cycle: str) -> list[int]:
    repeated = cycle * 9
    return [int(repeated[i:i + 9], 2) for i in range(len(cycle))]


class TableTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tmp = Path(folder.name)

    def invoke(self, *args):
        return subprocess.run(
            [sys.executable, "-B", str(TOOL), *args],
            cwd=self.tmp,
            capture_output=True,
            timeout=30,
        )

    def reject(self, message, *, table=TABLE, upper=UPPER):
        (self.tmp / "Table.lean").write_text(table, encoding="utf-8")
        (self.tmp / "Upper.lean").write_text(upper, encoding="utf-8")
        result = self.invoke("--src", ".", "--export", "rows.txt")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(message, result.stderr.decode())
        self.assertFalse((self.tmp / "rows.txt").exists())

    def test_release_statistics_and_export(self):
        result = self.invoke("--export", "rows.txt")
        self.assertEqual(result.returncode, 0, result.stderr)
        text = result.stdout.decode()
        self.assertIn("multiplicity to target count {1: 391, 2: 51, 3: 63, 4: 7}", text)
        self.assertIn("952 distinct balanced covers", text)
        self.assertIn("313 orbits", text)
        self.assertIn("{2: 150, 4: 163}", text)
        self.assertIn("{2: 68, 3: 192, 4: 192, 5: 94, 6: 36, 7: 152, 8: 186, 9: 32}", text)
        self.assertIn(
            "Balanced covers by size {62: 0, 63: 0, 64: 12, 65: 24, 66: 48, "
            "67: 112, 68: 236, 69: 472, 70: 952}",
            text,
        )
        self.assertIn("66 + 4 example in Lean row 829", text)
        self.assertIn("starting-position order (307, 102, 204, 409)", text)
        self.assertIn("484 and 40, overlap 12, union 512, concatenation 494", text)
        data = (self.tmp / "rows.txt").read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), DIGEST)
        self.assertEqual(len(data.splitlines()), 952)
        streamed = self.invoke("--export", "-")
        self.assertEqual(streamed.returncode, 0, streamed.stderr)
        self.assertEqual(streamed.stdout, data)
        self.assertIn(DIGEST, streamed.stderr.decode())

    def test_witness_multiplicities(self):
        cycle = re.search(r"0b([01]{71})", UPPER)[1]
        words = windows(cycle)
        hits = [sum((t ^ w).bit_count() <= 1 for w in words) for t in range(512)]
        self.assertEqual(Counter(hits), {1: 391, 2: 51, 3: 63, 4: 7})
        self.assertEqual(sum(hits), 71 * 10)

    def test_two_cycles(self):
        # Row 829 in the original Lean ordering, entry 17 of batch29.
        a = "101101000101011000111101111101111110010010111010100111000010000001"
        b = "1001"
        left, right = windows(a), windows(b)
        self.assertEqual(right, [307, 102, 204, 409])
        packed = int(PAIR.findall(TABLE)[828][0], 16)
        self.assertEqual(sum(w << (9 * i) for i, w in enumerate(sorted(left + right))), packed)
        self.assertTrue({w >> 1 for w in left}.isdisjoint(w >> 1 for w in right))

        def targets(words):
            return {y for y in range(512) if any((y ^ w).bit_count() <= 1 for w in words)}

        u, v = targets(left), targets(right)
        self.assertEqual((len(u), len(v), len(u & v), len(u | v)), (484, 40, 12, 512))
        self.assertEqual(len(targets(windows(a + b))), 494)

    def test_missing_row_or_batch(self):
        first = PAIR.search(TABLE)
        self.reject("found 951", table=TABLE.replace(first[0] + ",", "", 1))
        self.reject("each declared batch", table=TABLE.replace("batch00 ++ ", "", 1))

    def test_duplicate_in_different_order(self):
        first, second = PAIR.findall(TABLE)[:2]
        packed = int(first[0], 16)
        rotated = (packed >> 9) | ((packed & 511) << (9 * 69))
        original = f"({second[0]}, {second[1]})"
        duplicate = f"({rotated:#x}, {first[1]})"
        self.reject("duplicates the multiset", table=TABLE.replace(original, duplicate, 1))

    def test_bad_row_or_mask(self):
        packed, mask = PAIR.findall(TABLE)[0]
        self.reject("unbalanced", table=TABLE.replace(packed, hex(int(packed, 16) ^ 1), 1))
        self.reject("incomplete radius-one coverage", table=TABLE.replace(packed, "0x0", 1))
        self.reject("extra bits", table=TABLE.replace(packed, hex(1 << 630), 1))
        self.reject("nonconstant edge on each side", table=TABLE.replace(mask, "0x0", 1))
        # Flipping one endpoint of a non-loop edge must invalidate the cut.
        words = [(int(packed, 16) >> (9 * i)) & 511 for i in range(70)]
        vertex = next(w >> 1 for w in words if w not in (0, 511))
        broken = int(mask, 16) ^ (1 << vertex)
        self.reject("crosses the cut", table=TABLE.replace(mask, hex(broken), 1))
        self.reject("malformed row", table=TABLE.replace(mask, "0xg", 1))

    def test_bad_witness_or_position(self):
        zero = re.sub(r"0b[01]{71}", "0b" + "0" * 71, UPPER, count=1)
        self.reject("witness misses", upper=zero)
        hint = re.search(r"0x[\da-fA-F]+", UPPER)[0]
        bad = UPPER.replace(hint, hex(int(hint, 16) | 127), 1)
        self.reject("invalid position hint for target 0", upper=bad)


if __name__ == "__main__":
    unittest.main()
