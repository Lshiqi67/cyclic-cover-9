"""Cross-check the typesetting inputs, verification records and review links."""

from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


class ArtifactTests(unittest.TestCase):
    def test_manuscript_references(self):
        paper = read("paper/covering.tex")
        self.assertIn(r"\documentclass{amsart}", paper)
        self.assertIn(r"\bibliographystyle{amsplain}", paper)
        keys = set(re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", paper))
        sources = set(re.findall(r"@\w+\{(\w+),", read("paper/references.bib")))
        compiled = set(re.findall(r"\\bibitem\{(\w+)\}", read("paper/covering.bbl")))
        self.assertEqual(len(keys), 6)
        self.assertEqual(keys, sources)
        self.assertEqual(keys, compiled)
        labels = re.findall(r"\\label\{([^}]+)\}", paper)
        self.assertEqual(len(labels), len(set(labels)))
        self.assertTrue(set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", paper)) <= set(labels))

    def test_paper_and_readme_witness(self):
        witness = re.search(r"0b([01]{71})\b", read("src/Upper.lean"))[1]
        for path in ("paper/covering.tex", "README.md"):
            self.assertEqual(re.findall(r"(?<![01])[01]{71}(?![01])", read(path)), [witness])
        paper = read("paper/covering.tex")
        example = re.search(r'"([01]{66})"', read("tools/check_tables.py"))[1]
        self.assertIn(example, paper)
        self.assertIn(r"\(B\) & \texttt{1001}", paper)
        self.assertIn("python -B -X utf8 -u verify.py -j 18 --control --replay", paper)
        self.assertTrue((ROOT / "paper/covering.pdf").read_bytes().startswith(b"%PDF-"))

    def test_paper_trees(self):
        paper = read("paper/covering.tex").replace("{,}", "")
        parsed = [tuple(map(int, re.findall(r"\d+", line))) for line in paper.splitlines()
                  if re.match(r"^[89] & ", line)]
        self.assertEqual(len(parsed), 2)
        records = read("logs/rebuild.log").splitlines()
        roots = int(records[0].split()[1])
        for row, record in zip(parsed, records[1:3]):
            k, nodes, splits, blocked, points, depth = map(int, re.findall(r"\d+", record))
            self.assertEqual(row, (k, roots, nodes, splits, blocked, points, depth))
            self.assertEqual(nodes, roots + 2 * splits)
            self.assertEqual(nodes, splits + blocked + points)
            roots = points

    def test_review_links(self):
        for path in ("README.md", "NOTICE.md", "docs/verification.md"):
            for dest in re.findall(r"\]\(([^)]+)\)", read(path)):
                if dest.startswith(("https://", "#")):
                    continue
                full = (ROOT / path).parent / dest.split("#")[0]
                self.assertTrue(full.resolve().is_relative_to(ROOT))
                self.assertTrue(full.exists(), (path, dest))

    def test_recorded_replay_scope(self):
        driver = runpy.run_path(str(ROOT / "verify.py"))
        base = driver["OLD"] + driver["FAST"] + driver["REST"]
        transcript = read("logs/release-base.log")
        self.assertIn("BASE ONLY", transcript)
        self.assertIn("dropped = false", transcript)
        self.assertEqual(re.findall(r"^replaying (\w+)$", transcript, re.M), base)
        self.assertEqual(re.findall(r"^replaying (\w+)$", read("logs/final.log"), re.M),
                         driver["LAST"])
        self.assertEqual({p.stem for p in (ROOT / "src").glob("*.lean")},
                         set(driver["ALL"]) | {"Negative"})


if __name__ == "__main__":
    unittest.main()
