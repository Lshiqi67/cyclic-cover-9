"""Check the original proof snapshot and its recorded Lean axiom reports.

This offline check uses only the Python standard library. Run verify.py
separately to rebuild the formal proof and repeat the native computations.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import sys


ROOT = Path(__file__).resolve().parents[1]
# Original SHA256SUMS.txt, excluding only the superseded README.md entry.
# Pin the inventory so that dropping a file and its line also fails the check.
MANIFEST_DIGEST = "08e96b66a9fb92b73f534ce2c61dbac7740486f7d8f41623a928466235c82928"


def check_integrity(root: Path) -> int:
    manifest = (root / "PROOF.sha256").read_bytes()
    if sha256(manifest).hexdigest() != MANIFEST_DIGEST:
        raise ValueError("PROOF.sha256 differs from the pinned proof inventory")
    entries = manifest.decode("ascii").splitlines()
    failures = []
    for line in entries:
        expected, name = line.split("  ", 1)
        path = root / name
        if not path.is_file() or path.is_symlink():
            failures.append(f"{name} is missing or is not a regular file")
        elif sha256(path.read_bytes()).hexdigest() != expected:
            failures.append(f"{name} has a different SHA-256 digest")
    if failures:
        raise ValueError("\n".join(failures))

    # Load the checked source by path, without invoking the full search.
    verify = runpy.run_path(str(root / "verify.py"))
    verify["check_axioms"]((root / "logs" / "final.log").read_text(encoding="utf-8"))
    return len(entries)


def main() -> int:
    argparse.ArgumentParser(description=__doc__).parse_args()
    try:
        count = check_integrity(ROOT)
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"Integrity check failed. {exc}", file=sys.stderr)
        return 1
    print(f"All {count} original proof files match PROOF.sha256 byte for byte.")
    print("The seven recorded theorem axiom sets in logs/final.log match verify.py.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
