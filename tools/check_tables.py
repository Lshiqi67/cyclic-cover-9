#!/usr/bin/env python3
"""Check the published Lean data using only the Python standard library.

This checks the witness and all listed multisets. Completeness of the list
is a separate mathematical obligation. No Lean code is executed here.
"""

import argparse
import hashlib
import re
import sys
from collections import Counter
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "src"
ROW_COUNT = 952
FLIPS = (0,) + tuple(1 << bit for bit in range(9))
REVERSE = tuple(int(f"{x:09b}"[::-1], 2) for x in range(512))
PAIR = re.compile(r"\((0x[\da-fA-F]+),(0x[\da-fA-F]+)\)")
Row = tuple[int, ...]


def definitions(path: Path) -> dict[str, str]:
    """Read the small literal syntax used here, with indented continuation lines."""
    text = path.read_text(encoding="utf-8-sig")
    text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    result = {}
    for name, body in re.findall(r"^def[ \t]+(\w+)\b(.*?)(?=^\S|\Z)", text, re.M | re.S):
        if name in result:
            raise ValueError(f"{path.name} repeats definition {name}")
        result[name] = re.sub(r"\s+", "", body)
    return result


def read_rows(path: Path) -> list[tuple[int, int]]:
    """Follow the actual batch concatenation and reject unparsed row text."""
    defs = definitions(path)
    match = re.fullmatch(r":ListRow:=(batch\d+(?:\+\+batch\d+)*)", defs.get("table", ""))
    if not match:
        raise ValueError("missing or malformed table declaration")
    names = match[1].split("++")
    if Counter(names) != Counter(name for name in defs if re.fullmatch(r"batch\d+", name)):
        raise ValueError("table must reference each declared batch exactly once")
    rows = []
    for name in names:
        body = re.fullmatch(r":ListRow:=\[(.+)\]", defs[name])
        if not body:
            raise ValueError(f"malformed list in {name}")
        pairs = list(PAIR.finditer(body[1]))
        if not pairs or ",".join(p[0] for p in pairs) != body[1]:
            raise ValueError(f"malformed row in {name}")
        rows.extend((int(p[1], 16), int(p[2], 16)) for p in pairs)
    if len(rows) != ROW_COUNT:
        raise ValueError(f"expected {ROW_COUNT} rows, found {len(rows)}")
    return rows


def covered(words: Row) -> set[int]:
    return {word ^ flip for word in words for flip in FLIPS}


def windows(cycle: str) -> Row:
    """Read a nine-bit window at every start, even on cycles shorter than nine."""
    n = len(cycle)
    return tuple(
        int("".join(cycle[(i + j) % n] for j in range(9)), 2)
        for i in range(n)
    )


def check_witness(path: Path) -> dict[int, int]:
    defs = definitions(path)
    bits = re.fullmatch(
        r"\(i:Nat\):Bool:=decide\(\(0b([01]{71})/2\^\(70-i\)\)%2=1\)",
        defs.get("rosin", ""),
    )
    hint = re.fullmatch(
        r"\(t:Nat\):Nat:=\((0x[\da-fA-F]+)/2\^\(7\*t\)\)%128",
        defs.get("position", ""),
    )
    if not bits or not hint:
        raise ValueError("expected the 71-bit rosin literal and packed position hints")
    words = windows(bits[1])
    # Each starting position contributes once to each of its ten targets.
    hits = Counter(word ^ flip for word in words for flip in FLIPS)
    if len(hits) != 512:
        raise ValueError("the 71-bit witness misses a target")
    multiplicities = Counter(hits.values())
    if multiplicities != {1: 391, 2: 51, 3: 63, 4: 7}:
        raise ValueError("unexpected coverage multiplicities for the 71-bit witness")
    positions = int(hint[1], 16)
    if positions.bit_length() > 512 * 7:
        raise ValueError("extra bits in position hints")
    for target in range(512):
        index = (positions >> (7 * target)) & 127
        if index >= 71 or (target ^ words[index]).bit_count() > 1:
            raise ValueError(f"invalid position hint for target {target}")
    return dict(sorted(multiplicities.items()))


def components(words: Row) -> int:
    """Count weak components on endpoints of the supplied edges only."""
    graph: dict[int, set[int]] = {}
    for word in words:
        src, dst = word >> 1, word & 255
        graph.setdefault(src, set()).add(dst)
        graph.setdefault(dst, set()).add(src)
    unseen = set(graph)
    count = 0
    while unseen:
        count += 1
        stack = [unseen.pop()]
        while stack:
            new = graph[stack.pop()] & unseen
            unseen.difference_update(new)
            stack.extend(new)
    return count


def check_row(packed: int, mask: int) -> tuple[Row, int, int]:
    if packed.bit_length() > 630 or mask.bit_length() > 256:
        raise ValueError("extra bits in packed row or cut mask")
    # The first word occupies the least significant nine bits.
    words = tuple(sorted((packed >> (9 * i)) & 511 for i in range(70)))
    if Counter(w >> 1 for w in words) != Counter(w & 255 for w in words):
        raise ValueError("unbalanced vertex degrees")
    if len(covered(words)) != 512:
        raise ValueError("incomplete radius-one coverage")

    # Check connectivity independently of the supplied cut. Constant loops
    # can be padding and must not account for the separation.
    core = tuple(w for w in words if w not in (0, 511))
    parts = components(core)
    if parts < 2:
        raise ValueError("nonconstant edges are not separated")
    for word in words:
        if ((mask >> (word >> 1)) ^ (mask >> (word & 255))) & 1:
            raise ValueError(f"edge {word} crosses the cut")
    if len({(mask >> (w >> 1)) & 1 for w in core}) != 2:
        raise ValueError("cut needs a nonconstant edge on each side")
    return words, components(words), parts


def orbit(row: Row) -> set[Row]:
    # Each row is a multiset. Only the outer collection is a set.
    return {
        tuple(sorted((REVERSE[w] if reverse else w) ^ flip for w in row))
        for reverse in (False, True)
        for flip in (0, 511)
    }


def count_by_size(rows: dict[Row, int]) -> dict[int, int]:
    """Invert padding by zero loops, retaining every loop labelled 511.

    At fixed size, deleting the prescribed number of zeros is injective
    and preserves balance. Coverage must be checked again. Every smaller
    balanced cover pads to a row if the published list is complete.
    """
    counts = dict.fromkeys(range(62, 71), 0)
    for row in rows:
        for drop in range(min(8, row.count(0)) + 1):
            # Zeros come first in the sorted row.
            if len(covered(row[drop:])) == 512:
                counts[70 - drop] += 1
    return counts


def check_example(rows: dict[Row, int]) -> list[str]:
    """Verify the two cycles in the paper and their displayed concatenation."""
    a = "101101000101011000111101111101111110010010111010100111000010000001"
    b = "1001"
    left, right = windows(a), windows(b)
    if right != (307, 102, 204, 409):
        raise ValueError("unexpected windows in the short cycle, in starting-position order")
    row = tuple(sorted(left + right))
    if (len(left), len(right)) != (66, 4) or row not in rows:
        raise ValueError("the 66 + 4 example does not match a listed row")
    if {w >> 1 for w in left} & {w >> 1 for w in right}:
        raise ValueError("the example cycles share an eight-bit vertex")
    u, v = covered(left), covered(right)
    joined = len(covered(windows(a + b)))
    if (len(u), len(v), len(u & v), len(u | v), joined) != (484, 40, 12, 512, 494):
        raise ValueError("unexpected coverage in the two-cycle example")
    return [
        f"66 + 4 example in Lean row {rows[row]} with disjoint vertex sets",
        f"Short-cycle windows in starting-position order {right}",
        f"Targets covered separately {len(u)} and {len(v)}, overlap {len(u & v)}, "
        f"union {len(u | v)}, concatenation {joined}",
    ]


def check_tables(src: Path) -> tuple[bytes, list[str]]:
    multiplicities = check_witness(src / "Upper.lean")
    seen: dict[Row, int] = {}
    original, reduced = Counter(), Counter()
    for number, (packed, mask) in enumerate(read_rows(src / "Table.lean"), 1):
        try:
            row, before, after = check_row(packed, mask)
        except ValueError as error:
            raise ValueError(f"row {number} - {error}") from error
        if row in seen:
            raise ValueError(f"row {number} duplicates the multiset in row {seen[row]}")
        seen[row] = number
        original[before] += 1
        reduced[after] += 1

    sizes = Counter()
    for row, number in seen.items():
        family = orbit(row)
        if not family <= seen.keys():
            raise ValueError(f"row {number} is missing a symmetry image")
        if row == min(family):
            sizes[len(family)] += 1

    # Numeric ordering at both levels, one ASCII space between integers,
    # an LF after every row, and no header. Multiplicities are preserved.
    data = "".join(" ".join(map(str, row)) + "\n" for row in sorted(seen)).encode("ascii")
    stats = [
        "71-bit witness verified for all 512 targets and all 512 position hints",
        f"71-bit witness coverage multiplicity to target count {multiplicities}",
        f"{len(seen)} distinct balanced covers of size 70 with valid separating cuts",
        f"Closed under reversal and complement, {sizes.total()} orbits",
        f"Orbit size to count {dict(sorted(sizes.items()))}",
        f"Component count to rows {dict(sorted(original.items()))}",
        f"After deleting constant loops {dict(sorted(reduced.items()))}",
        f"Balanced covers by size {count_by_size(seen)}",
        *check_example(seen),
        f"Canonical text SHA-256 {hashlib.sha256(data).hexdigest()}",
    ]
    return data, stats


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--src", type=Path, default=SRC, help="Lean source directory")
    parser.add_argument("--export", metavar="PATH", help="write canonical rows, or - for stdout")
    args = parser.parse_args()
    try:
        data, stats = check_tables(args.src)
        if args.export == "-":
            sys.stdout.buffer.write(data)
        elif args.export:
            output = Path(args.export)
            if output.resolve() in {(args.src / f).resolve() for f in ("Table.lean", "Upper.lean")}:
                raise ValueError("export path would overwrite a Lean input")
            output.write_bytes(data)
    except (OSError, ValueError) as error:
        parser.exit(1, f"check_tables.py failed - {error}\n")
    print(*stats, sep="\n", file=sys.stderr if args.export == "-" else sys.stdout)


if __name__ == "__main__":
    main()
