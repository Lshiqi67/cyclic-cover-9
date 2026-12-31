#!/usr/bin/env python3
"""Recount the first four layers of 70-window profiles using only Python.

Index each word by its binary value. Keep both orientations and both bit
complements. Test the projected covering inequality on every word, without
the diagonal grouping or interval pruning used by the Lean enumeration.
These are counts of tables satisfying necessary conditions for a cover.
"""

from itertools import product

EXPECTED = (23, 192, 4146, 286560)


def lifts(parent):
    """Enumerate all nonnegative child tables with both margins equal to parent."""
    half = len(parent)
    choices = []
    for i in range(half // 2):
        # The four cells are 0i0, 0i1, 1i0, 1i1. Only the first cell is free.
        row0, row1 = parent[i], parent[i + half // 2]
        col0, col1 = parent[2 * i], parent[2 * i + 1]
        if row0 + row1 != col0 + col1:
            raise ValueError("inconsistent parent margins")
        choices.append(range(max(0, row0 - col1), min(row0, col0) + 1))

    for corners in product(*choices):
        child = [0] * (2 * half)
        for i, x in enumerate(corners):
            j = 2 * i
            child[j] = x
            child[j + 1] = parent[i] - x
            child[half + j] = parent[j] - x
            child[half + j + 1] = parent[j + 1] - child[j + 1]
        yield child


def feasible(counts, k, neighbors):
    """A matching prefix contributes 10-k words and each neighbor contributes one."""
    demand = 1 << (9 - k)
    for i, adjacent in enumerate(neighbors):
        covered = (10 - k) * counts[i]
        for j in adjacent:
            covered += counts[j]
        if covered < demand:
            return False
    return True


def main():
    for k, expected in enumerate(EXPECTED, 1):
        neighbors = [tuple(i ^ (1 << b) for b in range(k)) for i in range(1 << k)]
        if k == 1:
            candidates = ((a, 70 - a) for a in range(71))
        else:
            candidates = (child for parent in previous for child in lifts(parent))
        accepted = set()
        tested = 0
        for counts in candidates:
            tested += 1
            if feasible(counts, k, neighbors):
                key = bytes(counts)  # Each cell is between 0 and 70.
                if key in accepted:
                    raise ValueError(f"duplicate profile at k={k}")
                accepted.add(key)
        print(f"k={k}  candidates={tested:,}  feasible={len(accepted):,}", flush=True)
        if len(accepted) != expected:
            raise SystemExit(f"Count mismatch at k={k}, expected {expected:,}")
        previous = accepted


if __name__ == "__main__":
    main()
