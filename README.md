# The minimum length of a binary cyclic (9,1)-covering sequence

**Shiqi Liu** · Dalian University of Technology · Preprint, 31 December 2026

[Read the paper](paper/covering.pdf) · [LaTeX source](paper/covering.tex) · [Lean review guide](docs/verification.md) · [Axiom reports](logs/final.log) · [BibTeX](paper/citation.bib)

**The minimum length is 71.** Read nine consecutive bits from every position of a binary ring, wrapping around the end. Every one of the 512 binary nine-bit targets must be within Hamming distance one of a window. Windows may repeat. The following length-71 solution is due to [Christopher D. Rosin, Figure 5](https://arxiv.org/pdf/2505.23881v1#page=19).

```text
01011101010011100001000000110110011001101101000101011000111101111110010
```

This repository contains a computer-assisted lower bound excluding **every positive length through 70**. The Lean proof of optimality uses two native evaluations. A separate classification result uses a third. The work has not undergone external peer review.

## Inspect the theorem

[Ring.lean](src/Ring.lean) defines cyclic windows and coverage. [Optimal.lean](src/Optimal.lean) exports the following results in the `Nine` namespace.

```lean
optimal      : Covers 71 rosin ∧ ∀ n s, Covers n s → 71 ≤ n
no70         : ¬ ∃ s, Covers 70 s
least_length : (∃ s, Covers 71 s) ∧ ∀ n, (∃ s, Covers n s) → 71 ≤ n
```

Each window is a directed edge from its first eight bits to its last eight. A covering ring produces a balanced multiset of edges. For shorter rings, adding zero self-loops to the **multiset** gives mass 70 without needing a longer covering ring. Exhaustive lifting of projected word counts places a symmetry representative of every candidate in a table. Each row has a cut with a nonconstant edge on both sides and no crossing edge. A single cyclic walk, even after the added loops, cannot have that property.

| Result | Where to review it | Native evaluation axioms |
|---|---|---:|
| The 71-bit witness and all 952 cut certificates | [Upper](src/Upper.lean), [Separation](src/Separation.lean), [Table](src/Table.lean) | 0 |
| The implication from two explicit Boolean hypotheses to optimality | [Boundary](src/Boundary.lean), [report](logs/boundary.log) | 0 |
| Optimality, impossibility at 70 and the least length | [Census](src/Census.lean), [Endgame](src/Endgame.lean), [Optimal](src/Optimal.lean) | 2 |
| Original six lifts and containment of every admissible multiset in the table | [Closure](src/Closure.lean), [SixLifts](src/SixLifts.lean) | 3 |

The native checks extend the trusted base to Lean's native evaluation and compilation pipeline, the linked code, runtime and execution platform. Replaying compiled declarations accepts the generated axioms. Rebuild from source to repeat the actual computations.

## Reproduce the proof

Use **Lean 4.35.0** as specified in [lean-toolchain](lean-toolchain), with `lean` on the executable search path and `leanc` and `leanchecker` in the toolchain. The scripts use Python 3.10 or newer and its standard library. The recorded environment was Windows x64 with Python 3.13. From a writable checkout run

```sh
lean --version
python -B -X utf8 -u verify.py -j 18 --control --replay
```

Adjust `-j` to the machine. The [driver](verify.py) builds from source in a fresh temporary directory. The [recorded middle search](logs/census.log) alone took about 46 minutes with 18 Lean workers. The full run requires a successful exit and the seven expected theorem axiom sets. [The guide](docs/verification.md) describes each stage and the separate negative control.

For a shorter Lean build that stops **before** the middle search and final theorems, use

```sh
python -B -X utf8 -u verify.py -j 4 --base-only --control --replay
```

The [packaging run](logs/release-base.log) used this shorter command. The original [census](logs/census.log), [final results](logs/final.log) and [supporting logs](logs/) record the full proof in stages. The [original manifest](PROOF.sha256) preserves all 57 proof files and logs from that snapshot, excluding its superseded README.

## Run the independent data checks

The following commands require only Python. The [GitHub Actions workflow](.github/workflows/checks.yml) runs these lightweight checks. A green workflow does not certify the exhaustive Lean search.

```sh
python -B -X utf8 tools/check_integrity.py
python -B -X utf8 tools/check_tables.py
python -B -X utf8 -m unittest discover -s tests -v
python -B -X utf8 tools/check_starts.py
python -B -X utf8 generator/rebuild.py
```

- [Integrity](tools/check_integrity.py) compares the original snapshot byte for byte and validates the recorded axiom sets.
- [Table audit](tools/check_tables.py) checks the witness, all 512 position hints, the two-ring example, all cuts, admissibility, distinctness and the counts in Section 6. Use `--export rows.txt` to write one sorted multiset per line, ordered lexicographically by integer values. Each line contains 70 decimal edge labels, including repetitions.
- [Starting profiles](tools/check_starts.py) independently counts 23, 192, 4,146 and 286,560 feasible tables at levels one through four.
- [Regeneration](generator/rebuild.py) reconstructs the 9,944 certificate records in [hints8.txt](src/hints8.txt) from saved inputs. The middle search checks that the candidate list covers every retained seven-bit profile.

The exact count of **952 distinct balanced covers of mass 70** combines Lean containment with the separate row audit. Of these, none comes from a single ring. The lower bound uses only the representative argument and verified cuts. The paper distinguishes these claims explicitly.

## Build and cite the paper

The [manuscript](paper/covering.tex) uses the standard AMS-LaTeX `amsart` class. [References](paper/references.bib) use the `amsplain` BibTeX style. The source includes the [generated bibliography](paper/covering.bbl) for systems that run only pdfLaTeX. To rebuild everything with TeX Live 2024, run

```sh
cd paper
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error covering.tex
bibtex covering
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error covering.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error covering.tex
```

Citation metadata is in [CITATION.cff](CITATION.cff) and [BibTeX](paper/citation.bib). When citing the computation, include the revision used. OpenAI Codex assisted substantially with the mathematical argument, the implementation, the verification and the manuscript.

The original software and proof materials use the [MIT licence](LICENSE). The original paper and explanatory documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE.md](NOTICE.md) for scope and attribution.
