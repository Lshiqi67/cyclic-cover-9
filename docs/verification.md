# Reviewing the Lean verification

The main claim is [`Nine.least_length`](../src/Optimal.lean). There exists a 71-bit ring whose cyclic nine-bit windows cover every nine-bit word within Hamming distance one. Every covering ring has length at least 71. The upper bound has a kernel proof. **The lower bound uses two Lean native evaluations.** A separate result about the full list of profiles uses a third.

For a short first review, read [the problem definition](../src/Ring.lean), [the conditional implication](../src/Boundary.lean) and [the final axiom reports](../logs/final.log). Then follow the two hypotheses of `Speed.kernel_implication` back to the computations that discharge them.

## Reproduce from source

Use a writable checkout. The [toolchain file](../lean-toolchain) selects Lean 4.35.0. The recorded environment used Windows x64, Python 3.13 and Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The build uses Python's standard library and the Lean distribution, including `Std`, `lean`, `leanc` and, for replay, `leanchecker`. The certificate generator specifies Python 3.10 or later. The verifier has library suffixes for Windows, Linux and macOS. The supplied logs document Windows runs.

From the repository root, run

```sh
lean --version
lean --print-prefix
python -B -X utf8 -u verify.py -j 18 --control --replay
```

Check the exit status and retain the entire transcript. The [driver](../verify.py) locates `lean` on `PATH`, resolves its installation prefix and checks the version string. Record the exact toolchain build as well. The driver uses a fresh temporary subdirectory of the checkout, sets `LEAN_PATH` to that directory, copies the selected Lean files and [hints8.txt](../src/hints8.txt), and removes the build directory on exit.

| Option | What to expect |
|---|---|
| `-j N` | The census uses the requested worker count. Other Lean compilations use at most four. Output is buffered until each subprocess exits. The [recorded census](../logs/census.log) alone took about 46 minutes. |
| `--base-only` | Stops before `Census`, `Optimal` and `SixLifts`. It still runs the native endgame and closure checks. It leaves the full lower bound conditional. |
| `--control` | Runs [Negative.lean](../src/Negative.lean) separately. On one four-bit root, the ordinary callback passes and a callback rejecting one particular reachable seven-bit table fails. It also moves a single failing entry across slices near multiples of 32. |
| `--replay` | Runs `leanchecker -v` on the compiled modules, excluding the separate control. Replay checks declarations with native evaluation axioms already available. To recompute those facts, rebuild the source files containing `native_decide`. |

The default full build checks the axiom sets for seven exported theorems. Look for a successful exit after the final checks. A successful base build or a log ending at the census establishes only part of the argument. The source scans in the driver are text checks. Review the definitions, imports and theorem statements independently.

## What the kernel establishes

In [Ring.lean](../src/Ring.lean), `Covers n s` requires $n>0$. Every target below 512 must have a witness start below $n$. Each of the nine bit accesses uses the position modulo $n$, so repeated windows count and the function `s` outside the ring is irrelevant. [Upper.lean](../src/Upper.lean) supplies one proposed start per target. `allTargets` checks all 512 indices and distances with `decide +kernel`, yielding `Nine.upper`.

The key conditional theorem is [`Speed.kernel_implication`](../src/Boundary.lean). Its two explicit assumptions are

```lean
Speed.middle Speed.listed7 Speed.inputs4 = true
Speed.sevens.all Speed.EndTree.run8 = true
```

Its conclusion is the same conjunction as `Nine.optimal`. The [axiom report](../logs/boundary.log) contains only `propext`, `Classical.choice` and `Quot.sound`. This is a statement about the theorem's dependencies. Building its imported modules still evaluates the endgame. Neither the candidate count nor correctness of a hash function is a hypothesis of this implication.

### Trace a hypothetical shorter ring

1. **Pad the edge list.** Each window is an edge from `e / 2` to `e % 256`. [`Nine.pad`](../src/Ring.lean) adds zero self-loops to make 70 edges while preserving balance and coverage. It never edits the ring. In any colouring constant across each edge, all vertices visited by the original walk have the same colour. The added loops cannot supply a second colour on a nonconstant edge. This is `padded_not_separated`.
2. **Check the cut witness.** [Separation.lean](../src/Separation.lean) decodes 70 nine-bit blocks and a vertex colouring from each row of [Table.lean](../src/Table.lean). The kernel verifies that no edge crosses the cut and that each side has a nonconstant edge. Inspect `Nine.table_ok` and `Nine.table_size` separately. The former checks the cuts, the latter the length 952. The lower bound requires a cut for every possible counterexample.
3. **Project counts.** [Bridge.lean](../src/Bridge.lean) converts any admissible edge list into a `Nine.Trace`. Its bit lists are least-significant-bit first. [Projection.lean](../src/Projection.lean) proves that the count and its coverage slack have consistent marginals at both ends. For a word $u$ of length $k$, the slack is

   $$s_k(u)=(10-k)c_k(u)+\sum_{d_H(u,v)=1} c_k(v)-2^{9-k}.$$

   Fixing the two margins of each $2\times2$ table leaves one integer coordinate. In `lift_iff`, its shifted value has coefficient $8-k$ in its own row and coefficient one at each one-bit neighbour. A genuine solution satisfies every such interval.
4. **Choose a representative.** [SpeedSym.lean](../src/SpeedSym.lean) proves that a trace has a lexicographically minimal five-bit profile under complementation and reversal. The comparisons allow ties. Reversal exchanges the edge endpoints. The theorem `pullback` transports a cut back through either symmetry. This is why the main proof can work with representatives without assuming the file is closed under symmetries.

### Checking the middle search

[`Speed.middle_passes`](../src/Census.lean) checks the first Boolean. [Third.lean](../src/Third.lean) accounts for 4,146 three-bit starts. [`Fourth.start_four`](../src/Fourth.lean) covers every permitted trace by grouping the four corner variables by their opposite-pair sums. [Input.lean](../src/Input.lean) converts these starts to arrays. [ParallelEnd.lean](../src/ParallelEnd.lean) proves that quotient and remainder by 32 select a task and a valid position in its slice, including the clipped last slice.

Read [Runners.lean](../src/Runners.lean) alongside [Sprint.lean](../src/Sprint.lean). The three lifts produce five-, six- and seven-bit counts. Their diagonal coefficients are 3, 2 and 1. [LiftInit](../src/LiftInit.lean), [Charge](../src/Charge.lean) and [Residual](../src/Residual.lean) relate the arrays to the remaining upper and lower allowances. [`Speed.run_sound`](../src/DiveProof.lean) follows the value required by a real trace through zero widths, singleton choices and inclusive ranges. [ExpandFast.lean](../src/ExpandFast.lean) proves the reconstructed child counts.

The five-bit comparison uses [Perms.lean](../src/Perms.lean). The [six- and seven-bit masks](../src/Masks.lean) require the short subwords of a potential centre to be present. [Support.lean](../src/Support.lean) proves preservation of genuine covers using monotonicity and kernel checks on singleton centres. Finally, `listed7` uses a hash index to propose a row and compares all 128 counts. A collision cannot bypass those comparisons.

### Verifying every continuation

[`Speed.checkedSevens`](../src/Endgame.lean) checks both the parsed array length of 9,944 and the second Boolean. In [EndgameCore.lean](../src/EndgameCore.lean), each decimal integer stores 128 four-bit counts in its low 512 bits. The rest encodes a proposed decision tree. Review `node_sound` and `step_sound` against the three possible actions.

- A rejected box needs one explicit row whose entire range misses the allowed interval. [`Narrow.row_range`](../src/Narrow.lean) handles the zero and negative diagonal coefficients at lengths eight and nine.
- A split bisects an integer interval. Both subtrees must pass. The encoded offset only locates the second subtree.
- A leaf must have equal endpoints in every coordinate. The checker reconstructs the child. At length nine it compares all 512 multiplicities with the proposed row of `Nine.table`.

The checker starts each lift with a recursion limit of 32 and fails if the limit is exhausted. The parser discards lines it cannot convert to natural numbers. The proof uses the very same parsed array for lookup and for checking all continuations. Even a malformed file would have to pass both checks. [Assembly.lean](../src/Assembly.lean) connects them for the same seven-bit profile. The cut then contradicts the padded walk.

## Audit the additional axioms

The [final transcript](../logs/final.log) lists the following generated names in addition to the standard axioms.

| Native evaluation axiom | Used for |
|---|---|
| `Speed.middle_passes._native.native_decide.ax_1_1` | All four-bit starts and the middle search |
| `Speed.checkedSevens._native.native_decide.ax_1_1` | The seven-bit candidate array and both final lifts |
| `Speed.closure_ok._native.native_decide.ax_1_1` | The additional symmetry closure check for the full classification path |

The first two occur in `Nine.optimal`, `Nine.no70` and `Nine.least_length`. All three occur in the four exported results in [SixLifts.lean](../src/SixLifts.lean). [Closure.lean](../src/Closure.lean) checks the transformed lists with all multiplicities. [ReturnProof.lean](../src/ReturnProof.lean) and [SevenReturn.lean](../src/SevenReturn.lean) prove equivalences with the earlier reference searches. Their Boolean results follow by those equivalences, without executing the slow searches again. The control's native axiom is absent from both paths.

The precise claim of `Nine.full_classification` is **containment**. Every admissible multiset is a permutation of a listed row. The statement alone gives neither distinctness nor admissibility of every stored row. This distinction matters when interpreting counts as enumeration results.

## Independent checks and provenance

The [packaging transcript](../logs/release-base.log) records a separate clean build using `python -B -X utf8 -u verify.py -j 4 --base-only --control --replay`. All 37 base modules replayed and the omission test passed. This run recomputed the endgame and symmetry closure. It omitted the long middle search and the two final modules. The original [proof manifest](../PROOF.sha256) covers the Lean sources, inputs, verifier and original stage logs. The later packaging transcript and new review tools are outside that manifest.

The [table checker](../tools/check_tables.py) independently checks the two concrete examples, cut masks, coverage, balance, distinctness, symmetry orbits and the smaller masses in the paper. Its optional text export uses sorted decimal labels with one space between labels and one LF after each row, sorted by the numeric tuples. The SHA-256 digest of this export is `f1109165917d4ea3f9097882a9bb23ed844697c9b3e491f489656a52ef78e1ef`. This ordering differs from the Lean row order used to identify example 829. The [starting profile checker](../tools/check_starts.py) uses direct enumeration through level four. Neither Python audit is a premise of the Lean result.

Run the optional [Python generator](../generator/rebuild.py) with

```sh
python -B -X utf8 generator/rebuild.py
```

It expands [7,479 saved profiles](../generator/support7.txt) under both symmetries, deduplicates them, derives trees and checks the full sequence of decimal records against the file read as text. Its [log](../logs/rebuild.log) reports 9,944 roots, 7,704 eight-bit leaves and 952 distinct final row indices. The digest is for ASCII with LF endings. A raw file checksum can differ after newline conversion. The generator depends on the saved candidates and parses the literal layout of `Table.lean`. Its agreement checks reproducibility of the hints. The middle search is what excludes missing candidates. The separate 71,942-parent experiment in [hints.log](../logs/hints.log) used a different starting set and is outside the main proof.

The supplied logs record stages. [clean-base.log](../logs/clean-base.log) ends at `Assembly`. The [boundary](../logs/boundary.log) and [return chain](../logs/return-chain.log) have separate records. The current base build includes those stages. The [C comparison](../logs/compare_c.log) reports identical generated C and differences confined to timestamps in two Windows libraries. The [original](../logs/negative.log) and [rebuilt](../logs/negative_rebuild.log) controls both detected the omission.

For an independent rerun, rebuild from a pinned source revision with a fresh toolchain installation. The driver generates C from `Sprint`, `Masks`, `Perms` and `Runners`, links them with `leanc -O3 -shared`, and loads the result only for the census and optional control. Native evaluation extends trust to the evaluator, compiler, linker, loaded code, runtime, parallel execution and hardware. A reviewer can change the worker count and compare the final axiom sets and control outcomes. Archive the source revision, platform, toolchain version, command, transcript and exit status together.
