# A distance cutoff for sphere packings on the period-six grid in dimension 16

**Timothy McGirl** · 27 December 2026 · Preprint 1.0.0 · Lean 4.37.1

[Paper (PDF)](https://zenodo.org/records/25693048/files/sphere-packing-16-cutoff-v1.0.0.pdf?download=1) · [Source (ZIP)](https://zenodo.org/records/25693048/files/sphere-packing-16-cutoff-v1.0.0.zip?download=1) · [Zenodo record](https://doi.org/10.5281/zenodo.25693048) · [GitHub release](https://github.com/grapheneaffiliate/sphere-packing-16-cutoff/releases/tag/v1.0.0)

[Read the proof](PROOF.md) · [Formal statements](THEOREMS.md) · [Reproduce the result](#verification) · [Citation](CITATION.cff)

**The largest set has 104,976 points** when the squared distances below are imposed on the grid. This corresponds to a maximum occupied fraction of $\pi^8/(16\cdot8!)$ for its periodic lift.

## Theorem

Take any subset $A$ of $(\mathbb Z/6\mathbb Z)^{16}$. Use coordinate representatives from 0 to 5. For distinct $x,y\in A$, require

$$
\sum_{i=1}^{16}\min\{|x_i-y_i|,6-|x_i-y_i|\}^2
\in \{24,36\}\cup\{27,29,\ldots,45\}\cup\{47,48,49,\ldots\}.
$$

No subgroup, product structure or pairing is assumed. Placing unit balls at $(A+6\mathbb Z^{16})/\sqrt6$ gives the corresponding periodic packing.

**Where 46 matters.** Suppose the squared distances are restricted to 24, 36 and integers greater than 44. Every set with more than 104,976 points would then have a pair at squared distance 46. Whether such a larger set exists is a separate question.

[Cardinality and the forced distance](lean/LimitOdd.lean) · [Maximum occupied fraction](lean/EuclidOdd.lean) · [Integer certificate](odd27.json)

## How the bound works

Pair each word with its translate by $(3,\ldots,3)$ when both are present. The first kernel bounds how many words lack a partner. The second groups paired rows and columns into nonpositive sums. Only pairs of unmatched words remain in the upper estimate. A set of 104,977 words then gives a strictly negative upper bound for a nonnegative sum.

| Step | Source |
|---|---|
| Remove paired rows and columns | [Remove](lean/Remove.lean), [Drop](lean/Drop.lean) |
| Check the kernel and the 32 auxiliary balls | [GramSix](lean/GramSix.lean), [SmallBalls](lean/SmallBalls.lean) |
| Evaluate all admitted types | [ShellSix](lean/ShellSix.lean), [HeadOdd](lean/HeadOdd.lean), [TailOdd](lean/TailOdd.lean) |
| Construct a set attaining the bound | [FrameData](lean/FrameData.lean), [SharpGrid](lean/SharpGrid.lean), [exhaustive witness check](frames.py) |
| Pass from the finite grid to occupied volume | [AllSix](lean/AllSix.lean), [EuclidOdd](lean/EuclidOdd.lean) |

The main certificate is [odd27.json](odd27.json). The verifier also replays [grid46.json](grid46.json) for the more restrictive case that excludes short odd distances. Both calculations concern this same grid cutoff.

## Verification

From a clean checkout or extracted archive run

```sh
python3 -IBS verify.py
```

The command checks all [source hashes](SHA256SUMS), runs the independent integer calculations and the equality construction, rebuilds the manuscript twice and compares the PDFs byte for byte. It creates a temporary project and a fresh home, obtains the nine pinned dependencies and the Mathlib cache, runs `lake build`, checks the declarations and tests invalid proofs. It then runs `leanchecker` on the project and `leanchecker --fresh` on the final module with its transitive imports. The inventory covers 39 local modules, 251 axiom reports and 27 invalid proof attempts. The log reports versions, runtime, hardware and the PDF digest.

Use Linux, Python 3.10 or later, Git, the [pinned Lean toolchain](lean/lean-toolchain) with Lake and `leanchecker`, Pandoc, TeX Live with pdfLaTeX, Latin Modern, `adjustbox` and the other packages in [paper.py](paper.py), and Poppler's `pdftotext`. The verifier needs network access and several gigabytes of temporary space outside the checkout. The Python code uses the standard library. To build a reading copy only, run `python3 -IBS paper.py ../distance-cutoff.pdf`.

## Scope and citation

This theorem leaves the maximum density of arbitrary packings in dimension 16 open. It makes no uniqueness claim. The [theorem guide](THEOREMS.md) lists the hypotheses, the endpoints and the trust assumptions.

Timothy McGirl. *A distance cutoff for sphere packings on the period-six grid in dimension 16*. Version 1.0.0, 2026. [doi.org/10.5281/zenodo.25693048](https://doi.org/10.5281/zenodo.25693048).

AI-assisted preprint. See [NOTICE](NOTICE) for contributions. All rights reserved in original material to the extent protected by law. See [LICENSE](LICENSE).
