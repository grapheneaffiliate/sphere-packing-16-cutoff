# A distance cutoff for sphere packings on the period-six grid in dimension 16

## A. Verified formal statements

The declarations use the namespace `PhaseSix`. See the [proof](PROOF.md) for the exact normalization and the derivation.

| Declaration | Hypotheses | Conclusion |
|---|---|---|
| [sharp27](lean/LimitOdd.lean) | Every pair of distinct words satisfies the distance rule in the theorem. | Maximum 104,976 words |
| [force46](lean/LimitOdd.lean) | More than 104,976 words and all distinct pairs at squared distance 24, 36 or greater than 44. | Some pair at squared distance 46 |
| [maximum27](lean/EuclidOdd.lean) | Unit balls in the corresponding period-six lift with the stated distance restriction. | Maximum occupied fraction $\pi^8/(16\cdot 8!)$ |

The [main certificate](odd27.json) is checked by integer arithmetic on all 969 types, of which 720 are admitted when the diagonal is included. The [Lean proof](lean/LimitOdd.lean) checks the same inequalities by packed polynomial evaluation. The first kernel bounds the number of words lacking their translate by $(3,\ldots,3)$. Pair cancellation in both arguments bounds the remaining sum using the square of that count.

The implication forcing a distance does not claim existence of any oversized set. The proof does not establish the same maximum if 46 is also allowed.

The [equality construction](lean/SharpGrid.lean) uses a four-dimensional binary code and an eight-dimensional ternary code. [Independent enumeration](frames.py) tests all $2^4 3^8=104976$ differences from zero. Closure under subtraction reduces all distinct pairs to nonzero differences. The formal proof uses an integer congruence argument. It does not depend on the enumerator.

## B. Verification inputs

The word bound assumes the stated distance rule. The word count and its conversion to occupied volume are both proved. No unverified optimization result enters the proofs. All certificate data are supplied in the source and their correspondence to the Lean calculations is tested. Lean rechecks the inequalities directly. The theorem uses [Mathlib and its pinned dependencies](lean/lake-manifest.json) and the Lean kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The run requires each reported declaration and every expected rejection. The [manifest](SHA256SUMS) covers the remaining source files.

## C. Open questions

Neither the unrestricted packing problem nor the unrestricted lattice problem is resolved by these results. The example attains the same density as Barnes–Wall. The proof requires no isometry classification of the examples or of all maximizers.
