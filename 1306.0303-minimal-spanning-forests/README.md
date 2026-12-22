# The expected degree of minimal spanning forests

Andreas Thom · [Combinatorica 36 (2016), no. 5, 591–600](https://doi.org/10.1007/s00493-014-3160-x) · [arXiv:1306.0303v1](https://arxiv.org/abs/1306.0303v1)

The source for the formal statements is the arXiv version. [Challenge.lean](Challenge.lean) gives the definitions and seven targets. [Solution.lean](Solution.lean) links each to its proof.

## What Lean proves

| Result | Declaration | Argument |
| --- | --- | --- |
| §1, free forest | `free_forest_law` | Measurability, acyclicity for every labelling, invariance of the law and the mean under automorphisms |
| Theorem 1 | `expected_degree` | At each root of a regular multigraph of positive degree d and spectral radius λ, the mean δ satisfies 1/(4λ) − 1/4 ≤ δ ≤ d |
| Corollary 2 | `generating_multisets` | A finitely generated nonamenable group has unbounded expected degrees over generating multisets, assuming the spectral criterion |
| Theorem 3 | `relative_spanning_forest` | An equivariant measurable factor retains every a-line and has mean degree at least twice the cost of the edge action |
| Remark 4 | `edge_cost_criterion` | For the edge actions used here, cost greater than one is equivalent to failure of fixed price one, given the two cost facts below |
| Lemma 5, corrected | `conjugate_forests` | The translated forest has width at most 2n and degree at least nτ(X) |
| Corollary 6 | `failure_of_unitarizability` | A finitely generated group containing an element of infinite order and lacking fixed price one is nonunitarizable, given the cost facts and the uniform forest bound |

The two main theorems and corrected Lemma 5 have no external literature hypotheses. Corollary 2 assumes the nonamenable direction of [Kesten’s spectral criterion](https://sites.math.northwestern.edu/~auffing/papers/KRW.pdf#page=18), note added in proof, p. 353. Remark 4 and Corollary 6 assume the lower bound one for free actions and maximality for the edge shift, the special case of [Abért–Weiss, Corollary 2 and the following sentence](https://arxiv.org/pdf/1103.1063#page=2). Corollary 6 also assumes [Epstein–Monod, Theorem 1.3](https://arxiv.org/pdf/0811.3422#page=2), restricted to finite-width forests on the given group. These are explicit arguments. The unnumbered applications after Corollary 2, including percolation, and the extensions in Remark 7 are outside the certificate.

## Conventions and proof details

* Each geometric edge has one uniform real label on [0,1]. Loops have two darts and are cut immediately. A maximal edge on a closed trail is maximal on a simple cycle obtained by removing excursions away from it. The cut test uses trails with distinct geometric edges. The degree bound needs only regularity. At d = 0 the Lean formula uses total division.
* Concatenating walks with reversed walks and repeating returns proves (1) directly from the limsup. Resampling one coordinate gives the conditional union bound, followed by the integral (1 − log 2)/(λd). Iterating triples of letters preserves generation and cubes the spectral radius.
* The relative graph is simple, with the symmetric generating set given by the neighbours of 1. We omit the identity. Cost uses half the expected degree of connected equivariant graphings on a free orbit, taking the infimum over graphings. Finite partial sums express the bound on expected degree. The groups used for cost are finitely generated, so constant Cayley graphings give finite bounds.
* In Theorem 3, successive rational interval tests use finite information about labels. At each step a marked edge outside the lines is deleted only if it has a detour avoiding **all** marked edges. Thus every detour survives that step. Almost surely each finite cycle has a test isolating an unprotected edge. This replaces the increasing-chain estimate. Connectivity is needed only at finite stages.
* In arXiv v1, the connectivity test before Lemma 5 differs from the partial maps in its proof. For example, on the free group on a and b, mix the Cayley trees for {a,b} and {a,ab} equally inside the graph for {a,b,ab}, including inverses. Both samples are connected. The connectivity test gives degree 2 at n = 1, whereas 2τ(X) = 1. We instead translate the **present** b-edges by the powers 1 through n of a. Reading free words along forest paths separates the copies of a marked edge. Even when conjugates coincide, witnesses in a single fibre are almost surely disjoint. The inequalities suffice because the ratio of squared degree to width is at least nτ(X)²/2 for positive n and τ(X).

## Reproduction and credits

Run `./verify.sh` from this directory with Elan and Python 3. The script builds both modules, audits axioms and proof dependencies, checks Git revisions, and compares separately elaborated statements and definitions. See [Verification.txt](Verification.txt). Palomar runs its own Comparator check.

Andreas Thom is the formalization author and maintainer. OpenAI Codex provided substantial AI assistance. The Lean code, Mathlib and Tau Ceti use Apache-2.0. All library results below are imported at the manifest revisions.

* The Tau Ceti contributors supply [Serre graph paths](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Combinatorics/Graph/Serre/Path/Basic.lean#L365), [connected_mulCayley_iff](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Combinatorics/SimpleGraph/Cayley/Basic.lean#L200), [measurableSet_setOf_reachable](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/MeasureTheory/MeasurableSpace/SimpleGraph.lean#L53), [ae_injective_infinitePi](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Probability/Independence/InfinitePi.lean#L173), and [FreeGroup.injective_lift_conj_zpow_iff_of_ne](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/ConjugateBasis.lean#L110).
* Mathlib supplies [Measure.eq_infinitePi](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/ProductMeasure.lean#L439) by Etienne Marion, [Real.log_two_lt_d9](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Complex/ExponentialBounds.lean#L88) in the file by Mario Carneiro and Joseph Myers, and [SimpleGraph.IsAcyclic.path_concat](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L234) in the file by Kyle Miller and Snir Broshi.
