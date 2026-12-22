# On the length of the shortest non-trivial element in the derived and the lower central series

Abdelrhman Elkasapy and Andreas Thom. [J. Group Theory **18** (2015), no. 5, 793–804](https://doi.org/10.1515/jgth-2015-0007).
This project follows [arXiv:1311.0138v1](https://arxiv.org/abs/1311.0138v1).
Andreas Thom is the formalization author and maintainer. OpenAI Codex provided substantial AI assistance.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Verification](Verification.txt)

## Results

[Definitions](ShortestWords/Definitions.lean) gives the solution interface independently of Challenge.

Write α(n) and β(n) for the shortest nonidentity word lengths in the lower central
and derived series of the free group on two generators. The whole group occurs
at indices 1 and 0 respectively. Put μ = (3 + √17)/2, ρ = 1 + √2, ν = log μ / log ρ and δ = 1/ν.

| Paper | Lean proof |
| --- | --- |
| Lemma 2.1 and Theorem 2.2 | [Series](ShortestWords/Series.lean) and [Limits](ShortestWords/Limits.lean) give the infimum formulas over positive denominators. `shortest_words` proves both limits, their ordering, α(n) ≤ 2(6n)^ν for every n ≥ 1 and 3^n ≤ β(n) ≤ 2μ^n for every n ≥ 0. |
| Lemmas 3.1–3.3, Propositions 3.4–3.5, Lemma 3.6 | [Construction](ShortestWords/Construction.lean), [Growth](ShortestWords/Growth.lean) and [Depth](ShortestWords/Depth.lean) prove the cancellations, length and depth recursions. Consecutive certified depths differ by at most a factor of three, giving the uniform bound. |
| Theorem 4.1 and Corollary 4.2 | [Nielsen](ShortestWords/Nielsen.lean), [Partition](ShortestWords/Partition.lean) and [Main](ShortestWords/Main.lean) prove `normal_girth` and the derived lower bound. Passing to the commutator subgroup of a normal subgroup at least triples girth. |
| Theorem 5.1 | [Residual](ShortestWords/Residual.lean) and `nilpotent_growth` prove exp(n^δ) ≤ Fⁿⁱˡ(cn) for some positive integer c. The minimum uses positive bounds and excludes the identity from the words to detect. |
| Theorem 5.2 | [Almost](ShortestWords/Almost.lean) and `almost_law` give nontrivial words converging uniformly to the identity on SU(k), with maximum operator-norm error at most exp(−c·length^δ) for some c > 0. Homomorphisms from the free group parametrize all pairs. |

### Explicit inputs

* Only `rate_lower`, the additional inequality 1 ≤ αRate in §2, takes `LinearDepthBound`. This is [Malestein–Putman, Theorem 1.2](https://arxiv.org/pdf/0901.2561#page=2) in rank two, giving n ≤ α(n) for positive n.
* Only `almost_law` takes `SmallWord k`. [Thom, Corollary 3.3](https://arxiv.org/pdf/1003.4093#page=8) supplies a nonidentity word with error at most 1/3 on U(k), hence on SU(k). Lean obtains a free pair by conjugation and proves the contraction estimate.

### Proof details

In §2 a shortest word that is a generator power uses a second generator for substitution.
In §3 membership in derived step n suffices for the bound on β(n). We use the minimum
inequality β(n) ≤ length(B n) and count derived steps from zero.
For §4 each commutator-subgroup element needs only finitely many generators.
The [cancellation proof](ShortestWords/Cancellation.lean) applies Nielsen reduction to this finite tuple.
[Three](ShortestWords/Three.lean) treats the two orders of the inverse occurrences.
If the intervening block in the second order is empty, [Necklace.compress](ShortestWords/Blocks.lean)
combines both inverse pairs at their junctions. This preserves the cyclic word and
reduces the number of blocks. Girth of the trivial subgroup is set to zero.
The open questions are outside the theorem statements.

## Imported proofs

All links point to the revisions in the Lake manifest. Both libraries use Apache-2.0.

* The Tau Ceti contributors, TauCeti. [Finite Nielsen reduction](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/Nielsen/Reduction.lean#L583) (`TauCeti.FreeGroup.exists_reflTransGen_nielsenStep_isNielsenReduced`), [non-overlap](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/Nielsen/Reduction.lean#L359) and [positive length](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/Nielsen/Reduction.lean#L413).
* The same library supplies [`IsFreeGroup.isCSA`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/CSA.lean#L168), [`IsFreeGroup.injective_lift_of_not_commute`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/TwoGenerator.lean#L83), [`Subgroup.commutator_lowerCentralSeries_le`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/Nilpotent/LowerCentralSeries.lean#L62), [`TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/Nilpotent/LowerCentralSeries.lean#L82) and [`FreeGroup.exists_normal_isPGroup_quotient_notMem`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/GroupTheory/FreeGroup/ResiduallyP.lean#L333).
* Mathlib. Sébastien Gouëzel, [`Subadditive.tendsto_lim`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Subadditive.lean#L158). Patrick Massot and Johannes Hölzl, [`norm_commutator_units_sub_one_le`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Ring/Basic.lean#L509).

## Reproduce

With Elan and Python 3 installed, run `lake exe cache get` for the Mathlib cache,
then `./verify.sh` here. Lake builds both modules. [Audit](Audit.lean) checks selected
proof dependencies and axioms. [check.py](check.py) verifies the package revisions
and checks definitional equality and all seven applications in a fresh namespace.
The separate Palomar workflow runs Comparator. [Apache-2.0](../LICENSE).
