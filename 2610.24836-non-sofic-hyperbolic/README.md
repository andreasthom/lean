# An example of a non-sofic hyperbolic group

[Harjas Sandhu and Andreas Thom, arXiv:2610.24836v1](https://arxiv.org/abs/2610.24836v1).
Lean formalization by Andreas Thom with substantial assistance from OpenAI Codex.

Run `./verify.sh` with Lean 4.37.1, Git and Python 3. On a fresh checkout,
`lake exe cache get` can populate Mathlib's cache. The manifest pins Mathlib and
its eight dependencies. See [Challenge](Challenge.lean), [Solution](Solution.lean)
and the [local checks](Verification.txt).

## Proof guide

| Paper | Lean declarations in NonSofic |
| --- | --- |
| §2, equations (1)–(4) | `q_prime`, `Girth.regular`, `matching`, `distinct`, `inc_card`, `block` |
| Lemma 2.1 | `rank_H`, `full_line`, `certificate` |
| §3, presentation and sizes | `complex`, `Diagram.tree`, `triangles_hold`, `counts` |
| Lemmas 3.2–3.4 | `OAI.Release075.rank_reduction_half`, `fourWalks`, `lower_fraction`, `lower`, `rank_change`, `factor`, `upper` |
| Theorem 3.1 | `tensor`, `budget`, `obstruction` |
| Lemma 4.1 | `Girth.ten`, `immersion`, `links`, `angle_test` |
| Proposition 4.2 and Lemma 4.3 | `torsion`, `example_group`, `not_null`, `four_edges`, `rectangles` |
| §5 and §1 | `prefix_error`, `quantitative`, `not_sofic`, `theoremA`, `corollaryB`, `no_cubulation` |

[Girth.lean](NonSofic/Girth.lean) proves the girth bound directly over every field.
Along a line labelled by a,b the increment of a linear functional is
Δt (αb + βa + γ)(a − d). For an eight-step walk choose the first factor to
vanish on the first two lines and the last factor on the fourth. The remaining
increment is nonzero. The shorter cases use the same identity.

The finite obstruction is unconditional. The Gram trace in Alon et al.,
Theorem 6, counts ordered four-cycles with four choices of starting row
and orientation. We separate repeated blocks and keep the exact average.
Indexing the middle array by all points extends it by arbitrary unused
values outside J. The chosen bijection at each point is independent.
The sofic maps are extended off their finite domain. The proof uses
ε = 10⁻³⁷ and the paper's 3ε and 6ε bounds.

The local ports from OpenAI retain the namespace `OAI.Release075`. Key proofs include
[rank_reduction_half](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L201),
[trace_sq_le_rank_mul_trace_sq](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L236),
[sum_rank_le_rank_diagonalBlocks](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L464),
[weightedMatrix_rank_le](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L501),
[polygon_weight_line_sum](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L668).

## External inputs

* [TriangleGeometry](NonSofic/TriangleGeometry.lean) lists the geometric inputs
  to Theorem A from Bridson–Haefliger and the construction of the complex.
  The metric realization, including the subdivision argument
  implicit in the triangle-complex link criterion, the cellular presentation
  and the lifted metric and deck action are external. The remaining fields
  specify the comparison, fixed-point and hyperbolicity results. The link
  bounds, angle inequalities, lift of a null loop and the contradiction
  for each rectangle are proved in Lean. Path-order multiplication uses
  the opposite fundamental group at V.
* [SoficQuotients](NonSofic/SoficQuotients.lean) states the two inputs to Corollary B
  from Kapovich–Wise and Elek–Szabó. The subgroup condition is proved by restriction.
* [Cubulation](NonSofic/Cubulation.lean) states the residual finiteness
  consequence of Agol and Haglund–Wise. The implication from
  residual finiteness to soficity is also explicit.

See [formalization.yaml](formalization.yaml) for sources and [NOTICE](NOTICE)
for reused code. [Apache-2.0](../LICENSE).
