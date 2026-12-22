# An example of a non-sofic hyperbolic group

[Harjas Sandhu and Andreas Thom, arXiv:2610.24836v1](https://arxiv.org/abs/2610.24836v1).
Lean formalization by Andreas Thom with substantial assistance from OpenAI Codex.

Run `./verify.sh` with Lean 4.37.0, Git and Python 3. On a fresh checkout,
`lake exe cache get` can populate Mathlib's cache. The manifest pins Mathlib,
PaperLib, TauCeti and their dependencies. See [Challenge](Challenge.lean), [Solution](Solution.lean)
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
| Proposition 4.2 and Lemma 4.3 | `cover_proper`, `midpoint_comparison`, `orbit_hyperbolic`, `torsion`, `example_group`, `not_null`, `four_edges`, `rectangles` |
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

## Imported results

[Comparison](NonSofic/Comparison.lean) converts the hyperbolic comparison
inequality to the midpoint form. For a closed local geodesic the squared
distance from its base point has an interior maximum. The CAT(0) midpoint
inequality rules this out. [Orbit](NonSofic/Orbit.lean) proves the
Švarc–Milnor orbit estimate and transfers four-point hyperbolicity to a
finite word metric. [SoficQuotients](NonSofic/SoficQuotients.lean)
identifies the paper's definition with `Group.IsSofic` by adjoining all
pairwise products to the test set.

The solution imports these proofs from Google DeepMind's PaperLib and the
Tau Ceti project, both under Apache-2.0.

* [Group.isSofic_of_forall_ne_one_exists_monoidHom][sep] and
  [Group.isSofic_of_residuallyFinite][rf]
* [TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace][proper],
  [Metric.IsCATNegOneSpace.toIsCATZeroSpace][cat] and
  [TauCeti.IsCATZeroSpace.contractibleSpace][contract]
* [TauCeti.exists_forall_smul_eq_of_isBounded_orbit][fixed]
* [Metric.IsCATNegOneSpace.isGromovHyperbolic][hyp],
  [Group.IsFiniteSymmGenSet.isRoughlyGeodesic][rough] and
  [Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic][qi]

## External inputs

* [TriangleGeometry](NonSofic/TriangleGeometry.lean) has three fields.
  The first assumes metric realization, subdivision and the link criterion,
  the cellular presentation and the local geodesic test. The second assumes
  the universal cover with lifted metric and deck action. These two fields
  include identifications from §4. The third is metric Cartan–Hadamard
  (Bridson–Haefliger II.4.1). Path-order multiplication uses the opposite
  fundamental group at V.
* [Corollary B](Solution.lean) adds the torsion-free case of Kapovich–Wise
  3.4 for sofic groups. The subgroup condition is proved by restriction.
* [Non-cubulation](NonSofic/Cubulation.lean) assumes the residual finiteness
  consequence of Agol 1.1 and Haglund–Wise 4.4.

See [formalization.yaml](formalization.yaml) for sources and [NOTICE](NOTICE)
for reused code. [Apache-2.0](../LICENSE).

[sep]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/Sofic/Permanence.lean#L293
[rf]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/Sofic/Permanence.lean#L322
[proper]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/HopfRinow.lean#L722
[cat]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/CATNegOne.lean#L578
[contract]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/Hadamard.lean#L562
[fixed]: https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Topology/MetricSpace/CATZero/Circumcenter.lean#L158
[hyp]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/CATNegOne.lean#L868
[rough]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Topology/GeodesicQuasiIsometry.lean#L748
[qi]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/GeometricGroupTheory/RoughlyGeodesic.lean#L679
