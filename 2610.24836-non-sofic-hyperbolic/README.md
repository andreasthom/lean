# An example of a non-sofic hyperbolic group

[Harjas Sandhu and Andreas Thom](https://arxiv.org/abs/2610.24836v1)
construct a torsion-free, non-sofic word-hyperbolic group in arXiv:2610.24836v1.
Their construction builds on [OpenAI’s breakthrough example of a torsion-free
hyperbolic group that is not residually finite](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/a-torsion-free-hyperbolic-group-that-is-not-residually-finite-September-23-2026/paper.pdf).

Lean formalization by Andreas Thom with substantial assistance from OpenAI Codex.

Run `./verify.sh` with Lean 4.37.0, Git and Python 3. On a fresh checkout,
`lake exe cache get` can populate Mathlib's cache. The manifest pins Mathlib,
TauCeti and their dependencies. The [PaperLib](NonSofic/PaperLib) and
[OpenAI](NonSofic/OpenAI) sources are included at the revisions in [NOTICE](NOTICE). See [Challenge](Challenge.lean), [Solution](Solution.lean)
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
| §3 and §4, cellular presentation | `Diagram.Charts.compact`, `connected`, `hom_injective`, `hom_surjective`, `presentation` |
| Proposition 4.2, universal cover | `covering_development`, `Patch.global_comparison`, `metric_cover` |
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

The rank and interpolation proofs from OpenAI retain the namespace `OAI.Release075`. Key proofs include
[rank_reduction_half](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L201),
[trace_sq_le_rank_mul_trace_sq](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L236),
[sum_rank_le_rank_diagonalBlocks](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L464),
[weightedMatrix_rank_le](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L501),
[polygon_weight_line_sum](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/GroupTheory/Hyperbolic/MatrixRank.lean#L668).

## Geometry of the cover

[Presentation](NonSofic/Cells/Presentation.lean) uses the tree joining O to V
and W. Path order corresponds to the opposite fundamental group at V.
For injectivity we map to the [classifying space][bg] of the presented group,
following [Tau Ceti’s one-vertex argument][pc]. For surjectivity we take the
[cover][exist] associated to the [image subgroup][range]. The edge loops
[fix the chosen sheet][mono]. Their lifts extend to the triangles and
[glue to a section](NonSofic/Cells/Section.lean).

[Short chains](NonSofic/Metric/Intrinsic.lean) give a geodesic metric with the
original topology and the same small distances. [Lift](NonSofic/Metric/Lift.lean)
uses OpenAI’s [deckPiOneEquiv][deck], [deckGeometricAction][action] and
[developed_catZero][zero] on the space of based local geodesics.
[Patch](NonSofic/Metric/Patch.lean) glues short hyperbolic comparison
inequalities. [Global](NonSofic/Metric/Global.lean) uses CAT(0) convexity
and a [maximum argument][max] to extend the radius of comparison from R to
3R/2. Iteration proves CAT(−1) on this cover.

## Imported results

[Comparison](NonSofic/Comparison.lean) converts the hyperbolic comparison
inequality to the midpoint form. For a closed local geodesic the squared
distance from its base point has an interior maximum. The CAT(0) midpoint
inequality rules this out. [Orbit](NonSofic/Orbit.lean) proves the
Švarc–Milnor orbit estimate and transfers four-point hyperbolicity to a
finite word metric. [SoficQuotients](NonSofic/SoficQuotients.lean)
identifies the paper's definition with `Group.IsSofic` by adjoining all
pairwise products to the test set.

The proofs below come from Google DeepMind's PaperLib and the Tau Ceti
project, both under Apache-2.0.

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

* Theorem A assumes [TriangleGeometry.links](NonSofic/TriangleGeometry.lean).
  For finite diagrams with angles π/2, π/5, π/5 satisfying the link bounds,
  it supplies a metric realization by the prescribed cells, local CAT(−1)
  and the local geodesic test for the four indicated turns. This is the
  specialization of Bridson–Haefliger I.7, II.5.2 and II.5.6 used in §4.
  The angular bounds for the diagram in the paper are proved in Lean.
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
[bg]: https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/AlgebraicTopology/ClassifyingSpace/EilenbergMacLane.lean#L67
[pc]: https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/AlgebraicTopology/ClassifyingSpace/PresentationComplex.lean#L218
[exist]: https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/AlgebraicTopology/UniversalCover/Classification/Existence.lean#L66
[range]: https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/AlgebraicTopology/UniversalCover/Classification/RecoveredSubgroup.lean#L207
[mono]: https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Topology/Homotopy/Monodromy/Basic.lean#L131
[deck]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups/DevelopmentDeck.lean#L99
[action]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups/DevelopmentGeometricAction.lean#L28
[zero]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups/LocalGeodesic.lean#L17
[max]: https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/CATNegOne.lean#L534-L575
