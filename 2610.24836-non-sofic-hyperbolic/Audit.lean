module

import all Solution
import all NonSofic.TraceRank
import all NonSofic.Cubulation
import all NonSofic.Blocks
import all NonSofic.TriangleGeometry
import all NonSofic.Comparison
import all NonSofic.Complex
import all NonSofic.Contradiction
import all NonSofic.Geometry
import all NonSofic.Girth
import all NonSofic.Interpolation
import all NonSofic.SoficQuotients
import all NonSofic.Lines
import all NonSofic.Links
import all NonSofic.Lower
import all NonSofic.Orbit
import all NonSofic.Obstruction
import all NonSofic.Parameters
import all NonSofic.Rank
import all NonSofic.Sofic
import all NonSofic.Upper
import all NonSofic.Walks
import all NonSofic.Metric.Global
import all NonSofic.Metric.Intrinsic
import all NonSofic.Metric.Lift
import all NonSofic.Metric.Local
import all NonSofic.Metric.Patch
import all NonSofic.OpenAI.Comparison
import all NonSofic.OpenAI.Cover
import all NonSofic.OpenAI.Development
import all NonSofic.OpenAI.Length
import all NonSofic.OpenAI.Segments
import all NonSofic.Cells.Charts
import all NonSofic.Cells.Fill
import all NonSofic.Cells.Injective
import all NonSofic.Cells.Loops
import all NonSofic.Cells.Presentation
import all NonSofic.Cells.Section
import Lean.Util.CollectAxioms

open NonSofic OAI.Release075

#print axioms NonSofic.theoremA
#print axioms NonSofic.corollaryB
#print axioms NonSofic.no_cubulation
#print axioms NonSofic.Girth.ten
#print axioms NonSofic.counts
#print axioms NonSofic.obstruction
#print axioms NonSofic.example_group
#print axioms NonSofic.not_sofic
#print axioms NonSofic.universal_cover
#print axioms NonSofic.metric_cover
#print axioms NonSofic.Diagram.Charts.presentation

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let paths : List (Name × List Name) := [
    (``theoremA, [``example_group, ``torsion, ``not_sofic, ``triangles_hold, ``rectangles,
      ``four_edges, ``not_null, ``lift_local, ``angle_test, ``links, ``immersion,
      ``corner_L, ``corner_R, ``corner_A, ``corner_O, ``Girth.ten, ``prefix_error, ``quantitative,
      ``sum_degree, ``obstruction]),
    (``example_group, [``Diagram.Charts.compact, ``Diagram.Charts.connected, ``Diagram.Charts.presentation,
      ``metric_cover, ``cover_proper, ``midpoint_comparison, ``no_closed_local, ``finite_order_fixed,
      ``TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace,
      ``TauCeti.IsCATZeroSpace.contractibleSpace, ``TauCeti.exists_forall_smul_eq_of_isBounded_orbit,
      ``Metric.IsCATNegOneSpace.toIsCATZeroSpace, ``Metric.IsCATNegOneSpace.isGromovHyperbolic,
      ``orbit_embedding, ``orbit_hyperbolic, ``Group.IsFiniteSymmGenSet.isRoughlyGeodesic,
      ``Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic,
      ``Metric.isGromovHyperbolicWith_iff_four_point]),
    (``metric_cover, [``covering_development, ``Intrinsic.base_geodesic, ``Intrinsic.base_uniform,
      ``OAI.HyperbolicObstruction.LocalGeodesic.deckPiOneEquiv,
      ``OAI.HyperbolicObstruction.LocalGeodesic.deckGeometricAction,
      ``OAI.HyperbolicObstruction.LocalGeodesic.developed_catZero,
      ``Patch.global_comparison, ``Patch.grow, ``Patch.short_compare, ``Patch.glue]),
    (``Diagram.Charts.presentation, [``Diagram.Charts.hom_injective, ``Diagram.Charts.hom_surjective,
      ``Diagram.Charts.hom_pair, ``Diagram.Charts.rel, ``Diagram.Charts.glue, ``Diagram.fill,
      ``Diagram.Charts.section_of_fixed, ``Diagram.lift_face, ``Diagram.path_triangle,
      ``TauCeti.classifyingSpaceFundamentalGroupMulEquiv,
      ``TauCeti.UniversalCover.range_mapOfEq_subgroupQuotientProj,
      ``TauCeti.UniversalCover.isCoveringMap_subgroupQuotientProj,
      ``IsCoveringMap.monodromy_eq_self_iff_mem_range,
      ``TauCeti.locallyPathConnectedSpace_and_semilocallySimplyConnectedSpace_iff_exists_universalCover,
      ``TauCeti.IsLengthSpace.locallyPathConnectedSpace]),
    (``Girth.regular, [``Girth.labelsAt, ``Girth.pointsOn]),
    (``Girth.ten, [``Girth.from_point, ``Girth.four, ``Girth.six, ``Girth.eight, ``Girth.step]),
    (``obstruction, [``sum_lower, ``sum_upper, ``budget, ``tensor, ``certificate, ``full_line,
      ``polygon_weight_line_sum, ``polynomial_sum_eq_zero, ``gridLagrangeLine_natDegree_le,
      ``weightedMatrix_rank_le, ``sum_rank_le_rank_diagonalBlocks, ``lower, ``tangent,
      ``lower_fraction, ``fourWalks, ``modelMatrix_gram_sq_trace, ``trace_sq_le_rank_mul_trace_sq,
      ``rank_reduction_half, ``exists_full_rank_minor, ``pow_card_sub_rank_dvd_det,
      ``det_abs_le_prod_row_norm, ``upper, ``factor, ``rank_diff, ``rank_change]),
    (``corollaryB, [``theoremA, ``subgroups, ``sofic_of_residually_sofic, ``sofic_iff,
      ``Group.isSofic_of_forall_ne_one_exists_monoidHom]),
    (``no_cubulation, [``sofic_of_residually_finite, ``sofic_iff, ``Group.isSofic_of_residuallyFinite]),
    (``counts, [``edge_count, ``face_count, ``card_J, ``card_I, ``inc_card]),
    (``rank_H, [``Matrix.rank_vecMulVec_le]),
    (``q_prime, [``Mathlib.Tactic.Primality.prime_of_lucasCheck])]
  let mut audited : NameSet := {}
  for (root, required) in paths do
    let mut seen : NameSet := {}
    let mut todo := [root]
    repeat
      match todo with
      | [] => break
      | name :: rest =>
        todo := rest
        if seen.contains name then continue
        seen := seen.insert name
        if let some d := env.find? name then
          if let some e := d.value? (allowOpaque := true) then
            for c in e.getUsedConstants do
              if (`NonSofic).isPrefixOf c || (`OAI).isPrefixOf c ||
                  c.toString.contains "NonSofic." || required.contains c then todo := c :: todo
    for target in required do
      unless seen.contains target do
        throwError "{root} does not reach {target}"
    for target in root :: required ++ [``NonSofic.distinct, ``Diagram.tree] do
      if audited.contains target then continue
      audited := audited.insert target
      for ax in ← collectAxioms target do
        unless allowed.contains ax do
          throwError "{target} uses a forbidden constant {ax}"
    logInfo m!"{root} reaches all {required.length} required declarations."
  logInfo m!"Axiom check passed for {audited.toList.length} declarations."
