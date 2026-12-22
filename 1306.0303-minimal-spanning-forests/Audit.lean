module

import all Solution
import all SpanningForest.Cayley
import all SpanningForest.Conjugates
import all SpanningForest.Cost
import all SpanningForest.Degree
import all SpanningForest.Factor
import all SpanningForest.Free
import all SpanningForest.Labels
import all SpanningForest.Price
import all SpanningForest.Pruning
import all SpanningForest.Relative
import all SpanningForest.Symmetry
import all SpanningForest.Translate
import all SpanningForest.Unbounded
import all SpanningForest.Walks
import all SpanningForest.Width
import all SpanningForest.Words
import Lean.Util.CollectAxioms

open SpanningForest SpanningForest.Relative

#print axioms SpanningForest.free_forest_law
#print axioms SpanningForest.expected_degree
#print axioms SpanningForest.generating_multisets
#print axioms SpanningForest.relative_spanning_forest
#print axioms SpanningForest.edge_cost_criterion
#print axioms SpanningForest.conjugate_forests
#print axioms SpanningForest.failure_of_unitarizability
#print axioms FreeGroup.injective_lift_conj_zpow_iff_of_ne
#print axioms TauCeti.Probability.ae_injective_infinitePi
#print axioms TauCeti.measurableSet_setOf_reachable
#print axioms TauCeti.connected_mulCayley_iff
#print axioms TauCeti.SerreGraph.exists_path_darts_eq
#print axioms MeasureTheory.Measure.eq_infinitePi
#print axioms Real.log_two_lt_d9
#print axioms SimpleGraph.IsAcyclic.path_concat

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let paths : List (Name × List Name) := [
    (``SpanningForest.free_forest_law, [
      ``Regular.measurable_free,
      ``free_forest,
      ``Regular.fmsf_invariant,
      ``Regular.expected_invariant]),
    (``SpanningForest.expected_degree, [
      ``Regular.degree_bounds,
      ``Regular.survival_bound,
      ``Regular.loops,
      ``Regular.expected_sum,
      ``Regular.paths_le,
      ``Regular.return_le,
      ``Regular.append_card,
      ``survival,
      ``integrated_bound,
      ``refresh_law,
      ``low_box,
      ``union_bound,
      ``Real.log_two_lt_d9,
      ``MeasureTheory.Measure.eq_infinitePi,
      ``TauCeti.SerreGraph.exists_path_darts_eq]),
    (``SpanningForest.generating_multisets, [
      ``unbounded_degree,
      ``unbounded_of_gap,
      ``Alphabet.rho_cube,
      ``Alphabet.cube_count,
      ``Regular.degree_bounds]),
    (``SpanningForest.relative_spanning_forest, [
      ``relative_lines,
      ``cost_bound,
      ``relative_forest,
      ``lines_acyclic,
      ``invariant_factor,
      ``stage_symmetry,
      ``mean_tendsto,
      ``stage_measurable,
      ``stage_connected,
      ``prune_reach,
      ``acyclic,
      ``isolate,
      ``TauCeti.Probability.ae_injective_infinitePi,
      ``TauCeti.measurableSet_setOf_reachable]),
    (``SpanningForest.edge_cost_criterion, [
      ``price_criterion,
      ``edgeAction,
      ``shift_free]),
    (``SpanningForest.conjugate_forests, [
      ``translated_forests,
      ``theta_forest,
      ``no_collision,
      ``mark_step,
      ``read_words,
      ``degree_theta,
      ``basis_injective,
      ``FreeGroup.injective_lift_conj_zpow_iff_of_ne,
      ``SimpleGraph.IsAcyclic.path_concat]),
    (``SpanningForest.failure_of_unitarizability, [
      ``not_unitarizable,
      ``network_exists,
      ``TauCeti.connected_mulCayley_iff,
      ``price_criterion,
      ``unbounded_of_cost,
      ``unbounded_ratio,
      ``relative_lines,
      ``extra_edge,
      ``translated_forests])]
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
              if (`SpanningForest).isPrefixOf c || c.toString.contains "SpanningForest." ||
                  required.contains c then todo := c :: todo
    for target in required do
      unless seen.contains target do
        throwError "{root} does not reach {target}"
    for target in root :: required do
      if audited.contains target then continue
      audited := audited.insert target
      for ax in ← collectAxioms target do
        unless allowed.contains ax do
          throwError "{target} uses a forbidden constant {ax}"
    logInfo m!"{root} reaches all {required.length} required declarations."
  logInfo m!"Axiom check passed for {audited.toList.length} declarations."
