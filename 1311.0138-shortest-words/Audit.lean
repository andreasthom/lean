module

import all Solution
import all ShortestWords.Almost
import all ShortestWords.Blocks
import all ShortestWords.Cancellation
import all ShortestWords.Construction
import all ShortestWords.Definitions
import all ShortestWords.Depth
import all ShortestWords.Growth
import all ShortestWords.Limits
import all ShortestWords.Main
import all ShortestWords.Nielsen
import all ShortestWords.Partition
import all ShortestWords.Residual
import all ShortestWords.Series
import all ShortestWords.Three
import Lean.Util.CollectAxioms

open ShortestWords ShortestWords.Necklace

#print axioms ShortestWords.shortest_words
#print axioms ShortestWords.normal_girth
#print axioms ShortestWords.rate_lower
#print axioms ShortestWords.nilpotent_growth
#print axioms ShortestWords.residual_attained
#print axioms ShortestWords.almost_law
#print axioms ShortestWords.maximum_error
#print axioms ShortestWords.depth_recurrence
#print axioms ShortestWords.derived_depth_lower
#print axioms ShortestWords.length_lower
#print axioms ShortestWords.alpha_add
#print axioms ShortestWords.fourteen
#print axioms ShortestWords.derived_iterate
#print axioms ShortestWords.fourfold
#print axioms ShortestWords.alpha_double

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let paths : List (Name × List Name) := [
    (``shortest_words, [``alpha_limit,
      ``beta_limit,
      ``alpha_compare,
      ``alpha_pow,
      ``alpha_mul,
      ``beta_add,
      ``insert_shortest,
      ``rotation,
      ``IsFreeGroup.injective_lift_of_not_commute,
      ``IsFreeGroup.isCSA,
      ``FreeGroup.length_flatMap_substituteLetter_le,
      ``Subadditive.tendsto_lim,
      ``alpha_upper,
      ``beta_upper,
      ``length_upper,
      ``bracket_depth,
      ``depth_mem,
      ``depth_step,
      ``nested,
      ``triple_comm,
      ``length_step,
      ``clean,
      ``Clean.step,
      ``derived_mem,
      ``mu_root,
      ``rho_root,
      ``depth_growth,
      ``beta_lower,
      ``girth_triple,
      ``rate_order,
      ``TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one,
      ``Subgroup.commutator_lowerCentralSeries_le]),
    (``normal_girth, [``triple,
      ``finite_support,
      ``finite_reduction,
      ``TauCeti.FreeGroup.exists_reflTransGen_nielsenStep_isNielsenReduced,
      ``TauCeti.FreeGroup.IsNielsenReduced.length_le_norm_prod,
      ``TauCeti.FreeGroup.IsNielsenReduced.cancelLength_add_cancelLength_lt,
      ``balanced_spell,
      ``reduce_balanced,
      ``partition,
      ``crossing,
      ``separated,
      ``compress,
      ``partners,
      ``three_cost,
      ``Line.cut,
      ``Line.keep,
      ``girth_cyclic,
      ``FreeGroup.cancelLength_self,
      ``FreeGroup.norm_mul_mul_of_cancelLength_add_lt]),
    (``rate_lower, [``alpha_limit]),
    (``nilpotent_growth, [``residual_depth,
      ``residual_spec,
      ``quotient_size,
      ``card_depth,
      ``strict_drop,
      ``alpha_upper,
      ``scale_depth,
      ``FreeGroup.exists_normal_isPGroup_quotient_notMem]),
    (``residual_attained, [``finite_detection,
      ``IsPGroup.isNilpotent]),
    (``almost_law, [``free_pair,
      ``IsFreeGroup.injective_lift_of_not_commute,
      ``contraction,
      ``dev_comm,
      ``norm_commutator_units_sub_one_le,
      ``dev_conj,
      ``subst_growth,
      ``decay_limit,
      ``nested,
      ``powers]),
    (``maximum_error, [``amplitude_max]),
    (``depth_recurrence, [``central_max,
      ``depth_step]),
    (``derived_depth_lower, [``derived_max]),
    (``length_lower, [``Clean.step]),
    (``alpha_add, [``rotation]),
    (``fourteen, []),
    (``derived_iterate, []),
    (``fourfold, []),
    (``alpha_double, [``alpha_add])]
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
              if (`ShortestWords).isPrefixOf c ||
                  c.toString.contains "ShortestWords." || required.contains c then todo := c :: todo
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
