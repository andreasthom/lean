module

import all Solution
import all PalindromicWidth.Basic
import all PalindromicWidth.Width
import all PalindromicWidth.Letters
import all PalindromicWidth.Length
import all PalindromicWidth.CommutatorWidth
import all PalindromicWidth.Involutions
import all PalindromicWidth.OddOrder
import all PalindromicWidth.Alternating
import all PalindromicWidth.Covering
import all PalindromicWidth.ClassCovering
import all PalindromicWidth.ClassSizes
import all PalindromicWidth.Consequences
import Lean.Util.CollectAxioms

open PalindromicWidth

#print axioms PalindromicWidth.simple_eq_one_after_insert
#print axioms PalindromicWidth.exists_width_one_with_unbounded_commutator_width
#print axioms PalindromicWidth.just_infinite_lt_top_after_insert
#print axioms PalindromicWidth.finite_simple_exists_width_gt_one
#print axioms PalindromicWidth.alternating_lower_bound
#print axioms PalindromicWidth.unbounded_on_alternating
#print axioms PalindromicWidth.linear_bound_by_generators
#print axioms PalindromicWidth.alternating_upper_bound
#print axioms PalindromicWidth.linear_bound_by_rank_and_generators

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let paths : List (Name × List Name) := [
    (``PalindromicWidth.simple_eq_one_after_insert, [
      ``all_palindromes_after_insert, ``reversed_relations_ne_bot_after_insert, ``relation_cases,
      ``reversedRelations_normal,
      ``isPal_of_mem_reversedRelations, ``pw_eq_one, ``pw_le_iff, ``palLength_le_iff]),
    (``PalindromicWidth.exists_width_one_with_unbounded_commutator_width, [
      ``width_one_of_unbounded_commutator_width, ``width_one_finite_extension,
      ``all_palindromes_after_insert,
      ``IsSimpleGroup.finite]),
    (``PalindromicWidth.just_infinite_lt_top_after_insert, [
      ``finite_width_after_insert, ``finite_width_of_finite_index,
      ``shortest_coset_word, ``reversed_relations_ne_bot_after_insert, ``reversedRelations_normal,
      ``powers_are_palindromes]),
    (``PalindromicWidth.finite_simple_exists_width_gt_one, [
      ``width_gt_one_of_odd_order_solvable, ``width_gt_one_of_even_order,
      ``width_gt_one_of_involution, ``odd_prime_order, ``IsPGroup.bot_lt_center,
      ``exists_prime_orderOf_dvd_card, ``class_generates, ``midpoint_cases]),
    (``PalindromicWidth.alternating_lower_bound, [
      ``alternating_support_bound, ``full_support, ``double_swap,
      ``midpoint_cases, ``alternatingGroup.isSimpleGroup]),
    (``PalindromicWidth.unbounded_on_alternating, [
      ``no_uniform_bound, ``alternating_support_bound]),
    (``PalindromicWidth.linear_bound_by_generators, [
      ``generating_set_bound, ``large_generator_class,
      ``width_of_class_cover, ``conjugate_two]),
    (``PalindromicWidth.alternating_upper_bound, [
      ``alternating_bound_of_class_covering, ``width_bound_of_class_estimates,
      ``alternating_class_bound, ``order_le_class_factorial, ``large_generator_class]),
    (``PalindromicWidth.linear_bound_by_rank_and_generators, [
      ``uniform_bound_of_class_estimates, ``width_bound_of_class_estimates,
      ``large_generator_class, ``width_of_class_cover, ``conjugate_two])]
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
              if (`PalindromicWidth).isPrefixOf c || c.toString.contains "PalindromicWidth." ||
                  required.contains c then todo := c :: todo
    for target in required do
      unless seen.contains target do
        throwError "{root} does not reach {target}"
    for target in root :: required ++ [``signed_iff, ``append_relation, ``palLength_finite,
        ``class_bound_of_field_estimates] do
      if audited.contains target then continue
      audited := audited.insert target
      for ax in ← collectAxioms target do
        unless allowed.contains ax do
          throwError "{target} uses a forbidden constant {ax}"
    logInfo m!"{root} reaches all {required.length} required declarations."
  logInfo m!"Axiom check passed for {audited.toList.length} declarations."
