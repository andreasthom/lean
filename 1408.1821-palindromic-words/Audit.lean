module

import all Solution
import all FinkThom.Basic
import all FinkThom.Width
import all FinkThom.Letters
import all FinkThom.PalindromicWidth
import all FinkThom.Muranov
import all FinkThom.Involutions
import all FinkThom.FeitThompson
import all FinkThom.Alternating
import all FinkThom.Covering
import all FinkThom.LiebeckShalev
import all FinkThom.ClassSizes
import all FinkThom.Consequences
import Lean.Util.CollectAxioms

open FinkThom

#print axioms PalindromicWidth.simple
#print axioms PalindromicWidth.commutator
#print axioms PalindromicWidth.justInfinite
#print axioms PalindromicWidth.finiteSimple
#print axioms PalindromicWidth.alternating
#print axioms PalindromicWidth.unbounded
#print axioms PalindromicWidth.generatingSet
#print axioms PalindromicWidth.alternatingUpper
#print axioms PalindromicWidth.rankBound

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let paths : List (Name × List Name) := [
    (``PalindromicWidth.simple, [``theorem4, ``lemma2, ``relation_cases, ``reversedRelations_normal,
      ``isPal_of_mem_reversedRelations, ``pw_eq_one, ``pw_le_iff, ``palLength_le_iff]),
    (``PalindromicWidth.commutator, [``corollary5_of_muranov, ``theorem4_exact, ``theorem4,
      ``IsSimpleGroup.finite]),
    (``PalindromicWidth.justInfinite, [``corollary6, ``finite_width_of_finite_index,
      ``shortest_coset_word, ``lemma2, ``reversedRelations_normal, ``powers_are_palindromes]),
    (``PalindromicWidth.finiteSimple, [``theorem7_of_odd_order, ``theorem7_even,
      ``theorem7_of_involution, ``odd_prime_order, ``IsPGroup.bot_lt_center,
      ``exists_prime_orderOf_dvd_card, ``class_generates, ``midpoint_cases]),
    (``PalindromicWidth.alternating, [``theorem7_alternating, ``full_support, ``double_swap,
      ``midpoint_cases, ``alternatingGroup.isSimpleGroup]),
    (``PalindromicWidth.unbounded, [``no_uniform_bound, ``theorem7_alternating]),
    (``PalindromicWidth.generatingSet, [``generating_set_bound, ``large_generator_class,
      ``width_of_class_cover, ``conjugate_two]),
    (``PalindromicWidth.alternatingUpper, [``theorem8_alternating, ``theorem8_reduction,
      ``alternating_class_bound, ``order_le_class_factorial, ``large_generator_class]),
    (``PalindromicWidth.rankBound, [``theorem8_of_estimates, ``theorem8_reduction,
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
              if (`FinkThom).isPrefixOf c || c.toString.contains "FinkThom." ||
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
