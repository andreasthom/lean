module

import Bergman
import Lean.Util.CollectAxioms

/-! Audit the actual theorem statements and reject any additional axioms,
including proof holes. Mathematical inputs appear as theorem arguments. -/
open Bergman

#check schatten_holder
#check totalExterior
#check chart_cs
#check frame_cs
#check product_quadratic
#check eventual_positive_type
#check circle_splits
#check suTorus
#check soTorus
#check propositionC
#check propositionC_realizable
#check virtual_Q
#check positive_virtual
#check characters_of_catlin
#check weight_one_lemma
#check linear_case
#check circle_case
#check compact_rigidity
#check linear_certificate
#check peter_weyl
#print CatlinDAngelo
#print QuadraticSeparation
#check certificate_of_characters
#check certificate
#check compact_lie_linear
#print LieBase
#print AmalgamationBase
#check paper_certificate

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``schatten_holder, ``totalExterior, ``chart_cs, ``circle_splits, ``suTorus, ``soTorus,
    ``graph_formula, ``change_formula, ``frame_positive, ``plucker_equality,
    ``frame_cs, ``frame_nonneg, ``plucker_quadratic, ``product_quadratic,
    ``product_strict, ``eventual_positive_type, ``isolate_of_independent, ``fourier_nonnegative,
    ``virtual_Q, ``Supported.transfer, ``Supported.average, ``Supported.step,
    ``positive_virtual, ``characters_of_catlin, ``propositionC_realizable, ``propositionC,
    ``det_bound, ``faithful_of_trace, ``realize_H,
    ``restrict_H, ``common_swap, ``circle_rigidity, ``restriction_one,
    ``weight_one_lemma, ``matching, ``propositionA, ``compact_of_separation,
    ``Rigidity.common_piece, ``compact_rigidity, ``linear_case, ``circle_case,
    ``HilbertAction.averaging, ``HilbertAction.separates, ``peter_weyl,
    ``linear_certificate, ``certificate_of_characters, ``certificate,
    ``Lie.growth, ``Lie.local_growth, ``compact_lie_linear, ``LinearBase.lie, ``paper_certificate]
  for t in targets do
    let deps ← collectAxioms t
    for ax in deps do
      unless allowed.contains ax do
        throwError "{t} depends on an unexpected axiom {ax}"
    logInfo m!"{t}   {deps}"
