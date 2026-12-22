module

-- Inspect proof bodies for the dependency audit, including the scalar Fourier formula.
import all Bergman
import all Bergman.Amalgamation
import all Bergman.Axes
import all Bergman.Bounds
import all Bergman.Characters
import all Bergman.Circle
import all Bergman.Construction
import all Bergman.Curvature
import all Bergman.Decomposition
import all Bergman.DirectSum
import all Bergman.Embedding
import all Bergman.Exterior
import all Bergman.Faithful
import all Bergman.Forms
import all Bergman.Fourier
import all Bergman.FrameBounds
import all Bergman.Frames
import all Bergman.Kernel
import all Bergman.Linearity
import all Bergman.Minors
import all Bergman.Models
import all Bergman.PeterWeyl
import all Bergman.Plucker
import all Bergman.Polar
import all Bergman.PropositionC
import all Bergman.Pullback
import all Bergman.Reduction
import all Bergman.Rigidity
import all Bergman.Schatten
import all Bergman.Schur
import all Bergman.Setup
import all Bergman.Spectral
import all Bergman.Weights
import all PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import Lean.Util.CollectAxioms

/- Check the proof of Theorem B by itself. In particular, returning
Proposition C as an unused conjunct would fail this check. -/
open Bergman

#print Grassmannian.eventualHermitianSquares
#check propositionC
#check faithful_characters
#check restriction_theorem
#print RestrictionTheorem
#check weight_one_lemma
#check propositionA
#check compact_of_lie_circle
#check theoremB
#check paper_certificate
#print CircleReduction
#print PropositionC
#print PropositionA
#print TheoremB
#print LieBase
#print AmalgamationBase
#print axioms Bergman.restriction_theorem
#print axioms Bergman.compact_of_lie_circle
#print axioms Bergman.propositionC
#print axioms Bergman.amalgamation
#print axioms Bergman.paper_certificate

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let libraries := [
    ``Unitary.instLieGroup,
    ``TauCeti.mk_plucker_eq_mk_plucker_iff,
    ``TauCeti.fubiniStudyHermitian_apply,
    ``TauCeti.re_fubiniStudyHermitian_apply_self_pos_iff,
    ``TauCeti.linearIndependent_diagramSchurPoly,
    ``TauCeti.span_symmetricDiagramSchurPoly_eq_top,
    ``TauCeti.diagramSchurPoly_mul_alternant,
    ``TauCeti.isPolynomialRep_weylRepOfShape,
    ``TauCeti.isIrreducible_weylRepOfShape_iff,
    ``TauCeti.IsRationalRep.isIrreducible_comp_toUnits_iff,
    ``TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    ``TauCeti.fourierOp_eq_smul_id_of_isClassFunction,
    ``TauCeti.isPositiveType_iff_characterFourierCoeff_of_isClassFunction,
    ``ContRepresentation.orthonormal_characterLp]
  let required := libraries ++ [
    ``pluckerEmbedding, ``FS.deriv_norm, ``FS.polarized, ``FS.pullback, ``FS.fubiniStudy, ``schurBasis,
    ``independent_schurZ, ``span_schurZ, ``unitary_model, ``weyl_model, ``polynomial_model,
    ``distinct_characters, ``diagonal_character, ``evaluate_on_torus,
    ``orthog, ``positive_type, ``in_skeleton,
    ``schatten_holder, ``totalExterior, ``chart_cs, ``frame_cs,
    ``graph_formula, ``change_formula, ``frame_positive,
    ``Plucker.cauchy_binet, ``Plucker.factor_minors, ``frame_hermitian,
    ``frame_biform, ``plucker_inner, ``plucker_equality, ``plucker_curvature, ``product_strict,
    ``frame_min, ``laplacian_min, ``semipositive, ``product_curvature, ``product_positive,
    ``positive_of_squares, ``eventual_positive_type,
    ``omit_zero, ``torus_eval, ``restrict_Q, ``schur_coordinates, ``character_coordinates,
    ``fourier_coefficient, ``coefficients_nonnegative, ``reinsert_zero,
    ``polynomial_directSum, ``realize_expansion, ``propositionC,
    ``qc, ``det_bound, ``faithful_of_trace, ``realize_H, ``faithful_characters,
    ``compact_lie_detect, ``Reduction.augment, ``Reduction.separators, ``Reduction.product_amalgam,
    ``Reduction.liftLie, ``Reduction.lie_case, ``Reduction.unitary_atlas, ``Reduction.unitary_case,
    ``compact_of_lie_circle,
    ``dualRep, ``tensorRep, ``occurs_zero, ``occurs_neg, ``occurs_add, ``occurring,
    ``detects_circle, ``generator_one, ``restriction_one, ``restriction_theorem,
    ``compact_lie_linear, ``add_weight_one, ``weight_one_lemma,
    ``restrict_H, ``common_swap, ``circle_splits, ``match_multiplicities,
    ``circle_rigidity, ``circleA, ``circleB, ``suTorus, ``soTorus,
    ``agree_on_torus, ``compact_rigidity, ``peter_weyl, ``assemble,
    ``amalgamationBase_of_torus, ``theoremB]
  let mut seen : NameSet := {}
  let mut todo : List Name := [``Bergman.amalgamation]
  repeat
    match todo with
    | [] => break
    | n :: ns =>
      todo := ns
      if seen.contains n then continue
      seen := seen.insert n
      if let some d := env.find? n then
        if let some e := d.value? (allowOpaque := true) then
          for c in e.getUsedConstants do
            if (`Bergman).isPrefixOf c || libraries.contains c then todo := c :: todo
  for t in required do
    unless seen.contains t do
      throwError "The proof of Theorem B does not reach {t}"
  for t in [``lieBase_of_torus, ``propositionA] do
    if seen.contains t then
      throwError "Unexpected dependence of the compact proof on {t}"
  for t in [``Bergman.amalgamation, ``paper_certificate, ``lieBase_of_torus, ``propositionA] ++ required do
    let deps ← collectAxioms t
    for ax in deps do
      unless allowed.contains ax do
        throwError "{t} depends on an unexpected axiom {ax}"
  logInfo m!"Checked {required.length} proof dependencies and {required.length + 4} axiom lists."
