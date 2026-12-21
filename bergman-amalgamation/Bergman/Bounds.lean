module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Sharp determinant bounds for the unitary binomial factors of §§2–3. -/
@[expose] public noncomputable section
namespace Bergman

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev U (m : ℕ) := ↥(Matrix.unitaryGroup (Fin m) ℂ)
def tr {m : ℕ} (u : U m) := u.val.trace

variable {m : ℕ}

open scoped Matrix.Norms.Elementwise in
instance compactU (m : ℕ) : CompactSpace (U m) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Mat m) 1).of_isClosed_subset
  · have h : (↑(Matrix.unitaryGroup (Fin m) ℂ) : Set (Mat m)) =
        {a | a * star a = 1} := Set.ext fun _ => Matrix.mem_unitaryGroup_iff
    rw [h]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
  · intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary ha

/-- Includes vanishing factors. A product at its positive upper bound
requires equality in every single factor. -/
theorem product_bound {ι : Type*} (s : Multiset ι) (f : ι → ℂ) (b : ℝ)
    (hb : 0 < b) (h : ∀ i ∈ s, ‖f i‖ ≤ b) :
    ‖(s.map f).prod‖ ≤ b ^ s.card ∧
    (‖(s.map f).prod‖ = b ^ s.card → ∀ i ∈ s, ‖f i‖ = b) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.forall_mem_cons] at h
    obtain ⟨hl, he⟩ := ih h.2
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ',
      Multiset.forall_mem_cons]
    refine ⟨mul_le_mul h.1 hl (norm_nonneg _) hb.le, fun eq => ?_⟩
    have ha : ‖f a‖ = b := h.1.eq_or_lt.resolve_right fun lt =>
      (mul_lt_mul_of_nonneg_of_pos lt hl (norm_nonneg _) (pow_pos hb _)).ne eq
    rw [ha] at eq
    exact ⟨ha, he (mul_left_cancel₀ hb.ne' eq)⟩

private lemma unit_strict (z : ℂ) (hz : ‖z‖ = 1) (he : ‖-1 - z‖ = 2) : z = 1 := by
  have hn : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq, hz]
  have h : Complex.normSq (1 + z) = 4 := by
    rw [show 1 + z = -(-1 - z) by ring, Complex.normSq_eq_norm_sq, norm_neg, he]
    norm_num
  rw [Complex.normSq_add, hn, Complex.normSq_one] at h
  symm
  apply sub_eq_zero.mp
  rw [← Complex.normSq_eq_zero, Complex.normSq_sub, hn, Complex.normSq_one]
  linarith

section Spectrum
open scoped Matrix.Norms.L2Operator
local instance (m : ℕ) : CStarAlgebra (Mat m) where

/-- Evaluate the characteristic polynomial at -1. The equality case uses
the continuous functional calculus for normal matrices. -/
theorem det_bound (u : U m) :
    ‖(1 + u.val).det‖ ≤ (2 : ℝ)^m ∧
    (‖(1 + u.val).det‖ = (2 : ℝ)^m → u = 1) := by
  have hs := IsAlgClosed.splits u.val.charpoly
  have hc : u.val.charpoly.roots.card = m := by
    simpa [Matrix.charpoly_natDegree_eq_dim] using
      (Polynomial.Splits.natDegree_eq_card_roots hs).symm
  have hr (z : ℂ) : z ∈ u.val.charpoly.roots ↔ z ∈ spectrum ℂ u.val := by
    rw [Polynomial.mem_roots u.val.charpoly_monic.ne_zero,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hz (z : ℂ) (h : z ∈ u.val.charpoly.roots) : ‖z‖ = 1 :=
    CStarRing.norm_of_mem_unitary (spectrum_subset_unitary_of_mem_unitary u.property ((hr z).mp h))
  have p := product_bound u.val.charpoly.roots (fun z => -1 - z) 2 (by norm_num)
    (fun z h => (norm_sub_le _ _).trans (by simp [hz z h]; norm_num))
  rw [hc, ← hs.eval_eq_prod_roots_of_monic u.val.charpoly_monic,
    Matrix.eval_charpoly, map_neg, map_one, show -1 - u.val = -(1 + u.val) by abel,
    Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at p
  refine ⟨p.1, fun he => Subtype.ext ?_⟩
  apply CFC.eq_one_of_spectrum_subset_one (R := ℂ) u.val _ (isStarNormal_of_mem_unitary u.property)
  intro z h
  exact unit_strict z (hz z ((hr z).mpr h)) (p.2 he z ((hr z).mpr h))
end Spectrum

/-- The determinant product on U(m), before taking powers. -/
def Q {s : ℕ} (k : Fin s → ℕ) (u : U m) : ℂ :=
  ∏ j, (1 + u.val ^ k j).det

variable {s : ℕ}

theorem Q_one (k : Fin s → ℕ) :
    Q k (1 : U m) = ((2 : ℂ)^m)^s := by
  have h : (1 : Mat m) + 1 = (2 : ℂ) • (1 : Mat m) := (two_smul _ _).symm
  simp [Q, h]

theorem Q_bound (k : Fin s → ℕ) (u : U m) :
    ‖Q k u‖ ≤ ((2 : ℝ)^m)^s ∧
    (‖Q k u‖ = ((2 : ℝ)^m)^s → ∀ j, u ^ k j = 1) := by
  have h := product_bound (Finset.univ : Finset (Fin s)).val
    (fun j => (1 + u.val ^ k j).det) ((2 : ℝ)^m) (by positivity)
    (fun j _ => (det_bound (u ^ k j)).1)
  simp only [Finset.mem_val, Finset.mem_univ, forall_const, ← Finset.card_def,
    Finset.card_univ, Fintype.card_fin, ← Finset.prod_eq_multiset_prod] at h
  exact ⟨h.1, fun he j => (det_bound (u ^ k j)).2 (h.2 he j)⟩

end Bergman
