module

public import Bergman.Polar
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral

/-! Character rigidity for continuous unitary representations of compact groups.
Averaging a matrix unit between residual spaces gives a nonzero intertwiner
whenever the common residual character is nonzero at the identity. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix MeasureTheory Module
open scoped Matrix ComplexOrder

namespace Rigidity

variable {d : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  {π τ : G →ₜ* U d} {A B : Mat d}

def Inter (π τ : G →ₜ* U d) (A : Mat d) : Prop :=
  ∀ g, (π g).val * A = A * (τ g).val

lemma Inter.adj (h : Inter π τ A) : Inter τ π Aᴴ := by
  intro g
  have he := congrArg Matrix.conjTranspose (h g⁻¹).symm
  simpa only [map_inv, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose] using he

lemma normalize (hb : B ≠ 0) (hi : Inter π τ B) (hl : Aᴴ * B = 0) (hr : B * Aᴴ = 0) :
    ∃ C : Mat d, C ≠ 0 ∧ Inter π τ C ∧ Partial C ∧ Aᴴ * C = 0 ∧ C * Aᴴ = 0 := by
  obtain ⟨H,hn,hs,hh,hc⟩ := inverse_root (posSemidef_conjTranspose_mul_self B)
    (mt conjTranspose_mul_self_eq_zero.mp hb)
  have he : B * H ≠ 0 := by
    intro hz
    apply hn
    rw [← hh, Matrix.mul_assoc H (Bᴴ * B), Matrix.mul_assoc Bᴴ, hz, mul_zero,
      mul_zero, zero_mul]
  refine ⟨B * H, he, ?_, ?_, ?_, ?_⟩
  · intro g
    have hg : (τ g).val * (Bᴴ * B) = Bᴴ * B * (τ g).val := by
      rw [← Matrix.mul_assoc, hi.adj g, Matrix.mul_assoc, hi g, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, hi g, Matrix.mul_assoc, hc _ hg, Matrix.mul_assoc]
  · unfold Partial
    rw [conjTranspose_mul, hs]
    calc
      _ = B * (H * (Bᴴ * B) * H * H) := by
        have hcomm := hc (Bᴴ * B) rfl
        conv_rhs => rw [Matrix.mul_assoc H (Bᴴ * B) H, hcomm]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hh]
  · rw [← Matrix.mul_assoc, hl, zero_mul]
  · have hs' : H * Aᴴ = 0 := by
      have hcomm := hc (Bᴴ * B) rfl
      conv_lhs => lhs; rw [← hh]
      rw [Matrix.mul_assoc H (Bᴴ * B) H, hcomm, ← Matrix.mul_assoc H H (Bᴴ * B),
        Matrix.mul_assoc (H * H) (Bᴴ * B) H, hcomm]
      simp only [Matrix.mul_assoc, hr, Matrix.mul_zero]
    rw [Matrix.mul_assoc, hs', mul_zero]

lemma residual_trace (he : ∀ g, tr (π g) = tr (τ g)) (hi : Inter π τ A) (g : G) :
    ((π g).val * (1 - A * Aᴴ)).trace = ((τ g).val * (1 - Aᴴ * A)).trace := by
  unfold tr at he
  rw [Matrix.mul_sub, Matrix.mul_sub, mul_one, mul_one, trace_sub, trace_sub, he,
    ← Matrix.mul_assoc, hi g, Matrix.mul_assoc A, trace_mul_comm A, Matrix.mul_assoc]

lemma sum_entries (P Q : Mat d) :
    ∑ i : Fin d, ∑ j : Fin d, (P * (Matrix.single i j 1 : Mat d) * Qᴴ) i j = P.trace * star Q.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.single_mul_apply_same]
  · intro k _ hk
    simp [Matrix.single_mul_apply_of_ne, hk]
  · simp

variable [IsTopologicalGroup G] [CompactSpace G]

open scoped Matrix.Norms.L2Operator in
lemma common_piece (he : ∀ g, tr (π g) = tr (τ g)) (hi : Inter π τ A) (ha : Partial A)
    (hne : A * Aᴴ ≠ 1) :
    ∃ B : Mat d, B ≠ 0 ∧ Inter π τ B ∧ Aᴴ * B = 0 ∧ B * Aᴴ = 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let P := 1 - A * Aᴴ
  let Q := 1 - Aᴴ * A
  let L (g : G) := (π g).val * P
  let R (g : G) := (τ g).val * Q
  have hL : Continuous L := (continuous_subtypeVal.comp (map_continuous π)).mul continuous_const
  have hR : Continuous R := (continuous_subtypeVal.comp (map_continuous τ)).mul continuous_const
  let F (i j : Fin d) (g : G) := L g * Matrix.single i j 1 * (R g)ᴴ
  have hF (i j) : Continuous (F i j) :=
    (hL.mul continuous_const).mul hR.matrix_conjTranspose
  have hfi (i j) : Integrable (F i j) μ :=
    (hF i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D (i j) := ∫ g, F i j g ∂μ
  have hP : Aᴴ * P = 0 := by
    have ht : Aᴴ * A * Aᴴ = Aᴴ := by
      simpa [Matrix.mul_assoc] using congrArg Matrix.conjTranspose (show A * Aᴴ * A = A from ha)
    unfold P
    rw [Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, ht, sub_self]
  have hQ : A * Q = 0 := by
    unfold Q
    rw [Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, ha, sub_self]
  have hneP : P.trace ≠ 0 := by
    have ep : P * Pᴴ = P := by
      have hpstar : Pᴴ = P := by simp [P]
      rw [hpstar]
      conv_lhs => lhs; unfold P
      rw [Matrix.sub_mul, one_mul, Matrix.mul_assoc, hP, mul_zero, sub_zero]
    have hp : P.PosSemidef := ep ▸ posSemidef_self_mul_conjTranspose P
    exact mt hp.trace_eq_zero_iff.mp (sub_ne_zero.mpr (Ne.symm hne))
  have hex : ∃ i j, D i j ≠ 0 := by
    by_contra! hz
    let f (g : G) := ‖(L g).trace‖^2
    have hf : Continuous f := hL.matrix_trace.norm.pow 2
    have hpos : 0 < ∫ g, f g ∂μ :=
      integral_pos_of_integrable_nonneg_ne_zero hf
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun _ => sq_nonneg _) (x := 1) (by simp [f,L,hneP])
    have hsum (g : G) : (f g : ℂ) = ∑ i, ∑ j, F i j g i j := by
      have heq : (L g).trace = (R g).trace := residual_trace he hi g
      unfold F f
      rw [sum_entries, ← heq, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    have hentry (i j) : Integrable (fun g => F i j g i j) μ :=
      ((hF i j).matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero : (↑(∫ g, f g ∂μ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal]
      simp_rw [hsum]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hentry i j))]
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_finsetSum _ (fun j _ => hentry i j)]
      apply Finset.sum_eq_zero
      intro j _
      let l := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
      change ∫ g, l (F i j g) ∂μ = 0
      rw [l.integral_comp_comm (hfi i j)]
      change l (D i j) = 0
      rw [hz, map_zero]
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hzero)
  obtain ⟨i,j,hij⟩ := hex
  refine ⟨D i j,hij,?_,?_,?_⟩
  · intro x
    have hm (g : G) : (π x).val * F i j g = F i j (x*g) * (τ x).val := by
      have hl : L (x*g) = (π x).val * L g := by simp [L,Matrix.mul_assoc]
      have hr : R (x*g) = (τ x).val * R g := by simp [R,Matrix.mul_assoc]
      unfold F
      rw [hl, hr, conjTranspose_mul (τ x).val (R g)]
      simp only [Matrix.mul_assoc, show (τ x).valᴴ * (τ x).val = 1 from (τ x).property.1,
        mul_one]
    unfold D
    rw [← integral_const_mul_of_integrable (hfi i j)]
    simp_rw [hm]
    exact (integral_mul_left_eq_self (μ := μ) (fun g => F i j g * (τ x).val) x).trans
      (integral_mul_const_of_integrable (hfi i j))
  · have hm (g : G) : Aᴴ * L g = 0 := by
      unfold L
      rw [← Matrix.mul_assoc, ← hi.adj g, Matrix.mul_assoc, hP, mul_zero]
    unfold D
    rw [← integral_const_mul_of_integrable (hfi i j)]
    simp only [F, ← Matrix.mul_assoc, hm, zero_mul, integral_zero]
  · have hm (g : G) : (R g)ᴴ * Aᴴ = 0 := by
      rw [← conjTranspose_mul, show A * R g = 0 by
        unfold R
        rw [← Matrix.mul_assoc, ← hi g, Matrix.mul_assoc, hQ, mul_zero], conjTranspose_zero]
    unfold D
    rw [← integral_mul_const_of_integrable (hfi i j)]
    simp only [F, Matrix.mul_assoc, hm, mul_zero, integral_zero]

end Rigidity

open Rigidity in
theorem compact_rigidity (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : Rigid G := by
  classical
  intro d π τ he
  let valid (n : ℕ) := ∃ A : Mat d, Inter π τ A ∧ Partial A ∧
    finrank ℂ (LinearMap.ker A.mulVecLin) = n
  have hex : ∃ n, valid n := by
    refine ⟨_,0,fun _ => by simp,by simp [Partial],rfl⟩
  obtain ⟨A,hi,ha,hk⟩ := Nat.find_spec hex
  have hu : A * Aᴴ = 1 := by
    by_contra hn
    obtain ⟨B,hb,hj,hl,hr⟩ := common_piece he hi ha hn
    obtain ⟨C,hc,hcI,hcP,hl',hr'⟩ := normalize hb hj hl hr
    have hh : Inter π τ (A+C) := fun g => by
      rw [Matrix.mul_add, Matrix.add_mul, hi g, hcI g]
    have hm := Nat.find_min' hex (m := finrank ℂ (LinearMap.ker (A+C).mulVecLin))
      ⟨A+C, hh, extend_partial ha hcP hl' hr', rfl⟩
    rw [← hk] at hm
    exact (Submodule.finrank_lt_finrank_of_lt (smaller_kernel ha hc hl' hr')).not_ge hm
  let u : U d := ⟨A,mem_unitaryGroup_iff.mpr hu⟩
  refine ⟨u,fun g => ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  exact Subtype.ext (hi g)

end Bergman
