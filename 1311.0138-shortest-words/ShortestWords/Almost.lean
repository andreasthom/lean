/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Growth
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.GCongr

/-! # Almost laws in the operator norm (§5.2) -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

open Real Filter
open scoped Matrix.Norms.L2Operator Topology

abbrev SU (k : ℕ) := Matrix.specialUnitaryGroup (Fin k) ℂ

def deviation {k : ℕ} (a : SU k) : ℝ := ‖a.val - 1‖

/-- Corollary 3.3 of *Convergent sequences in discrete groups* restricted to
SU(k), with tolerance 1/3 and one nonidentity word. -/
def SmallWord (k : ℕ) := ∃ w : F, w ≠ 1 ∧ ∀ f : F →* SU k, deviation (f w) ≤ 1 / 3

def amplitude (k : ℕ) (w : F) := sSup (Set.range fun f : F →* SU k => deviation (f w))

variable {k : ℕ}

theorem dev_nonneg (a : SU k) : 0 ≤ deviation a := norm_nonneg _

theorem unitary_val (a : SU k) : a.val ∈ unitary (Matrix (Fin k) (Fin k) ℂ) :=
  Matrix.specialUnitaryGroup_le_unitaryGroup a.property

theorem dev_conj (a b : SU k) : deviation (a*b*a⁻¹) = deviation b := by
  have he : (a*b*a⁻¹).val - 1 = a.val * (b.val-1) * a⁻¹.val := by
    have e : a.val * a⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel a)
    rw [mul_sub,mul_one,sub_mul,e]
    rfl
  rw [deviation,he,CStarRing.norm_mul_mem_unitary _ (unitary_val _),
    CStarRing.norm_mem_unitary_mul _ (unitary_val _)]
  rfl

theorem dev_comm (a b : SU k) : deviation ⁅a,b⁆ ≤ 2 * deviation a * deviation b := by
  let f := (Matrix.specialUnitaryGroup (Fin k) ℂ).subtype.toHomUnits
  have h := norm_commutator_units_sub_one_le (f a) (f b)
  change deviation ⁅a,b⁆ ≤ 2 * ‖a⁻¹.val‖ * ‖b⁻¹.val‖ * deviation a * deviation b at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (dev_nonneg _)) (dev_nonneg _))
  have h₁ := CStarRing.norm_le_one_of_mem_unitary (unitary_val a⁻¹)
  have h₂ := CStarRing.norm_le_one_of_mem_unitary (unitary_val b⁻¹)
  calc
    _ ≤ 2 * 1 * (1:ℝ) := by gcongr
    _ = _ := by norm_num

theorem free_pair (h : SmallWord k) :
    ∃ φ : F →* F, Function.Injective φ ∧ ∀ f : F →* SU k,
      deviation (f (φ (A 0))) ≤ 1/3 ∧ deviation (f (φ (B 0))) ≤ 1/3 := by
  obtain ⟨w,hn,hw⟩ := h
  have nonab : ¬IsMulCommutative F := by
    intro hi
    have e : Commute (of (0 : Fin 2)) (of 1) := (commute_iff_eq _ _).mpr (hi.is_comm.comm _ _)
    exact (by decide : (0 : Fin 2) ≠ 1) (eq_of_commute_of_of e)
  obtain ⟨g,hg⟩ := IsFreeGroup.isCSA.exists_not_commute_conj nonab hn hn
  refine ⟨lift ![g⁻¹*w*g,w],IsFreeGroup.injective_lift_of_not_commute hg,fun f => ?_⟩
  change deviation (f (lift ![g⁻¹*w*g,w] (of 0))) ≤ _ ∧
         deviation (f (lift ![g⁻¹*w*g,w] (of 1))) ≤ _
  rw [lift_apply_of,lift_apply_of]
  change deviation (f (g⁻¹*w*g)) ≤ _ ∧ deviation (f w) ≤ _
  rw [_root_.map_mul,_root_.map_mul,_root_.map_inv]
  exact ⟨by simpa only [inv_inv] using
    (show deviation ((f g)⁻¹ * f w * ((f g)⁻¹)⁻¹) ≤ 1/3 by rw [dev_conj]; exact hw f),hw f⟩

def decay (n : ℕ) := exp (-(log (3/2) * depth n))

theorem decay_start : decay 0 = 2/3 ∧ decay 1 = (2/3)^2 := by
  constructor
  · norm_num [decay,depth,exp_neg,exp_log]
  · simp only [decay,depth,mul_comm (log _),exp_neg,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 3/2)]
    norm_num

theorem decay_step (n : ℕ) : decay (n+2) = decay (n+1)*decay n*decay (n+1) := by
  unfold decay
  rw [← exp_add,← exp_add,depth]
  push_cast
  ring_nf

theorem contraction (f : F →* SU k)
    (a : deviation (f (A 0)) ≤ 1/3) (b : deviation (f (B 0)) ≤ 1/3) (n : ℕ) :
    2 * deviation (f (A n)) ≤ decay n ∧ 2 * deviation (f (B n)) ≤ decay n := by
  have eq (m : ℕ) : deviation (f (A (m+1))) = deviation (f (B (m+1))) := by
    rw [← conj_next, _root_.map_mul, _root_.map_mul, _root_.map_inv,dev_conj]
  induction n using Nat.twoStepInduction with
  | zero => rw [decay_start.1]; constructor <;> linarith
  | one =>
    rw [eq 0, and_self, B_next,map_commutatorElement,decay_start.2]
    have h := dev_comm (f (A 0)) (f (B 0))
    have := mul_le_mul a b (dev_nonneg _) (by norm_num)
    nlinarith
  | more n h j =>
    rw [eq (n+1),and_self, nested,map_commutatorElement,map_commutatorElement,decay_step]
    let x := f (A (n+1))
    let y := f (B n)
    let z := f (B (n+1))
    calc
      _ ≤ 2 * (2 * deviation ⁅x,y⁆ * deviation z) :=
        mul_le_mul_of_nonneg_left (dev_comm _ _) (by norm_num)
      _ ≤ 2 * (2 * (2 * deviation x * deviation y) * deviation z) := by
        have := dev_nonneg z
        gcongr
        exact dev_comm x y
      _ = 2 * deviation x * (2 * deviation y) * (2 * deviation z) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul j.1 h.2 (by exact mul_nonneg (by norm_num) (dev_nonneg _))
        (exp_pos _).le) j.2 (mul_nonneg (by norm_num) (dev_nonneg _))
          (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem decay_limit : Tendsto decay atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (depth n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.cast_le.mpr (Nat.le_of_succ_le (depth_ge n)))
      tendsto_natCast_atTop_atTop
  exact tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (log_pos (by norm_num : (1:ℝ) < 3/2)))

theorem amplitude_bound {φ : F →* F}
    (h : ∀ f : F →* SU k, deviation (f (φ (A 0))) ≤ 1/3 ∧ deviation (f (φ (B 0))) ≤ 1/3)
    (n : ℕ) : amplitude k (φ (A n)) ≤ decay n := by
  apply Real.sSup_le _ (exp_pos _).le
  rintro _ ⟨f,rfl⟩
  have e : 2 * deviation (f (φ (A n))) ≤ decay n :=
    (contraction (f.comp φ) (h f).1 (h f).2 n).1
  exact (show deviation (f (φ (A n))) ≤ 2 * deviation (f (φ (A n))) by
    linarith [dev_nonneg (f (φ (A n)))]).trans e

theorem subst_growth (φ : F →* F) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (norm (φ (A n)) : ℝ) ≤ M * mu^n := by
  let m := norm (φ (of 0)) + norm (φ (of 1)) + 1
  have he : lift (fun i => φ (of i)) = φ := by
    ext i
    rw [lift_apply_of]
  have hp : 0 < m := Nat.succ_pos _
  refine ⟨(m:ℝ)*2,by positivity,fun n => ?_⟩
  have hl : norm (φ (A n)) ≤ m * norm (B n) := by
    rw [← (clean n).eq,← he]
    apply subst_norm
    intro i
    unfold m
    fin_cases i <;> simp <;> omega
  rw [mul_assoc]
  exact (show (norm (φ (A n)) : ℝ) ≤ (m:ℝ) * norm (B n) by exact_mod_cast hl).trans
    (mul_le_mul_of_nonneg_left (length_upper n) (by positivity))

/-- The supremum is attained. Assigning the two generators parametrizes
all homomorphisms, and the parameter space is compact. -/
theorem amplitude_max (k : ℕ) (w : F) :
    (∃ f : F →* SU k, amplitude k w = deviation (f w)) ∧
    ∀ f : F →* SU k, deviation (f w) ≤ amplitude k w := by
  have hc : Continuous (fun p : Fin 2 → SU k => (lift p w).val) := by
    induction w using FreeGroup.induction_on with
    | one => simp only [_root_.map_one]; exact continuous_const
    | of i => simp only [lift_apply_of]; exact continuous_subtypeVal.comp (continuous_apply i)
    | inv_of i ih =>
      simp only [_root_.map_inv, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
      exact ih.star
    | mul x y ih j =>
      simp only [_root_.map_mul]
      exact ih.mul j
  have hd : Continuous (fun p : Fin 2 → SU k => deviation (lift p w)) :=
    (hc.sub continuous_const).norm
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hd.continuousOn
  have hh (f : F →* SU k) : deviation (f w) ≤ deviation (lift p w) := by
    have e : lift (fun i => f (of i)) = f := by ext; simp
    have he := hp (Set.mem_univ (fun i => f (of i)))
    change deviation (lift (fun i => f (of i)) w) ≤ _ at he
    rwa [e] at he
  have eq : amplitude k w = deviation (lift p w) :=
    IsGreatest.csSup_eq ⟨⟨lift p,rfl⟩,by rintro _ ⟨f,rfl⟩; exact hh f⟩
  exact ⟨⟨_,eq⟩,by rw [eq]; exact hh⟩

end ShortestWords
