/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Depth recursion and the two characteristic roots (§3) -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

open Real

def mu : ℝ := (3 + √17) / 2
def rho : ℝ := 1 + √2
def nu := log mu / log rho
def delta := log rho / log mu

theorem mu_gt : 2 < mu := by
  unfold mu
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 17), sqrt_nonneg 17]

theorem rho_gt : 1 < rho := by unfold rho; simp
theorem mu_pos : 0 < mu := by linarith [mu_gt]
theorem rho_pos : 0 < rho := by linarith [rho_gt]
theorem log_mu : 0 < log mu := log_pos (by linarith [mu_gt])
theorem log_rho : 0 < log rho := log_pos rho_gt
theorem nu_pos : 0 < nu := div_pos log_mu log_rho
theorem delta_pos : 0 < delta := div_pos log_rho log_mu

theorem mu_root : mu^2 = 3*mu+2 := by
  unfold mu
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]

theorem rho_root : rho^2 = 2*rho+1 := by
  unfold rho
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem powers {x y : ℝ} (hx : 1 < x) (hy : 0 < y) (n : ℕ) :
    (x^n) ^ (log y / log x) = y^n := by
  have hx' : 0 < x := by linarith
  have hl := log_pos hx
  rw [← rpow_natCast_mul hx'.le, mul_comm, rpow_mul_natCast hx'.le,
    rpow_def_of_pos hx', mul_div_cancel₀ _ hl.ne', exp_log hy]

theorem length_upper (n : ℕ) : (norm (B n) : ℝ) ≤ 2 * mu^n := by
  induction n using Nat.twoStepInduction with
  | zero => change ((norm (of (1 : Fin 2)) : ℕ) : ℝ) ≤ _; norm_num [norm_of]
  | one =>
    rw [pow_one]
    have h := (clean 0).step.2.1
    rw [← B_next] at h
    have hc : norm (B 1) ≤ 4 := by
      rw [h]
      have := norm_mul_le (A 0) (B 0)
      have ha : norm (A 0) = 1 := norm_of _
      have hb : norm (B 0) = 1 := norm_of _
      omega
    exact (show (norm (B 1) : ℝ) ≤ 4 by exact_mod_cast hc).trans (by linarith [mu_gt])
  | more n h k =>
    have step : (norm (B (n+2)) : ℝ) ≤ 3 * norm (B (n+1)) + 2 * norm (B n) := by
      exact_mod_cast length_step n
    rw [pow_add, mu_root]
    rw [pow_succ] at k
    linarith

theorem beta_upper (n : ℕ) : (beta n : ℝ) ≤ 2 * mu^n :=
  (Nat.cast_le.mpr (girth_le (derived_mem n).2 (b_ne n))).trans (length_upper n)

/-- An integral lower bound on depth avoids taking a maximum at the identity. -/
def depth : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * depth (n+1) + depth n

theorem depth_inc (n : ℕ) : depth n < depth (n+1) := by
  induction n with
  | zero => simp [depth]
  | succ n ih => rw [depth]; omega

theorem depth_ge (n : ℕ) : n+1 ≤ depth n := by
  induction n with
  | zero => simp [depth]
  | succ n ih => have := depth_inc n; omega

theorem depth_step {n m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : B (n+1) ∈ lower m) (h' : B n ∈ lower k) :
    B (n+2) ∈ lower (2*m+k) := by
  have : (lower m).Normal := by unfold lower; infer_instance
  have ha : A (n+1) ∈ lower m := by
    have hc := Normal.conj_mem _ h (B n)⁻¹
    rwa [← conj_next n, inv_inv, mul_assoc (B n)⁻¹, inv_mul_cancel_right, inv_mul_cancel_left] at hc
  rw [nested, show 2*m+k = m+k+m by omega]
  exact lower_comm (by omega) hm (commutator_mem_commutator
    (lower_comm hm hk (commutator_mem_commutator ha h')) h)

theorem depth_mem (n : ℕ) : B n ∈ lower (depth n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact mem_top _
  | one => exact derived_lower 1 (derived_mem 1).2
  | more n h k =>
    rw [depth]
    exact depth_step (by have := depth_ge (n+1); omega) (by have := depth_ge n; omega) k h

theorem depth_growth (n : ℕ) : rho^n ≤ 2 * (depth n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [depth]
  | one =>
    norm_num [depth, rho]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  | more n h k =>
    rw [depth, pow_add, rho_root]
    push_cast
    rw [pow_succ] at k
    linarith

theorem bracket_depth (m : ℕ) (hm : 0 < m) : ∃ n, m ≤ depth n ∧ depth n ≤ 3*m := by
  have h : ∃ n, m ≤ depth n := ⟨m, (depth_ge m).trans' (by omega)⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  generalize he : Nat.find h = k
  match k with
  | 0 => rw [depth]; omega
  | 1 => rw [depth]; omega
  | n+2 =>
    have := Nat.find_min h (show n+1 < Nat.find h by omega)
    have := depth_inc n
    rw [depth]
    omega

/-- Proposition 3.5 with interpolation between consecutive depths. -/
theorem alpha_upper (m : ℕ) (hm : 0 < m) : (alpha m : ℝ) ≤ 2 * (6 * (m:ℝ))^nu := by
  obtain ⟨n,h,k⟩ := bracket_depth m hm
  have e : alpha m ≤ norm (B n) := girth_le (lower_anti h (depth_mem n)) (b_ne n)
  refine (Nat.cast_le.mpr e).trans ((length_upper n).trans ?_)
  rw [← powers rho_gt mu_pos n]
  have hk : (depth n : ℝ) ≤ 3 * (m:ℝ) := by exact_mod_cast k
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (pow_nonneg rho_pos.le _)
    ((depth_growth n).trans (by linarith)) nu_pos.le) (by norm_num)

end ShortestWords
