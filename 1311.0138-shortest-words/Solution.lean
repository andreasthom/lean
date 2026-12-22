/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module

public import ShortestWords

@[expose] public section
noncomputable section

open FreeGroup Subgroup Real Filter
open scoped commutatorElement Matrix.Norms.L2Operator Topology

namespace ShortestWords

/-- Lemma 2.1, Theorem 2.2 and Corollary 4.2, with explicit uniform bounds. -/
theorem shortest_words :
    Tendsto alphaRatio atTop (𝓝 alphaRate) ∧ Tendsto betaRatio atTop (𝓝 betaRate) ∧
    alphaRate ≤ betaRate ∧ alphaRate ≤ nu ∧
    logb 2 3 ≤ betaRate ∧ betaRate ≤ logb 2 mu ∧
    (∀ n : ℕ, 0 < n → (alpha n : ℝ) ≤ 2 * (6 * (n:ℝ))^nu) ∧
    (∀ n : ℕ, 3^n ≤ beta n ∧ (beta n : ℝ) ≤ 2 * mu^n) ∧
    (∀ n : ℕ, logb 2 3 * n ≤ logb 2 (beta n) ∧ logb 2 (beta n) ≤ logb 2 mu * n + 1) :=
  ⟨alpha_limit, beta_limit, rate_order, alpha_rate_upper, beta_rate_lower, beta_rate_upper,
    alpha_upper, fun n => ⟨beta_lower n,beta_upper n⟩, fun n => ⟨beta_log_lower n,beta_log_upper n⟩⟩

/-- The additional lower comparison in §2 from Malestein–Putman, Theorem 1.2. -/
theorem rate_lower (h : LinearDepthBound) : 1 ≤ alphaRate := by
  apply ge_of_tendsto alpha_limit
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  rw [alphaRatio, le_div_iff₀ (log_pos hp), one_mul]
  exact log_le_log (by positivity) (by exact_mod_cast h n (by omega))

/-- Theorem 5.1. We can take the output prefactor to be one. -/
theorem nilpotent_growth :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, exp ((n:ℝ)^delta) ≤ (residual (c*n) : ℝ) := by
  let c := ⌈2 * (18:ℝ)^nu⌉₊ + 1
  refine ⟨c,Nat.succ_pos _,fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [Nat.cast_zero, Real.zero_rpow delta_pos.ne', exp_zero]
    exact_mod_cast (residual_spec (c*0)).1
  obtain ⟨hk,hp,hl⟩ := scale_depth n hn
  have h₁ : 2 * (18:ℝ)^nu ≤ c := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h₂ := hl.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n))
  exact hp.trans (by exact_mod_cast residual_depth (n := c*n) hk (by exact_mod_cast h₂))

/-- Theorem 5.2, with uniform convergence and the power estimate for every term. -/
theorem almost_law (k : ℕ) (h : SmallWord k) :
    ∃ (w : ℕ → F) (c : ℝ), 0 < c ∧ (∀ n, w n ≠ 1) ∧
      Tendsto (fun n => amplitude k (w n)) atTop (𝓝 0) ∧
      ∀ n, amplitude k (w n) ≤ exp (-(c * (norm (w n) : ℝ)^delta)) := by
  obtain ⟨φ,inj,small⟩ := free_pair h
  obtain ⟨M,hM,hlen⟩ := subst_growth φ
  have hp := log_pos (by norm_num : (1:ℝ) < 3/2)
  let c := log (3/2) / (M^delta * 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨fun n => φ (A n),c,hc,fun n he => a_ne n (inj (he.trans (_root_.map_one φ).symm)),?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds decay_limit _
      (amplitude_bound small)
    intro n
    exact Real.sSup_nonneg (by rintro _ ⟨f,rfl⟩; exact dev_nonneg _)
  · intro n
    refine (amplitude_bound small n).trans (exp_le_exp.mpr (neg_le_neg ?_))
    calc
      _ ≤ c * (M * mu^n)^delta :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (hlen n) delta_pos.le) hc.le
      _ = c * (M^delta * rho^n) := by
        rw [Real.mul_rpow hM.le (pow_nonneg mu_pos.le _), delta,
          powers (by linarith [mu_gt] : 1 < mu) rho_pos n]
      _ ≤ c * (M^delta * (2 * (depth n : ℝ))) := by
        have := depth_growth n
        gcongr
      _ = _ := by unfold c; field_simp

/-- Theorem 4.1 for all normal subgroups of the rank-two free group. -/
theorem normal_girth (H : Subgroup F) [H.Normal] : 3 * girth H ≤ girth ⁅H,H⁆ :=
  girth_triple H

/-- The minimum defining the residual growth function really detects every
nonidentity word in the prescribed ball. -/
theorem residual_attained (n : ℕ) : UniformBound n (residual n) :=
  residual_spec n

/-- The error used in Theorem 5.2 is a maximum over all assignments. -/
theorem maximum_error (k : ℕ) (w : F) :
    (∃ f : F →* SU k, amplitude k w = deviation (f w)) ∧
    ∀ f : F →* SU k, deviation (f w) ≤ amplitude k w :=
  amplitude_max k w

end ShortestWords
