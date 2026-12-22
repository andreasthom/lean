/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Growth

/-! # The limits of Lemma 2.1 and the bounds of Theorem 2.2 -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

open Real Filter
open scoped Topology

def alphaRatio (n : ℕ) := log (alpha n) / log n
def betaRatio (n : ℕ) := logb 2 (beta n) / n
def alphaRate := sInf (alphaRatio '' Set.Ici 2)
def betaRate := sInf (betaRatio '' Set.Ici 1)

theorem log_alpha_nonneg (m : ℕ) : 0 ≤ log (alpha m) :=
  log_nonneg (by exact_mod_cast alpha_pos m)

theorem log_beta_nonneg (m : ℕ) : 0 ≤ logb 2 (beta m) :=
  logb_nonneg (by norm_num) (by exact_mod_cast beta_pos m)

theorem alpha_inf {m : ℕ} (hm : 2 ≤ m) : alphaRate ≤ alphaRatio m := by
  refine csInf_le ⟨0, ?_⟩ ⟨m,hm,rfl⟩
  rintro _ ⟨n,hn,rfl⟩
  exact div_nonneg (log_alpha_nonneg n)
    (log_nonneg (by exact_mod_cast (show 1 ≤ n from le_trans (by decide : 1 ≤ 2) hn)))

theorem alpha_pow (m k : ℕ) (hm : 1 < m) : alpha (m^k) ≤ alpha m ^ k := by
  induction k with
  | zero => simp [alpha_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (alpha_mul _ _ (by positivity) (by omega)).trans (Nat.mul_le_mul_right _ ih)

/-- Compare with the first power of m above n. The last, incomplete
multiplicative step costs at most one copy of log (alpha m). -/
theorem alpha_compare {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    alphaRatio n ≤ alphaRatio m + log (alpha m) / log n := by
  let k := Nat.log m n
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hu : alpha n ≤ alpha m ^ (k+1) :=
    (alpha_mono (Nat.lt_pow_succ_log_self hm n).le).trans (alpha_pow _ _ hm)
  have h₁ := log_le_log (show (0:ℝ) < alpha n by exact_mod_cast alpha_pos n)
    (show (alpha n : ℝ) ≤ alpha m ^ (k+1) by exact_mod_cast hu)
  have h₂ := log_le_log (show 0 < (m:ℝ)^k by positivity)
    (show (m:ℝ)^k ≤ n by exact_mod_cast Nat.pow_log_le_self m (by omega : n ≠ 0))
  rw [log_pow] at h₁ h₂
  push_cast at h₁
  have h₃ := mul_le_mul_of_nonneg_right h₂ (log_alpha_nonneg m)
  unfold alphaRatio
  rw [div_le_iff₀ (log_pos hn'), add_mul, div_mul_cancel₀ _ (log_pos hn').ne',
    div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (log_pos hm')]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (log_pos hm').le]

theorem alpha_limit : Tendsto alphaRatio atTop (𝓝 alphaRate) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn using hb.trans_le (alpha_inf hn)
  · obtain ⟨_,⟨m,hm,rfl⟩,hl⟩ := exists_lt_of_csInf_lt
      (show (alphaRatio '' Set.Ici 2).Nonempty from ⟨_,2,Set.self_mem_Ici,rfl⟩) hb
    have h := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (log (alpha m))
    filter_upwards [eventually_ge_atTop 2, h.eventually_lt_const (sub_pos.mpr hl)] with n hn he
    exact (alpha_compare hm hn).trans_lt (by simpa [add_comm, lt_sub_iff_add_lt] using he)

theorem beta_subadditive : Subadditive (fun n => logb 2 (beta n)) := by
  intro m n
  have hp (k : ℕ) : (0:ℝ) < beta k := by exact_mod_cast beta_pos k
  rw [← logb_mul (hp _).ne' (hp _).ne']
  exact logb_le_logb_of_le (by norm_num) (hp _) (by exact_mod_cast beta_add m n)

theorem beta_limit : Tendsto betaRatio atTop (𝓝 betaRate) := by
  have h := beta_subadditive.tendsto_lim ⟨0, by
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (log_beta_nonneg _) (by positivity)⟩
  unfold Subadditive.lim at h
  exact h

theorem alpha_rate_upper : alphaRate ≤ nu := by
  have ht := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (log 2 + nu * log 6)
  apply le_of_tendsto (show Tendsto (fun n => alphaRatio n - (log 2 + nu * log 6) / log n)
      atTop (𝓝 alphaRate) by simpa using alpha_limit.sub ht)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have h := log_le_log (show (0:ℝ) < alpha n by exact_mod_cast alpha_pos n)
    (alpha_upper n (by omega))
  rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at h
  rw [alphaRatio, ← sub_div, div_le_iff₀ (log_pos hp)]
  linarith

theorem beta_log_upper (n : ℕ) : logb 2 (beta n) ≤ logb 2 mu * n + 1 := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < beta n by exact_mod_cast beta_pos n) (beta_upper n)
  rw [logb_mul (by norm_num) (pow_pos mu_pos n).ne', logb_pow,
    show logb 2 2 = 1 by rw [logb, div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne']] at h
  linarith

theorem beta_rate_upper : betaRate ≤ logb 2 mu := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  apply le_of_tendsto (show Tendsto (fun n => betaRatio n - 1 / (n:ℝ)) atTop (𝓝 betaRate)
    by simpa using beta_limit.sub ht)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [betaRatio, ← sub_div, div_le_iff₀ (by positivity)]
  linarith [beta_log_upper n]

theorem rate_order : alphaRate ≤ betaRate := by
  apply ge_of_tendsto beta_limit
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (alpha_inf (m := 2^n) (by have := Nat.lt_two_pow_self (n := n); omega)).trans ?_
  unfold alphaRatio betaRatio
  push_cast
  rw [log_pow, logb, div_div, mul_comm (log 2)]
  exact div_le_div_of_nonneg_right (log_le_log
    (by exact_mod_cast alpha_pos (2^n)) (by exact_mod_cast alpha_beta n))
    (mul_nonneg (by positivity) (log_pos (by norm_num)).le)

/-- Malestein–Putman, Theorem 1.2, specialized to rank two. -/
def LinearDepthBound : Prop := ∀ n : ℕ, 0 < n → n ≤ alpha n

end ShortestWords
