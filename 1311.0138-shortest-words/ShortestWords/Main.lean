/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Nielsen
public import ShortestWords.Limits

/-! # Theorems 4.1 and 2.2 -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

open Real Filter
open scoped Topology

/-- Theorem 4.1. The minimum over the empty set is zero. -/
theorem girth_triple (H : Subgroup F) [H.Normal] : 3 * girth H ≤ girth ⁅H,H⁆ := by
  by_cases h : HasWord H
  · obtain ⟨x,hx,hn⟩ := h
    have nonab : ¬IsMulCommutative F := by
      intro hi
      have e : Commute (of (0 : Fin 2)) (of 1) := (commute_iff_eq _ _).mpr (hi.is_comm.comm _ _)
      exact (by decide : (0 : Fin 2) ≠ 1) (eq_of_commute_of_of e)
    obtain ⟨f,hf⟩ := IsFreeGroup.isCSA.exists_not_commute_conj nonab hn hn
    have hfx : f⁻¹*x*f ∈ H := by simpa using Normal.conj_mem _ hx f⁻¹
    have he : HasWord ⁅H,H⁆ :=
      ⟨_,commutator_mem_commutator hfx hx,mt commutatorElement_eq_one_iff_commute.mp hf⟩
    obtain ⟨w,hw,hw',e⟩ := shortest he
    exact (Necklace.triple hw hw').trans ((Necklace.cyclic_le _).trans_eq e)
  · have hs : {k | ∃ w ∈ H, w ≠ (1 : F) ∧ norm w = k} = (∅ : Set ℕ) := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨w,hw,hn,_⟩
      exact h ⟨w,hw,hn⟩
    simp [girth,hs]

theorem beta_lower (n : ℕ) : 3^n ≤ beta n := by
  induction n with
  | zero => simp [beta_zero]
  | succ n ih =>
    rw [pow_succ',beta,Subgroup.derivedSeries_succ]
    exact (Nat.mul_le_mul_left 3 ih).trans (girth_triple _)

theorem beta_log_lower (n : ℕ) : logb 2 3 * n ≤ logb 2 (beta n) := by
  rw [mul_comm,← logb_pow]
  exact logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast beta_lower n)

theorem beta_rate_lower : logb 2 3 ≤ betaRate := by
  apply ge_of_tendsto beta_limit
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (beta_log_lower n)

end ShortestWords
