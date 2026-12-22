/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Growth
public import TauCeti.GroupTheory.FreeGroup.ResiduallyP
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Data.Set.Finite.List

/-! # Nilpotent residual finiteness growth, Theorem 5.1 -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

open Real

def Detects (m : ℕ) (w : F) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
    Nat.card G ≤ m ∧ ∃ f : F →* G, f w ≠ 1

def UniformBound (n m : ℕ) : Prop :=
  0 < m ∧ ∀ w : F, w ≠ 1 → norm w ≤ n → Detects m w

def residual (n : ℕ) := sInf {m | UniformBound n m}

theorem finite_detection (w : F) : ∃ m : ℕ, w ≠ 1 → Detects m w := by
  by_cases hw : w = 1
  · exact ⟨1,fun h => (h hw).elim⟩
  obtain ⟨N,hN,hf,hp,hn⟩ := exists_normal_isPGroup_quotient_notMem (p := 2) hw
  exact ⟨Nat.card (F ⧸ N), fun _ =>
    ⟨F ⧸ N,inferInstance,inferInstance,hp.isNilpotent,le_rfl,QuotientGroup.mk' N,
      fun h => hn ((QuotientGroup.eq_one_iff w).mp h)⟩⟩

theorem residual_spec (n : ℕ) : UniformBound n (residual n) := by
  choose size hs using finite_detection
  obtain ⟨m,hm⟩ := ((List.finite_length_le (Fin 2 × Bool) n).image (size ∘ FreeGroup.mk)).bddAbove
  apply Nat.sInf_mem (s := {m | UniformBound n m})
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  intro w hw h
  obtain ⟨G,gr,fin,nil,le,det⟩ := hs w hw
  have hle : size w ≤ m := hm ⟨w.toWord,h,by simp [mk_toWord]⟩
  exact ⟨G,gr,fin,nil,le.trans (Nat.le_succ_of_le hle),det⟩

section
variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]

omit [Finite G] in
theorem strict_drop {k : ℕ} (hn : (⊤ : Subgroup G).lowerCentralSeries k ≠ ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries (k+1) < (⊤ : Subgroup G).lowerCentralSeries k := by
  refine lt_of_le_of_ne (lowerCentralSeries_antitone _ (Nat.le_succ _)) ?_
  intro e
  have stable (n : ℕ) : (⊤ : Subgroup G).lowerCentralSeries (k+n) =
      (⊤ : Subgroup G).lowerCentralSeries k := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc,lowerCentralSeries_succ,ih]
      exact e
  apply hn
  rw [← stable (Group.nilpotencyClass G)]
  exact lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (Nat.le_add_left _ _)

theorem card_depth (n : ℕ) (hn : (⊤ : Subgroup G).lowerCentralSeries n ≠ ⊥) :
    2^n * Nat.card ((⊤ : Subgroup G).lowerCentralSeries n) ≤ Nat.card G := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ n)
    have hne := ne_bot_of_le_ne_bot hn he
    have hlt := card_lt_of_lt (strict_drop hne)
    obtain ⟨m,hm⟩ := card_dvd_of_le he
    have h2 : 2 ≤ m := by
      by_contra! h
      have hm' : m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl|rfl
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; exact hlt.ne hm.symm
    rw [pow_succ,mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih hne)
    rw [hm,mul_comm 2]
    exact Nat.mul_le_mul_left _ h2

theorem quotient_size {w : F} {k : ℕ} (hk : 0 < k) (hm : w ∈ lower k)
    (f : F →* G) (hf : f w ≠ 1) : 2^k ≤ Nat.card G := by
  have h : (⊤ : Subgroup G).lowerCentralSeries (k-1) ≠ ⊥ := by
    have h₀ : f w ∈ (lower k).map f := ⟨w,hm,rfl⟩
    rw [lower,map_lowerCentralSeries] at h₀
    have h₁ : f w ∈ (⊤ : Subgroup G).lowerCentralSeries (k-1) :=
      lowerCentralSeries_mono _ le_top h₀
    intro he
    rw [he,mem_bot] at h₁
    exact hf h₁
  refine le_trans ?_ (card_depth _ h)
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  exact Nat.mul_le_mul_left _ ((one_lt_card_iff_ne_bot _).mpr h)

end

theorem residual_depth {k n : ℕ} (hk : 0 < k) (h : alpha k ≤ n) : 2^k ≤ residual n := by
  obtain ⟨w,hw,hn,he⟩ := shortest (lower_has k)
  obtain ⟨G,g,fin,nil,le,f,hf⟩ := (residual_spec n).2 w hn (he.le.trans h)
  exact (quotient_size hk hw f hf).trans le

theorem scale_depth (n : ℕ) (hn : 0 < n) :
    let k := ⌈2 * (n:ℝ)^delta⌉₊
    0 < k ∧ exp ((n:ℝ)^delta) ≤ (2:ℝ)^k ∧
      (alpha k : ℝ) ≤ (2 * (18:ℝ)^nu) * n := by
  let k := ⌈2 * (n:ℝ)^delta⌉₊
  have hn' : 0 < (n:ℝ) := by positivity
  have h₀ : 1 ≤ (n:ℝ)^delta := one_le_rpow (by exact_mod_cast hn) delta_pos.le
  have h₁ : 2 * (n:ℝ)^delta ≤ k := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  refine ⟨hk,?_,(alpha_upper k hk).trans ?_⟩
  · have h₂ : (1:ℝ)/2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ exp (k * log 2) := exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [Real.exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  · have h₂ : (k : ℝ) < 2 * (n:ℝ)^delta + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ : delta * nu = 1 := by
      have := log_mu.ne'
      have := log_rho.ne'
      unfold delta nu
      field_simp
    calc
      _ ≤ 2 * (18 * (n:ℝ)^delta)^nu := by
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) nu_pos.le)
          (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn'.le,
        h₃,Real.rpow_one,mul_assoc]

end ShortestWords
