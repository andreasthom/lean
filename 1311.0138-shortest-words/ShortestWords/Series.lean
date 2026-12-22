/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Construction
public import TauCeti.GroupTheory.FreeGroup.CSA
public import TauCeti.GroupTheory.FreeGroup.TwoGenerator
public import TauCeti.GroupTheory.FreeGroup.Substitution
public import TauCeti.GroupTheory.FreeGroup.Centralizer
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Series, girths and substitution (§2) -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

def lower (n : ℕ) : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries (n-1)
def girth (H : Subgroup F) : ℕ := sInf {k | ∃ w ∈ H, w ≠ (1 : F) ∧ norm w = k}
def alpha (n : ℕ) := girth (lower n)
def beta (n : ℕ) := girth (Subgroup.derivedSeries F n)

theorem lower_comm {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ⁅lower m,lower n⁆ ≤ lower (m+n) := by
  unfold lower
  exact (commutator_lowerCentralSeries_le ⊤ _ _).trans_eq (by congr 1; omega)

theorem lower_iterate (m n : ℕ) (hm : 0 < m) :
    (lower m).lowerCentralSeries n ≤ lower (m*(n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lowerCentralSeries_succ, Nat.mul_succ m (n+1)]
    exact (commutator_mono ih le_rfl).trans (lower_comm (by positivity) hm)

theorem derived_map (f : F →* F) {m : ℕ} (hf : f.range ≤ Subgroup.derivedSeries F m) (n : ℕ) :
    (Subgroup.derivedSeries F n).map f ≤ Subgroup.derivedSeries F (m+n) := by
  induction n with
  | zero => simpa [Subgroup.derivedSeries, Subgroup.map_top] using hf
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, map_commutator, ← Nat.add_assoc, Subgroup.derivedSeries_succ]
    exact commutator_mono ih ih

theorem derived_mem (n : ℕ) : A n ∈ Subgroup.derivedSeries F n ∧ B n ∈ Subgroup.derivedSeries F n := by
  induction n with
  | zero => exact ⟨mem_top _, mem_top _⟩
  | succ n ih =>
    exact ⟨commutator_mem_commutator (inv_mem ih.2) ih.1, commutator_mem_commutator ih.1 ih.2⟩

theorem lower_anti : Antitone lower :=
  fun _ _ h => lowerCentralSeries_antitone ⊤ (Nat.sub_le_sub_right h 1)

theorem derived_lower (n : ℕ) : Subgroup.derivedSeries F n ≤ lower (2^n) :=
  TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one n

def HasWord (H : Subgroup F) := ∃ w ∈ H, w ≠ (1 : F)

theorem derived_has (n : ℕ) : HasWord (Subgroup.derivedSeries F n) :=
  ⟨_, (derived_mem n).2, b_ne n⟩

theorem lower_has (n : ℕ) : HasWord (lower n) :=
  ⟨B n, lower_anti (Nat.lt_two_pow_self (n := n)).le (derived_lower n (derived_mem n).2), b_ne n⟩

theorem shortest {H : Subgroup F} (h : HasWord H) :
    ∃ w ∈ H, w ≠ (1 : F) ∧ norm w = girth H := by
  obtain ⟨w, hw, hn⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ w ∈ H, w ≠ (1 : F) ∧ norm w = k}) ⟨_,w,hw,hn,rfl⟩

theorem girth_le {H : Subgroup F} {w : F} (hw : w ∈ H) (hn : w ≠ 1) : girth H ≤ norm w :=
  Nat.sInf_le (s := {k | ∃ w ∈ H, w ≠ (1 : F) ∧ norm w = k}) ⟨w, hw, hn, rfl⟩

theorem girth_pos {H : Subgroup F} (h : HasWord H) : 0 < girth H := by
  obtain ⟨w, _, hn, he⟩ := shortest h
  rw [← he]
  exact Nat.pos_of_ne_zero (mt norm_eq_zero.mp hn)

theorem girth_anti {H K : Subgroup F} (h : H ≤ K) (hn : HasWord H) : girth K ≤ girth H := by
  obtain ⟨w, hw, hn, he⟩ := shortest hn
  exact (girth_le (h hw) hn).trans_eq he

theorem alpha_mono : Monotone alpha := fun _ n h => girth_anti (lower_anti h) (lower_has n)
theorem beta_mono : Monotone beta := fun _ n h =>
  girth_anti (Subgroup.derivedSeries_antitone F h) (derived_has n)
theorem alpha_beta (n : ℕ) : alpha (2^n) ≤ beta n := girth_anti (derived_lower n) (derived_has n)
theorem alpha_pos (n : ℕ) : 0 < alpha n := girth_pos (lower_has n)
theorem beta_pos (n : ℕ) : 0 < beta n := girth_pos (derived_has n)

theorem beta_zero : beta 0 = 1 :=
  le_antisymm ((girth_le (derived_mem 0).2 (b_ne 0)).trans_eq (norm_of 1)) (beta_pos 0)
theorem alpha_one : alpha 1 = 1 := le_antisymm ((alpha_beta 0).trans_eq beta_zero) (alpha_pos 1)

theorem subst_norm {f : Fin 2 → F} {k : ℕ} (hf : ∀ i, norm (f i) ≤ k) (w : F) :
    norm (lift f w) ≤ k * norm w := by
  have he := mk_flatMap_substituteLetter (fun i => (f i).toWord) w.toWord
  simp only [mk_toWord] at he
  rw [← he]
  exact norm_mk_le.trans (length_flatMap_substituteLetter_le fun a _ => hf a.1)

theorem rotation {H : Subgroup F} [H.Normal] (hi : ∀ f : F →* F, H.map f ≤ H)
    {w : F} (hw : w ∈ H) (hn : w ≠ 1) :
    ∃ v ∈ H, norm v ≤ norm w ∧ ¬ Commute w v := by
  have he : FreeGroup.mk w.toWord = w := mk_toWord
  change ∃ v ∈ H, norm v ≤ w.toWord.length ∧ ¬ Commute w v
  cases h : w.toWord with
  | nil => rw [h] at he; exact (hn he.symm).elim
  | cons p l =>
    rw [h] at he
    let x := FreeGroup.mk [p]
    let v := x⁻¹ * w * (x⁻¹)⁻¹
    have hv : v = FreeGroup.mk (l ++ [p]) := by
      have hh : x * FreeGroup.mk l = w := by rw [← he]; exact mul_mk
      unfold v
      rw [← hh, inv_mul_cancel_left, inv_inv]
      exact mul_mk
    by_cases hc : Commute w v
    · have hcx := (Group.isCSA_iff_isCommTransitive_and_commute_conj.mp
        IsFreeGroup.isCSA).2 w x⁻¹ hn hc
      have hp : Commute (of p.1) w := by
        replace hcx := (Commute.inv_right_iff.mp hcx).symm
        rcases p with ⟨i, _ | _⟩
        · exact Commute.inv_left_iff.mp (show Commute (of i)⁻¹ w from hcx)
        · exact hcx
      obtain ⟨z, hz⟩ := mem_zpowers_iff.mp (commute_of_iff.mp hp)
      obtain ⟨j,hj⟩ := exists_ne p.1
      have hne : z ≠ 0 := by intro h0; rw [h0,zpow_zero] at hz; exact hn hz.symm
      refine ⟨(of j)^z, hi (lift fun _ => of j) ⟨w,hw,?_⟩, ?_, ?_⟩
      · rw [← hz, map_zpow, lift_apply_of]
      · rw [← h, ← hz]
        exact le_of_eq ((norm_of_zpow j z).trans (norm_of_zpow p.1 z).symm)
      · rw [← hz, commute_of_zpow_of_zpow_iff (Ne.symm hj)]
        exact not_or.mpr ⟨hne,hne⟩
    · refine ⟨v, Normal.conj_mem w hw x⁻¹, ?_, hc⟩
      rw [hv]
      exact norm_mk_le.trans (by simp)

theorem insert_shortest {H K J : Subgroup F} [H.Normal] (hh : HasWord H) (hk : HasWord K)
    (hi : ∀ f : F →* F, H.map f ≤ H)
    (hmap : ∀ f : F →* F, f.range ≤ H → K.map f ≤ J) :
    girth J ≤ girth H * girth K := by
  obtain ⟨w,hw,hn,he⟩ := shortest hh
  obtain ⟨v,hv,hl,hc⟩ := rotation hi hw hn
  obtain ⟨u,hu,hn',he'⟩ := shortest hk
  let f : Fin 2 → F := ![w,v]
  have hf : (lift f).range ≤ H := by
    apply range_lift_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hw
    · exact hv
  have hne : lift f u ≠ 1 := by
    rw [← _root_.map_one (lift f)]
    exact fun hh => hn' (IsFreeGroup.injective_lift_of_not_commute hc hh)
  refine (girth_le (hmap _ hf ⟨u,hu,rfl⟩) hne).trans ?_
  rw [← he']
  apply subst_norm
  intro i
  fin_cases i
  · exact he.le
  · exact hl.trans_eq he

theorem lower_invariant (m : ℕ) (f : F →* F) : (lower m).map f ≤ lower m := by
  unfold lower
  rw [map_lowerCentralSeries]
  exact lowerCentralSeries_mono _ le_top

theorem alpha_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : alpha (m*n) ≤ alpha m * alpha n := by
  have : (lower m).Normal := by unfold lower; infer_instance
  apply insert_shortest (lower_has m) (lower_has n) (lower_invariant m)
  intro f hf
  unfold lower at *
  rw [map_lowerCentralSeries, Subgroup.map_top]
  refine (lowerCentralSeries_mono _ hf).trans ?_
  simpa only [Nat.sub_add_cancel hn, lower] using lower_iterate m (n-1) hm

theorem beta_add (m n : ℕ) : beta (m+n) ≤ beta m * beta n := by
  apply insert_shortest (derived_has m) (derived_has n) _ (fun f hf => derived_map f hf n)
  intro f
  simpa using derived_map f (m := 0) le_top m

theorem alpha_add (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    alpha (m+n) ≤ 2 * (alpha m + alpha n) := by
  have : (lower m).Normal := by unfold lower; infer_instance
  obtain ⟨u,hu,hn₁,he⟩ := shortest (lower_has m)
  obtain ⟨v,hv,hl,hc⟩ := rotation (lower_invariant m) hu hn₁
  obtain ⟨w,hw,hn₂,he'⟩ := shortest (lower_has n)
  obtain ⟨x,hx,hxl,hxc⟩ : ∃ x ∈ lower m, norm x ≤ girth (lower m) ∧ ¬Commute x w := by
    by_cases h : Commute u w
    · exact ⟨v,hv,hl.trans_eq he,fun h' => hc (IsFreeGroup.commute_trans h h'.symm hn₂)⟩
    · exact ⟨u,hu,he.le,h⟩
  refine (girth_le (lower_comm hm hn (commutator_mem_commutator hx hw))
    (mt commutatorElement_eq_one_iff_commute.mp hxc)).trans ?_
  rw [commutatorElement_def]
  have := norm_mul_le x w
  have := norm_mul_le (x*w) x⁻¹
  have := norm_mul_le (x*w*x⁻¹) w⁻¹
  unfold alpha
  simp only [norm_inv_eq] at *
  omega

end ShortestWords
