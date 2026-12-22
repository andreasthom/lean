/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Main
public import ShortestWords.Residual

/-! # Ancillary identities from §§2–3 and maximal depths of nonidentity words -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

theorem derived_iterate (m n : ℕ) :
    (Subgroup.derivedSeries (Subgroup.derivedSeries F m) n).map
      (Subgroup.derivedSeries F m).subtype = Subgroup.derivedSeries F (m+n) := by
  induction n with
  | zero => simp [Subgroup.derivedSeries,Subgroup.map_top]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, map_commutator, ih, ← Nat.add_assoc, Subgroup.derivedSeries_succ]

/-- The preliminary fourteen-letter estimate in §2. -/
theorem fourteen (a b : F) : norm ⁅⁅a,b⁆,⁅b,a⁻¹⁆⁆ ≤ 8*norm a + 6*norm b := by
  have he : ⁅⁅a,b⁆,⁅b,a⁻¹⁆⁆ =
      a*b*a⁻¹*a⁻¹*b⁻¹*a*b*a*b⁻¹*a⁻¹*a⁻¹*b*a*b⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [he]
  let w : List F := [a,b,a⁻¹,a⁻¹,b⁻¹,a,b,a,b⁻¹,a⁻¹,a⁻¹,b,a,b⁻¹]
  have hl (l : List F) : norm l.prod ≤ (l.map FreeGroup.norm).sum := by
    induction l with
    | nil => simp [FreeGroup.norm_one]
    | cons x l ih =>
      rw [List.prod_cons,List.map_cons,List.sum_cons]
      exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_left ih _)
  have := hl w
  simp only [w,List.prod_cons,List.prod_nil,mul_one,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,norm_inv_eq,mul_assoc] at this ⊢
  omega

theorem alpha_double (n : ℕ) (hn : 0 < n) : alpha (2*n) ≤ 4 * alpha n := by
  rw [two_mul]
  have := alpha_add n n hn hn
  omega

theorem fourfold (n : ℕ) (hn : 0 < n) :
    ⁅⁅lower n,lower n⁆,⁅lower n,lower n⁆⁆ ≤ lower (4*n) := by
  rw [show 4*n = n+n+(n+n) by omega]
  exact (commutator_mono (lower_comm hn hn) (lower_comm hn hn)).trans
    (lower_comm (by omega) (by omega))

def centralDepth (w : F) := sSup {n | w ∈ lower n}
def derivedDepth (w : F) := sSup {n | w ∈ Subgroup.derivedSeries F n}

theorem depth_bounded {w : F} (h : w ≠ 1) : BddAbove {n | w ∈ lower n} := by
  obtain ⟨m,hm⟩ := finite_detection w
  obtain ⟨G,gr,fin,nil,le,f,hf⟩ := hm h
  refine ⟨m,fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|a
  · exact Nat.zero_le _
  exact (Nat.lt_two_pow_self (n := n)).le.trans ((quotient_size a hn f hf).trans le)

theorem central_max {w : F} (h : w ≠ 1) :
    IsGreatest {n | w ∈ lower n} (centralDepth w) :=
  ⟨Nat.sSup_mem (show {n | w ∈ lower n}.Nonempty from ⟨1,mem_top w⟩) (depth_bounded h),
    fun _ hn => le_csSup (depth_bounded h) hn⟩

theorem derived_max {w : F} (h : w ≠ 1) :
    IsGreatest {n | w ∈ Subgroup.derivedSeries F n} (derivedDepth w) := by
  have hb : BddAbove {n | w ∈ Subgroup.derivedSeries F n} :=
    (depth_bounded h).mono (by
      intro n hn
      exact lower_anti (Nat.lt_two_pow_self (n := n)).le (derived_lower _ hn))
  exact ⟨Nat.sSup_mem ⟨0,mem_top w⟩ hb,fun _ hn => le_csSup hb hn⟩

theorem depth_recurrence (n : ℕ) :
    2 * centralDepth (B (n+1)) + centralDepth (B n) ≤ centralDepth (B (n+2)) := by
  have hp (m : ℕ) : 0 < centralDepth (B m) :=
    (central_max (b_ne m)).2 (show 1 ∈ {k | B m ∈ lower k} from mem_top (B m))
  exact (central_max (b_ne (n+2))).2
    (depth_step (hp _) (hp _) (central_max (b_ne _)).1 (central_max (b_ne _)).1)

theorem derived_depth_lower (n : ℕ) : n ≤ derivedDepth (B n) :=
  (derived_max (b_ne n)).2 (derived_mem n).2

end ShortestWords
