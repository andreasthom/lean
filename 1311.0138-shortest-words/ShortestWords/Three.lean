/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Cancellation

/-! # Three pieces of a cyclic word in a normal subgroup -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

open scoped Pointwise
open TauCeti.FreeGroup (IsNielsenReduced)
namespace Necklace
variable {ι : Type} {t : ι → F} {H : Subgroup F}
local notation "C" => FreeGroup.cancelLength

variable {X Y Z : List F}

def Cycle (t : ι → F) (L : List F) := Line t (L ++ L)

theorem Cycle.line (h : Cycle t X) : Line t X := Line.left h

theorem Cycle.turn (h : Cycle t (X ++ Y)) : Cycle t (Y ++ X) := by
  by_cases a : X = []
  · simpa [a] using h
  by_cases b : Y = []
  · simpa [b] using h
  have p := h.line
  have q : Line t (Y ++ X) := by
    have hh : Line t (X ++ (Y ++ X) ++ Y) := by simpa [Cycle,List.append_assoc] using h
    exact hh.left.right
  refine ⟨q.red, fun u hu => q.mem _ ((List.mem_append.mp hu).elim id id), ?_⟩
  apply q.adj.append q.adj
  have e := p.adj.rel_getLast_head_of_append a b
  simp only [List.getLast?_eq_some_getLast (show Y ++ X ≠ [] by simp [a]),
    List.head?_eq_some_head (show Y ++ X ≠ [] by simp [a]), List.getLast_append_of_ne_nil _ a,
    List.head_append_of_ne_nil b, Option.mem_def, Option.some.injEq]
  exact fun _ hx _ hy => by subst_vars; exact e

theorem Cycle.cost (h : Cycle t (X ++ Y)) (a : X ≠ []) (b : Y ≠ []) :
    norm (X++Y).prod = cyclic (X++Y).prod + 2 * C Y.prod X.prod := by
  have h₁ : Line t (X ++ Y ++ (X ++ Y)) := h
  have h₂ : Line t (Y ++ X ++ Y) := by
    have hh : Line t (X ++ (Y ++ X ++ Y)) := by simpa [List.append_assoc] using h₁
    exact hh.right
  rw [← cyclic_eq, (h₁.extend b).1, (h₂.extend a).2]

theorem Line.long [H.Normal] (hm : ∀ i, t i ∈ H) (h : Line t X) (a : X ≠ []) :
    girth H + 2 * pref X.prod⁻¹ X.prod ≤ norm X.prod := by
  have hx : X.prod ∈ H := by
    apply Subgroup.list_prod_mem
    intro x hx
    rcases h.mem x hx with ⟨i,rfl⟩|⟨i,hi⟩
    · exact hm i
    · exact H.inv_mem_iff.mp (hi ▸ hm i)
  have hn : X.prod ≠ 1 := fun e => a (List.length_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((h.red.length_le_norm_prod h.mem h.adj).trans_eq (norm_eq_zero.mpr e))))
  have e := cyclic_eq X.prod
  rw [cancelLength_eq_commonPrefixLength] at e
  exact (Nat.add_le_add_right (girth_cyclic hx hn) _).trans_eq e

theorem symmetry {x y : F} {d : ℕ} (a : d ≤ pref x y) : d ≤ pref y x :=
  (pref_symm _ _).symm ▸ a

/-- At the longest junction the two extra letters occur in one of two orders.
In the first order the middle piece closes along the longest common prefix.
In the second order both outer pieces do. -/
theorem three_cost {p q r : F} {a b c g : ℕ}
    (hp : g + 2 * pref p⁻¹ p ≤ norm p)
    (hq : g + 2 * pref q⁻¹ q ≤ norm q)
    (hr : g + 2 * pref r⁻¹ r ≤ norm r)
    (ha : a ≤ pref r⁻¹ p) (hb : b ≤ pref p⁻¹ q) (hc : c ≤ pref q⁻¹ r)
    (hba : b ≤ a) (hca : c ≤ a)
    (split : (a ≤ pref p q ∧ a ≤ pref q⁻¹ r⁻¹) ∨ (a ≤ pref p p⁻¹ ∧ a ≤ pref r r⁻¹)) :
    3*g + 2*a + 2*b + 2*c ≤ norm p + norm q + norm r := by
  rcases split with ⟨u,v⟩ | ⟨u,v⟩
  · have := bridge hb (hba.trans (symmetry u))
    have := bridge (bridge v ha) u
    have := bridge (hca.trans (symmetry v)) hc
    omega
  · have := symmetry u
    have := symmetry v
    have k : min b c ≤ a := (min_le_left _ _).trans hba
    have e := bridge (bridge (bridge (bridge ((min_le_right b c).trans hc)
      (k.trans v)) (k.trans ha)) (k.trans u)) ((min_le_left b c).trans hb)
    omega

def Longest (X Y Z : List F) :=
  norm (Y++Z++X).prod ≤ norm (X++Y++Z).prod ∧
  norm (Z++X++Y).prod ≤ norm (X++Y++Z).prod

theorem split_bound [H.Normal] (hm : ∀ i, t i ∈ H)
    (h : Cycle t (X ++ Y ++ Z)) (a : X ≠ []) (b : Y ≠ []) (c : Z ≠ [])
    (hl : Longest X Y Z)
    (split : let d := C Z.prod X.prod
             (d ≤ pref X.prod Y.prod ∧ d ≤ pref Y.prod⁻¹ Z.prod⁻¹) ∨
             (d ≤ pref X.prod X.prod⁻¹ ∧ d ≤ pref Z.prod Z.prod⁻¹)) :
    3 * girth H ≤ cyclic (X++Y++Z).prod := by
  have h' : Cycle t (X ++ (Y ++ Z)) := by rwa [List.append_assoc] at h
  have hr : Cycle t (Z ++ X ++ Y) := by rw [List.append_assoc]; exact h.turn
  have h₁ := h.cost (by simp [a]) c
  rw [(hr.line.extend a).2] at h₁
  have h₂ := h'.turn.cost (by simp [b]) a
  rw [(h.line.extend b).2] at h₂
  have h₃ := hr.cost (by simp [c]) b
  rw [(h'.turn.line.extend c).2] at h₃
  have e₂ : cyclic (Y++Z++X).prod = cyclic (X++Y++Z).prod := by
    rw [List.append_assoc X, List.prod_append, List.prod_append (l₁ := X), cyclic_conj]
  have e₃ : cyclic (Z++X++Y).prod = cyclic (X++Y++Z).prod := by
    rw [List.append_assoc Z, List.prod_append, List.prod_append (l₂ := Z), cyclic_conj]
  rw [e₂] at h₂
  rw [e₃] at h₃
  obtain ⟨u,v⟩ := hl
  have hba : C X.prod Y.prod ≤ C Z.prod X.prod := by omega
  have hca : C Y.prod Z.prod ≤ C Z.prod X.prod := by omega
  have h₄ := three_cost (h.line.left.left.long hm a) (h.line.left.right.long hm b)
    (h.line.right.long hm c) (cancelLength_eq_commonPrefixLength _ _).le
    (cancelLength_eq_commonPrefixLength _ _).le (cancelLength_eq_commonPrefixLength _ _).le
    hba hca split
  have h₅ := norm_mul_add_two_mul_cancelLength X.prod Y.prod
  have h₆ := norm_mul_add_two_mul_cancelLength (X++Y).prod Z.prod
  rw [(h.line.extend b).1, ← List.prod_append] at h₆
  rw [← List.prod_append] at h₅
  omega

/-- A prefix of length at most half the first factor survives, and likewise at
the other end. -/
theorem Line.preserve {P Q : List F} {d : ℕ}
    (h : Line t X) (e : X = P ++ Q) (hd : 2*d ≤ norm P.prod) : d ≤ pref X.prod P.prod := by
  subst X
  have := h.keep.1
  omega

theorem Line.preserveEnd {P Q : List F} {d : ℕ}
    (h : Line t X) (e : X = P ++ Q) (hd : 2*d ≤ norm Q.prod) : d ≤ pref X.prod⁻¹ Q.prod⁻¹ := by
  subst X
  have := h.keep.2
  omega

end Necklace

end ShortestWords
