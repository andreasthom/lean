/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Series
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Reduction
public import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic

/-! # Local cancellation for Nielsen reduced products (§4) -/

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
abbrev signed (t : ι → F) := Set.range t ∪ (Set.range t)⁻¹

structure Line (t : ι → F) (L : List F) : Prop where
  red : IsNielsenReduced t
  mem : ∀ x ∈ L, x ∈ signed t
  adj : L.IsChain fun x y => x * y ≠ 1

variable {X Y Z : List F} {x y z : F}

theorem Line.left (h : Line t (X ++ Y)) : Line t X :=
  ⟨h.red, fun _ hx => h.mem _ (List.mem_append_left _ hx), h.adj.left_of_append⟩

theorem Line.right (h : Line t (X ++ Y)) : Line t Y :=
  ⟨h.red, fun _ hx => h.mem _ (List.mem_append_right _ hx), h.adj.right_of_append⟩

theorem Line.tail (h : Line t (x :: X)) : Line t X :=
  ⟨h.red, fun _ hx => h.mem _ (List.mem_cons_of_mem _ hx), h.adj.tail⟩

theorem Line.first (h : Line t (x :: X)) : x ∈ signed t :=
  h.mem x (List.mem_cons_self ..)

theorem Line.survive (h : Line t (x :: y :: z :: X)) : C x y + C y z < norm y :=
  h.red.cancelLength_add_cancelLength_lt h.first h.tail.first h.tail.tail.first
    h.adj.rel h.tail.adj.rel

theorem Line.start (h : Line t (x :: y :: Y)) : C x (y :: Y).prod = C x y := by
  induction Y generalizing x y with
  | nil => simp
  | cons z Y ih =>
    rw [List.prod_cons]
    apply right_cancel
    rw [ih h.tail]
    exact h.survive

theorem Line.finish (h : Line t (X ++ [x,y])) : C (X ++ [x]).prod y = C x y := by
  induction X using List.reverseRec generalizing x y with
  | nil => simp
  | append_singleton X z ih =>
    have hh : Line t (X ++ [z,x,y]) := by simpa using h
    have hh' : Line t (X ++ [z,x]) := Line.left (Y := [y]) (by simpa using hh)
    rw [List.prod_append (l₂ := [x]), List.prod_singleton]
    apply left_cancel
    rw [ih hh']
    exact hh.right.survive

/-- Only the factors at a junction determine its cancellation. -/
theorem Line.cut (h : Line t ((X ++ [x]) ++ y :: Y)) :
    C (X ++ [x]).prod (y :: Y).prod = C x y := by
  induction Y generalizing y with
  | nil => simpa using (Line.finish (X := X) (x := x) (y := y) (t := t) (by simpa using h))
  | cons z Y ih =>
    have hh : Line t (X ++ x :: y :: z :: Y) := by simpa using h
    have hh' : Line t (X ++ [x,y]) := Line.left (Y := z::Y) (by simpa using hh)
    rw [List.prod_cons]
    refine (right_cancel ?_).trans hh'.finish
    rw [hh'.finish, hh.right.tail.start]
    exact hh.right.survive

theorem Line.head_le (h : Line t (x :: X)) : norm x ≤ norm (x :: X).prod := by
  induction X generalizing x with
  | nil => simp
  | cons y X ih =>
    have hp := (h.red.two_mul_cancelLength_le h.first h.tail.first h.adj.rel).2
    have e := norm_mul_add_two_mul_cancelLength x (y :: X).prod
    rw [h.start] at e
    have := ih h.tail
    rw [List.prod_cons]
    omega

theorem Line.last_le (h : Line t (X ++ [x])) : norm x ≤ norm (X ++ [x]).prod := by
  induction X using List.reverseRec generalizing x with
  | nil => simp
  | append_singleton X y ih =>
    have hh : Line t (X ++ [y,x]) := by simpa using h
    have hp := (h.red.two_mul_cancelLength_le hh.right.first hh.right.tail.first
      hh.right.adj.rel).1
    have e := norm_mul_add_two_mul_cancelLength (X++[y]).prod x
    rw [hh.finish] at e
    have := ih h.left
    rw [List.prod_append (l₂ := [x]), List.prod_singleton]
    omega

theorem Line.joint (h : Line t (X ++ Y)) (a : X ≠ []) (b : Y ≠ []) :
    C X.prod Y.prod = C (X.getLast a) (Y.head b) ∧
    2 * C X.prod Y.prod ≤ norm X.prod ∧ 2 * C X.prod Y.prod ≤ norm Y.prod := by
  obtain ⟨x,Y,rfl⟩ := List.exists_cons_of_ne_nil b
  obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast a)
  generalize X.getLast a = y at hP
  subst X
  rw [h.cut, List.head_cons]
  have h' : Line t (P ++ y :: x :: Y) := by simpa using h
  have hp := h.red.two_mul_cancelLength_le h'.right.first h'.right.tail.first h'.right.adj.rel
  exact ⟨rfl, hp.1.trans h.left.last_le, hp.2.trans h.right.head_le⟩

theorem Line.extend (h : Line t (X ++ Y ++ Z)) (b : Y ≠ []) :
    C (X++Y).prod Z.prod = C Y.prod Z.prod ∧ C X.prod (Y++Z).prod = C X.prod Y.prod := by
  rw [List.append_assoc] at h
  rcases eq_or_ne X [] with rfl|a
  · simp [cancelLength_one_left]
  rcases eq_or_ne Z [] with rfl|c
  · simp [cancelLength_one_right]
  have h' : Line t (X ++ Y ++ Z) := by rwa [List.append_assoc]
  rw [(h'.joint (by simp [b]) c).1, (h.right.joint b c).1,
      (h.joint a (by simp [b])).1, (h'.left.joint a b).1,
      List.getLast_append_of_ne_nil _ b, List.head_append_of_ne_nil b]
  exact ⟨rfl,rfl⟩

def cyclic (w : F) := (reduceCyclically w.toWord).length

theorem cyclic_eq (w : F) : cyclic w + 2*C w w = norm w := by
  rw [add_comm, cancelLength_self]
  exact two_mul_length_conjugator_add_length_reduceCyclically _

theorem cyclic_conj (x y : F) : cyclic (x*y) = cyclic (y*x) :=
  length_reduceCyclically_toWord_eq_of_isConj (isConj_iff.mpr ⟨y,by group⟩)

theorem cyclic_le (w : F) : cyclic w ≤ norm w := by have := cyclic_eq w; omega

theorem girth_cyclic [H.Normal] (hw : x ∈ H) (hx : x ≠ 1) : girth H ≤ cyclic x := by
  let g := FreeGroup.mk (reduceCyclically.conjugator x.toWord)
  let v := FreeGroup.mk (reduceCyclically x.toWord)
  have he : g*v*g⁻¹ = x := (mk_conjugator_mul_mk_reduceCyclically _).trans mk_toWord
  have hv : v ∈ H := by
    have := Normal.conj_mem _ hw g⁻¹
    rwa [← he, inv_inv, mul_assoc g⁻¹, inv_mul_cancel_right, inv_mul_cancel_left] at this
  have hn : v ≠ 1 := by intro h; rw [h,mul_one,mul_inv_cancel] at he; exact hx he.symm
  exact (girth_le hv hn).trans norm_mk_le

def pref (x y : F) := List.commonPrefixLength x.toWord y.toWord

theorem bridge {x y z : F} {k : ℕ} (a : k ≤ pref x y) (b : k ≤ pref y z) :
    k ≤ pref x z := (le_min a b).trans (List.min_commonPrefixLength_le _ _ _)

theorem pref_symm (x y : F) : pref x y = pref y x := List.commonPrefixLength_comm _ _

theorem Line.keep (h : Line t (X ++ Y)) :
    norm X.prod ≤ 2 * pref (X++Y).prod X.prod ∧
    norm Y.prod ≤ 2 * pref (X++Y).prod⁻¹ Y.prod⁻¹ := by
  have e := norm_inv_mul_add_two_mul_commonPrefixLength X.prod (X.prod * Y.prod)
  rw [inv_mul_cancel_left, List.commonPrefixLength_comm] at e
  have f := two_mul_commonPrefixLength_mul_inv_rev_inv_add_norm X.prod Y.prod
  have d := norm_mul_add_two_mul_cancelLength X.prod Y.prod
  have h1 : 2 * cancelLength X.prod Y.prod ≤ norm X.prod ∧
      2 * cancelLength X.prod Y.prod ≤ norm Y.prod := by
    by_cases a : X = []
    · simp [a, cancelLength_one_left]
    by_cases b : Y = []
    · simp [b, cancelLength_one_right]
    exact (h.joint a b).2
  rw [List.prod_append]
  unfold pref
  omega

end Necklace

end ShortestWords
