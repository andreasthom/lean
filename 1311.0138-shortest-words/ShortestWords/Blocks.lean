/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Three

/-! # Balanced cyclic partitions for the proof of Theorem 4.1 -/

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

def Balanced (L : List F) := ∀ x : F, L.count x = L.count x⁻¹

theorem pair_count (x a : F) :
    [a,a⁻¹].count x = [a,a⁻¹].count x⁻¹ := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq, inv_inv, inv_eq_iff_eq_inv]
  omega

theorem Balanced.append {X Y : List F} (a : Balanced X) (b : Balanced Y) : Balanced (X++Y) :=
  fun x => by rw [List.count_append,List.count_append,a x,b x]

abbrev Block := {l : List F // l ≠ []}
abbrev Parts := List Block
def flat (P : Parts) := P.flatMap Subtype.val
def value (x : Block) := x.val.prod
def values (P : Parts) := P.map value

@[simp] theorem flat_append (P Q : Parts) : flat (P++Q) = flat P ++ flat Q := List.flatMap_append
@[simp] theorem flat_cons (x : Block) (P : Parts) : flat (x::P) = x.val ++ flat P := rfl
@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_one (x : Block) : flat [x] = x.val := by simp

theorem flat_ne {P : Parts} (a : P ≠ []) : flat P ≠ [] := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil P a
  exact fun h => x.property (List.flatMap_eq_nil_iff.mp h x hx)

def Best (P : Parts) := ∀ Q : Parts, P.IsRotated Q → norm (flat Q).prod ≤ norm (flat P).prod

theorem choose_best (P : Parts) : ∃ Q, P.IsRotated Q ∧ Best Q := by
  classical
  let s := ((List.range (P.length+1)).map P.rotate).toFinset
  have he (Q : Parts) : Q ∈ s ↔ P.IsRotated Q := by simp [s,List.isRotated_iff_mem_map_range]
  obtain ⟨Q,hq,hm⟩ := s.exists_max_image (fun R => norm (flat R).prod)
    ⟨P,(he P).mpr (.refl _)⟩
  exact ⟨Q,(he Q).mp hq,fun R hr => hm R ((he R).mpr (((he Q).mp hq).trans hr))⟩

theorem Best.longest {P Q R : Parts} (h : Best (P++Q++R)) :
    Longest (flat P) (flat Q) (flat R) := by
  have a : (P++Q++R).IsRotated (Q++R++P) := by rw [List.append_assoc P]; exact List.isRotated_append
  have b : (P++Q++R).IsRotated (R++P++Q) := by rw [List.append_assoc R]; exact List.isRotated_append
  simpa only [flat_append,Longest] using And.intro (h _ a) (h _ b)

structure Valid (t : ι → F) (P : Parts) : Prop where
  ne : P ≠ []
  cyc : Cycle t (flat P)
  bal : Balanced (values P)

theorem Valid.rotate {P Q : Parts} (h : Valid t P) (e : P.IsRotated Q) :
    Valid t Q ∧ cyclic (flat P).prod = cyclic (flat Q).prod := by
  have ne : Q ≠ [] := fun hq => h.ne (List.isRotated_nil_iff.mp (hq ▸ e))
  have bal : Balanced (values Q) := fun x => by
    have pe : (values P).Perm (values Q) := (e.map value).perm
    rw [← pe.count_eq, ← pe.count_eq, h.bal x]
  obtain ⟨n,hn,eq⟩ := List.isRotated_iff_mod.mp e
  rw [List.rotate_eq_drop_append_take hn] at eq
  subst Q
  have hp := h.cyc
  rw [← List.take_append_drop n P, flat_append] at hp
  refine ⟨⟨ne,by rw [flat_append]; exact hp.turn,bal⟩,?_⟩
  have he : flat P = flat (P.take n) ++ flat (P.drop n) := by rw [← flat_append,List.take_append_drop]
  rw [he,flat_append,List.prod_append,List.prod_append,cyclic_conj]

variable {s z u v : Block} {P Q R : Parts}

theorem Line.nontrivial {X : List F} (h : Line t X) (a : X ≠ []) : X.prod ≠ 1 :=
  fun e => a (List.length_eq_zero_iff.mp
    (Nat.eq_zero_of_le_zero ((h.red.length_le_norm_prod h.mem h.adj).trans_eq (norm_eq_zero.mpr e))))

theorem Valid.ends (h : Valid t (s::P ++ [z])) :
    value s ≠ 1 ∧ value z ≠ 1 ∧ value z * value s ≠ 1 := by
  have e := h.cyc
  simp only [flat_append,flat_cons,flat_nil,List.append_nil] at e
  have q : Line t (z.val ++ s.val ++ flat P) := by rw [List.append_assoc]; exact e.turn.line
  exact ⟨e.line.left.left.nontrivial s.property,e.line.right.nontrivial z.property,
    by rw [value,value,← List.prod_append]; exact q.left.nontrivial (by simp [s.property])⟩

/-- Two distinct positions, even if the outer blocks have the same value. -/
theorem partners (h : Valid t (s::P ++ [z])) :
    ∃ u v : Block, value u = (value s)⁻¹ ∧ value v = (value z)⁻¹ ∧
      ∃ I J K : Parts, P = I ++ v :: J ++ u :: K ∨ P = I ++ u :: J ++ v :: K := by
  obtain ⟨a,b,c⟩ := h.ends
  have sa : value s ≠ (value s)⁻¹ := fun e => a (inv_eq_self.mp e.symm)
  have zb : value z ≠ (value z)⁻¹ := fun e => b (inv_eq_self.mp e.symm)
  have za : value z ≠ (value s)⁻¹ := fun e => c (by rw [e, inv_mul_cancel])
  have sb : value s ≠ (value z)⁻¹ := fun e => c (by rw [e, mul_inv_cancel])
  have hs := h.bal (value s)
  have hz := h.bal (value z)
  simp only [values,List.map_append,List.map_cons,List.map_nil,List.count_append,
    List.count_cons,List.count_nil,beq_iff_eq,sa,zb,za,sb,ite_true,ite_false] at hs hz
  have h₁ : 0 < (P.map value).count (value s)⁻¹ := by omega
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp (List.count_pos_iff.mp h₁)
  obtain ⟨I,J,rfl⟩ := List.append_of_mem hu
  simp only [List.map_append,List.map_cons,List.count_append,List.count_cons,beq_iff_eq,eu,inv_inj] at hz
  have h₂ : 0 < ((I++J).map value).count (value z)⁻¹ := by
    rw [List.map_append,List.count_append]
    omega
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp (List.count_pos_iff.mp h₂)
  refine ⟨u,v,eu,ev,?_⟩
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨A,B,rfl⟩ := List.append_of_mem h
    exact ⟨A,B,J,Or.inl rfl⟩
  · obtain ⟨A,B,rfl⟩ := List.append_of_mem h
    exact ⟨I,A,B,Or.inr (by simp)⟩

def join (s z : Block) : Block := ⟨s.val++z.val,by simp [s.property]⟩

/-- When the two inverse junctions are adjacent pairs, combine each pair.
The underlying Nielsen word is unchanged up to rotation. -/
theorem compress (h : Valid t (s :: (P ++ u :: v :: R) ++ [z]))
    (hu : value u = (value s)⁻¹) (hv : value v = (value z)⁻¹) :
    Valid t (join z s :: (P ++ join u v :: R)) ∧
    cyclic (flat (join z s :: (P ++ join u v :: R))).prod =
      cyclic (flat (s :: (P ++ u :: v :: R) ++ [z])).prod := by
  have e := h.cyc
  rw [flat_append] at e
  have he : flat (join z s :: (P ++ join u v :: R)) =
      flat [z] ++ flat (s :: (P ++ u :: v :: R)) := by simp [join,List.append_assoc]
  refine ⟨⟨by simp, by rw [he]; exact e.turn, ?_⟩, ?_⟩
  · have eq : value (join u v) = (value (join z s))⁻¹ := by
      change (u.val++v.val).prod = (z.val++s.val).prod⁻¹
      rw [List.prod_append,List.prod_append,mul_inv_rev]
      exact congrArg₂ (· * ·) hu hv
    intro x
    have hx := h.bal x
    have e₁ := pair_count x (value s)
    have e₂ := pair_count x (value z)
    have e₃ := pair_count x (value (join z s))
    simp only [values,List.map_append,List.map_cons,List.map_nil,List.count_append,List.count_cons,
      List.count_nil,hu,hv,eq] at hx e₁ e₂ e₃ ⊢
    omega
  · rw [he,flat_append,List.prod_append,List.prod_append,cyclic_conj]

end Necklace

end ShortestWords
