/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Blocks

/-! # The two cyclic orders in Theorem 4.1 -/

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

variable {X Y Z : List F} {s z u v : Block} {P Q R : Parts}

theorem boundary (h : Cycle t (X ++ Y ++ Z))
    (hf : ∃ U, X = s.val ++ U) (hl : ∃ V, Z = V ++ z.val) :
    let d := C Z.prod X.prod
    2*d ≤ norm (value s) ∧ 2*d ≤ norm (value z) ∧
    d ≤ pref X.prod (value s) ∧ d ≤ pref Z.prod⁻¹ (value z)⁻¹ := by
  obtain ⟨U,rfl⟩ := hf
  obtain ⟨V,rfl⟩ := hl
  have hr : Line t (V ++ z.val ++ (s.val ++ U)) := by
    have hh := h.turn.line
    rw [← List.append_assoc] at hh
    exact hh.left
  have h₁ := (hr.extend z.property).1
  have hs : Line t (z.val ++ s.val ++ U) := by
    rw [List.append_assoc] at hr ⊢
    exact hr.right
  have h₂ := (hs.extend s.property).2
  have hh := (hs.left.joint z.property s.property).2
  rw [← h₂,← h₁] at hh
  exact ⟨hh.2,hh.1,h.line.left.left.preserve rfl hh.2,h.line.right.preserveEnd rfl hh.1⟩

theorem crossing [H.Normal] (hm : ∀ i, t i ∈ H)
    (h : Valid t (s::P ++ (v::Q ++ [u]) ++ (R++[z])))
    (best : Best (s::P ++ (v::Q ++ [u]) ++ (R++[z])))
    (hu : value u = (value s)⁻¹) (hv : value v = (value z)⁻¹) :
    3 * girth H ≤ cyclic (flat (s::P ++ (v::Q ++ [u]) ++ (R++[z]))).prod := by
  have hc := h.cyc
  rw [flat_append,flat_append,flat_append (P := R),flat_one] at hc ⊢
  have hl := best.longest
  rw [flat_append (P := R),flat_one] at hl
  refine split_bound hm hc (flat_ne (by simp)) (flat_ne (by simp)) (by simp [z.property]) hl ?_
  obtain ⟨a,b,c,e⟩ := boundary (s := s) (z := z) hc ⟨flat P,rfl⟩ ⟨flat R,rfl⟩
  have middle := hc.line.left.right
  have h₁ := middle.preserve (P := v.val) (Q := flat (Q++[u])) (by simp)
    (by rw [show v.val.prod = _ from hv,norm_inv_eq]; exact b)
      (d := C (flat R ++ z.val).prod (flat (s::P)).prod)
  have h₂ := middle.preserveEnd (P := flat (v::Q)) (Q := u.val) (by rw [flat_append,flat_one])
    (by rw [show u.val.prod = _ from hu,norm_inv_eq]; exact a)
      (d := C (flat R ++ z.val).prod (flat (s::P)).prod)
  rw [show u.val.prod = _ from hu,inv_inv] at h₂
  rw [show v.val.prod = _ from hv] at h₁
  have hr := (cancelLength_eq_commonPrefixLength (flat R ++ z.val).prod (flat (s::P)).prod).le
  exact Or.inl ⟨bridge (symmetry hr) (bridge e (symmetry h₁)),
    bridge (bridge h₂ (symmetry c)) (symmetry hr)⟩

theorem separated [H.Normal] (hm : ∀ i, t i ∈ H)
    (h : Valid t ((s::P ++ [u]) ++ Q ++ (v::R ++ [z])))
    (best : Best ((s::P ++ [u]) ++ Q ++ (v::R ++ [z]))) (hn : Q ≠ [])
    (hu : value u = (value s)⁻¹) (hv : value v = (value z)⁻¹) :
    3 * girth H ≤ cyclic (flat ((s::P ++ [u]) ++ Q ++ (v::R ++ [z]))).prod := by
  have hc := h.cyc
  rw [flat_append,flat_append] at hc ⊢
  refine split_bound hm hc (flat_ne (by simp)) (flat_ne hn) (flat_ne (by simp)) best.longest ?_
  obtain ⟨a,b,c,e⟩ := boundary (s := s) (z := z) hc ⟨flat (P++[u]),by simp⟩
    ⟨flat (v::R),by rw [flat_append,flat_one]⟩
  let d := C (flat (v::R ++ [z])).prod (flat (s::P ++ [u])).prod
  have h₁ := hc.line.right.preserve (d := d) (P := v.val) (Q := flat (R++[z])) (by simp)
    (by rw [show v.val.prod = _ from hv,norm_inv_eq]; exact b)
  have h₂ := hc.line.left.left.preserveEnd (d := d) (P := flat (s::P)) (Q := u.val)
    (by rw [flat_append,flat_one]) (by rw [show u.val.prod = _ from hu,norm_inv_eq]; exact a)
  rw [show u.val.prod = _ from hu,inv_inv] at h₂
  rw [show v.val.prod = _ from hv] at h₁
  exact Or.inr ⟨bridge c (symmetry h₂),bridge h₁ (symmetry e)⟩

theorem partition [H.Normal] (hm : ∀ i, t i ∈ H)
    (P : Parts) (h : Valid t P) : 3 * girth H ≤ cyclic (flat P).prod := by
  induction P using WellFounded.induction (measure (fun L : Parts => L.length)).wf with
  | h P ih =>
    obtain ⟨L,he,best⟩ := choose_best P
    have len := he.perm.length_eq
    obtain ⟨g,eq⟩ := h.rotate he
    rw [eq]
    obtain ⟨s,L,rfl⟩ := List.exists_cons_of_ne_nil g.ne
    rcases eq_or_ne L [] with rfl|a
    · have h₁ := g.bal (value s)
      have h₂ : value s ≠ 1 := by
        have h₃ := g.cyc.line
        rw [flat_one] at h₃
        exact h₃.nontrivial s.property
      simp [values,show value s ≠ (value s)⁻¹ from fun e =>
        h₂ (inv_eq_self.mp e.symm)] at h₁
    obtain ⟨M,hM⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast a)
    generalize L.getLast a = z at hM
    subst L
    change Valid t (s::M ++ [z]) at g
    obtain ⟨u,v,hu,hv,I,J,K,order⟩ := partners g
    rcases order with rfl|rfl
    · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        crossing (P := I) (Q := J) (R := K) hm (by simpa using g) (by simpa using best) hu hv
    · rcases eq_or_ne J [] with rfl|b
      · have gg : Valid t (s :: (I ++ u :: v :: K) ++ [z]) := by simpa using g
        obtain ⟨hg,eg⟩ := compress gg hu hv
        have hh := ih _ (show (join z s :: (I ++ join u v :: K)).length < P.length by
          simp at len ⊢; omega) hg
        rw [eg] at hh
        simpa using hh
      · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          separated (P := I) (Q := J) (R := K) hm (by simpa using g)
            (by simpa using best) b hu hv

end Necklace

end ShortestWords
