/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Partition

/-! # Reducing a single commutator-subgroup element to a finite Nielsen tuple -/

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

variable {w : F}

theorem finite_support (hw : w ∈ ⁅H,H⁆) :
    ∃ S : Finset F, (↑S : Set F) ⊆ H ∧ w ∈ ⁅closure (↑S : Set F),closure (↑S : Set F)⁆ := by
  change w ∈ closure {g | ∃ x ∈ H, ∃ y ∈ H, ⁅x,y⁆ = g} at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hw
    refine ⟨{x,y},?_,commutator_mem_commutator (subset_closure (by simp))
      (subset_closure (by simp))⟩
    intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> assumption
  | one => exact ⟨∅,by simp,one_mem _⟩
  | mul x y _ _ a b =>
    obtain ⟨S,hs,hx⟩ := a
    obtain ⟨T,ht,hy⟩ := b
    have e : closure (↑S : Set F) ≤ closure (↑(S ∪ T) : Set F) :=
      closure_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
    have f : closure (↑T : Set F) ≤ closure (↑(S ∪ T) : Set F) :=
      closure_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)
    exact ⟨S ∪ T, by rw [Finset.coe_union]; exact Set.union_subset hs ht,
      mul_mem (commutator_mono e e hx) (commutator_mono f f hy)⟩
  | inv _ _ a =>
    obtain ⟨S,hs,hx⟩ := a
    exact ⟨S,hs,inv_mem hx⟩

theorem finite_reduction (S : Finset F) :
    ∃ (ι : Type) (t : ι → F), IsNielsenReduced t ∧
      closure (Set.range t) = closure (↑S : Set F) := by
  let f : S → F := Subtype.val
  obtain ⟨g,steps,red⟩ := TauCeti.FreeGroup.exists_reflTransGen_nielsenStep_isNielsenReduced f
  obtain ⟨δ,_,he⟩ := TauCeti.FreeGroup.exists_mem_elementaryNielsenSubgroup_of_reflTransGen steps
  let t : {i // g i ≠ 1} → F := fun i => g i
  have e : closure (Set.range g) = closure (↑S : Set F) := by
    have hr : Set.range f = (↑S : Set F) := by ext x; simp [f]
    rw [← range_lift_eq_closure, ← he, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr δ.surjective, Subgroup.map_top, range_lift_eq_closure, hr]
  refine ⟨_,t,red,le_antisymm ?_ ?_⟩ <;> rw [← e]
  · exact closure_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)
  · apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : g i = 1
    · rw [h]; exact one_mem _
    · exact subset_closure ⟨⟨i,h⟩,rfl⟩

def Letters (t : ι → F) (L : List F) := ∀ x ∈ L, x ∈ signed t
def back (L : List F) := (L.map fun x => x⁻¹).reverse

variable {X Y : List F}

theorem Letters.append (a : Letters t X) (b : Letters t Y) : Letters t (X++Y) :=
  fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

theorem Letters.backwards (a : Letters t X) : Letters t (back X) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  rcases a _ hy with h|h
  · exact Or.inr (show y⁻¹⁻¹ ∈ Set.range t by rwa [inv_inv])
  · exact Or.inl h

theorem back_count (X : List F) (x : F) : (back X).count x = X.count x⁻¹ := by
  rw [back,List.count_reverse]
  simpa only [inv_inv] using List.count_map_of_injective X (fun x => x⁻¹) inv_injective x⁻¹

theorem spell (hw : w ∈ closure (Set.range t)) :
    ∃ L, Letters t L ∧ L.prod = w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x],fun y hy => by rw [List.mem_singleton.mp hy]; exact Or.inl hx,by simp⟩
  | one => exact ⟨[],by simp [Letters],rfl⟩
  | mul x y _ _ a b =>
    obtain ⟨U,hu,rfl⟩ := a
    obtain ⟨V,hv,rfl⟩ := b
    exact ⟨_,hu.append hv,List.prod_append⟩
  | inv x _ a =>
    obtain ⟨U,hu,rfl⟩ := a
    exact ⟨_,hu.backwards,(List.prod_inv_reverse U).symm⟩

theorem balanced_spell (hw : w ∈ ⁅closure (Set.range t),closure (Set.range t)⁆) :
    ∃ L, Letters t L ∧ Balanced L ∧ L.prod = w := by
  let K := closure (Set.range t)
  change w ∈ closure {g | ∃ x ∈ K, ∃ y ∈ K, ⁅x,y⁆ = g} at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hw
    obtain ⟨U,hu,rfl⟩ := spell hx
    obtain ⟨V,hv,rfl⟩ := spell hy
    refine ⟨_,((hu.append hv).append hu.backwards).append hv.backwards,?_,?_⟩
    · intro x
      simp only [List.count_append,back_count,inv_inv]
      omega
    · simp only [List.prod_append,commutatorElement_def,List.prod_inv_reverse,back]
  | one => exact ⟨[],by simp [Letters],by simp [Balanced],rfl⟩
  | mul x y _ _ a b =>
    obtain ⟨U,hu,h₁,rfl⟩ := a
    obtain ⟨V,hv,h₂,rfl⟩ := b
    exact ⟨_,hu.append hv,h₁.append h₂,List.prod_append⟩
  | inv x _ a =>
    obtain ⟨U,hu,h₁,rfl⟩ := a
    exact ⟨_,hu.backwards,fun x => by rw [back_count,back_count,h₁ x⁻¹],(List.prod_inv_reverse U).symm⟩

def single (x : F) : Block := ⟨[x],by simp⟩

theorem from_cycle [H.Normal] (hm : ∀ i, t i ∈ H) (h : Cycle t X) (b : Balanced X)
    (hn : X.prod ≠ 1) : 3 * girth H ≤ cyclic X.prod := by
  have he : flat (X.map single) = X := by simp [flat,List.flatMap_map,single]
  have hv : values (X.map single) = X := by simp [values,Function.comp_def,value,single]
  have hx : X ≠ [] := by rintro rfl; exact hn rfl
  have hp : Valid t (X.map single) := ⟨by simp [hx],he.symm ▸ h,by rw [hv]; exact b⟩
  simpa only [he] using partition hm _ hp

theorem reduce_balanced [H.Normal] (hm : ∀ i, t i ∈ H) (red : IsNielsenReduced t)
    (L : List F) (a : Letters t L) (b : Balanced L) (hn : L.prod ≠ 1) :
    3 * girth H ≤ cyclic L.prod := by
  induction L using WellFounded.induction (measure (fun L : List F => L.length)).wf with
  | h L ih =>
    by_cases hc : L.IsChain fun x y => x*y ≠ 1
    · have hL : L ≠ [] := by rintro rfl; exact hn rfl
      obtain ⟨x,T,rfl⟩ := List.exists_cons_of_ne_nil hL
      rcases eq_or_ne T [] with rfl|e
      · have hx : x ≠ 1 := by simpa using hn
        have := b x
        simp [show x ≠ x⁻¹ from fun h => hx (inv_eq_self.mp h.symm)] at this
      obtain ⟨U,hu⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast e)
      generalize T.getLast e = y at hu
      subst T
      by_cases hy : y*x = 1
      · have eq : y = x⁻¹ := eq_inv_of_mul_eq_one_left hy
        subst y
        have he : (x::(U++[x⁻¹])).prod = x*U.prod*x⁻¹ := by simp [mul_assoc]
        have hb : Balanced U := by
          intro z
          have h₁ := b z
          have h₂ := pair_count z x
          simp only [List.count_cons,List.count_append,List.count_nil] at h₁ h₂
          omega
        have hne : U.prod ≠ 1 := fun f => hn (by rw [he,f,mul_one,mul_inv_cancel])
        rw [he,cyclic_conj,inv_mul_cancel_left]
        exact ih U (show U.length < (x :: (U++[x⁻¹])).length by simp)
          (fun u h => a u (by simp [h])) hb hne
      · apply from_cycle hm _ b hn
        refine ⟨red,fun x h => a x ((List.mem_append.mp h).elim id id),hc.append hc ?_⟩
        change ∀ u ∈ (x::U ++ [y]).getLast?, ∀ v ∈ (x::(U++[y])).head?, u * v ≠ 1
        rw [List.getLast?_eq_some_getLast (by simp),List.getLast_concat]
        simpa using hy
    · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
      push Not at hc
      obtain ⟨x,y,P,Q,rfl,hxy⟩ := hc
      have eq : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
      subst y
      have he : (P ++ x :: x⁻¹ :: Q).prod = (P++Q).prod := by simp
      have hb : Balanced (P++Q) := by
        intro z
        have h₁ := b z
        have h₂ := pair_count z x
        simp only [List.count_cons,List.count_append,List.count_nil] at h₁ h₂ ⊢
        omega
      rw [he] at hn ⊢
      exact ih (P++Q) (show (P++Q).length < (P++x::x⁻¹::Q).length by simp)
        (fun u h => a u (by simp at h ⊢; tauto)) hb hn

theorem triple [H.Normal] (hw : w ∈ ⁅H,H⁆) (hn : w ≠ 1) : 3 * girth H ≤ cyclic w := by
  obtain ⟨S,hs,h⟩ := finite_support hw
  obtain ⟨ι,t,red,he⟩ := finite_reduction S
  rw [← he] at h
  have hm : ∀ i, t i ∈ H := fun i =>
    (show closure (Set.range t) ≤ H by rw [he]; exact (closure_le H).mpr hs)
      (subset_closure ⟨i,rfl⟩)
  obtain ⟨L,hl,hb,rfl⟩ := balanced_spell h
  exact reduce_balanced hm red L hl hb hn

end Necklace

end ShortestWords
