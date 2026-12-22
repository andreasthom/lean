module
public import NonSofic.TriangleGeometry
public import NonSofic.PaperLib.GroupTheory.Sofic.Permanence

@[expose] public noncomputable section
namespace NonSofic

/-- A nontrivial sofic image, with surjectivity explicit. -/
def HasSoficQuotient (H : Type) [Group H] :=
  ∃ (Q : Type) (_ : Group Q) (f : H →* Q), Function.Surjective f ∧ Nontrivial Q ∧ Sofic Q

def ResiduallySofic (H : Type) [Group H] :=
  ∀ x : H, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (f : H →* Q),
    Function.Surjective f ∧ Sofic Q ∧ f x ≠ 1

def SubgroupsSofic :=
  ∀ {H Q : Type} [Group H] [Group Q] (f : H →* Q), Function.Injective f → Sofic Q → Sofic H

/-- Kapovich–Wise, J. Algebra 223 (2000), Theorem 3.4, torsion-free case. -/
def SoficQuotientsCriterion :=
  SubgroupsSofic →
  (∀ (H : Type) [Group H], Nontrivial H → TorsionFree H → Hyperbolic H → HasSoficQuotient H) →
  ∀ (H : Type) [Group H], TorsionFree H → Hyperbolic H → ResiduallySofic H

/-- PaperLib requests multiplicativity on all pairs from F. For the reverse
direction enlarge F to include 1 and every product of two elements of F. -/
theorem sofic_iff (G : Type) [Group G] : Sofic G ↔ Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  constructor
  · intro h F ε hε
    let T := insert (1 : G) (F ∪ Finset.image₂ (· * ·) F F)
    have mem {a : G} (ha : a ∈ F) : a ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
    obtain ⟨n,hn,φ,h1,hm,hf⟩ := h T (Finset.mem_insert_self _ _) ε hε
    refine ⟨n,φ,(Group.isSoficApprox_iff_normHammingDist _ _ _).mpr ⟨hn,h1,?_,?_⟩⟩
    · intro a ha b hb
      have hab : a*b ∈ T := Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image₂.mpr ⟨a,ha,b,hb,rfl⟩))
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
      exact hm _ (mem ha) _ (mem hb) hab
    · intro a ha hne
      rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hn]
      exact hf a (mem ha) hne
  · intro h F _ ε hε
    obtain ⟨n,φ,hφ⟩ := h F hε
    obtain ⟨hn,h1,hm,hf⟩ := (Group.isSoficApprox_iff_normHammingDist _ _ _).mp hφ
    refine ⟨n,hn,φ,h1,?_,?_⟩
    · intro a ha b hb _
      have h := hm a ha b hb
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin] at h
      exact h
    · intro a ha hne
      have h := hf a ha hne
      rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hn] at h
      exact h

theorem sofic_of_residually_sofic (H : Type) [Group H] (h : ResiduallySofic H) : Sofic H := by
  apply (sofic_iff H).mpr
  apply Group.isSofic_of_forall_ne_one_exists_monoidHom.{0,0}
  intro g hg
  obtain ⟨Q,inst,f,_,hs,hne⟩ := h g hg
  exact ⟨Q,inst,(sofic_iff Q).mp hs,f,hne⟩

theorem sofic_of_residually_finite (H : Type) [Group H] (h : Group.ResiduallyFinite H) :
    Sofic H :=
  (sofic_iff H).mpr (Group.isSofic_of_residuallyFinite H)


theorem subgroups : SubgroupsSofic := by
  classical
  intro H Q _ _ f hf h F hF ε hε
  obtain ⟨m,hm,φ,h1,hp,hq⟩ := h (F.image f)
    (Finset.mem_image.mpr ⟨1,hF,map_one f⟩) ε hε
  refine ⟨m,hm,φ ∘ f, by simpa using h1,?_,?_⟩
  · intro a ha b hb hab
    have hh := Finset.mem_image_of_mem f hab
    rw [map_mul] at hh
    simpa only [Function.comp_apply,map_mul] using
      hp _ (Finset.mem_image_of_mem f ha) _ (Finset.mem_image_of_mem f hb) hh
  · intro a ha hne
    exact hq _ (Finset.mem_image_of_mem f ha) (fun he => hne (hf (he.trans (map_one f).symm)))

end NonSofic
