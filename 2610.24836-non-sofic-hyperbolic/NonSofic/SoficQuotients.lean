module
public import NonSofic.TriangleGeometry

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

/-- Elek–Szabó, On sofic groups, Theorem 1(a), restricted to subgroups of
products obtained from the diagonal map into separating quotients. -/
def SoficOfResiduallySofic :=
  ∀ (H : Type) [Group H], ResiduallySofic H → Sofic H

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
