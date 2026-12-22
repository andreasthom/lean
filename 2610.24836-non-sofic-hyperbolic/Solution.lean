module
public import NonSofic

@[expose] public noncomputable section
namespace NonSofic

/-- Theorem A and Proposition 4.2, with a proper contractible CAT(-1) universal cover. -/
theorem theoremA (geo : TriangleGeometry) :
    ∃ D : Diagram, Realized D ∧ TorsionFree D.GroupOf ∧ Hyperbolic D.GroupOf ∧
      ¬ Sofic D.GroupOf := by
  exact ⟨complex,example_group geo⟩

/-- Corollary B. The group here need not be the group in Theorem A. -/
theorem corollaryB (geo : TriangleGeometry) (criterion : SoficQuotientsCriterion)
    (closure : SoficOfResiduallySofic) :
    ∃ (H : Type) (_ : Group H), Nontrivial H ∧ TorsionFree H ∧ Hyperbolic H ∧
      ¬ HasSoficQuotient H := by
  by_contra neg
  have every (H : Type) [Group H] (hne : Nontrivial H) (ht : TorsionFree H)
      (hh : Hyperbolic H) : HasSoficQuotient H := by
    by_contra hq
    exact neg ⟨H, inferInstance,hne,ht,hh,hq⟩
  obtain ⟨D,_,ht,hh,hns⟩ := theoremA geo
  exact hns (closure _ (criterion subgroups every _ ht hh))

/-- The observation after Theorem A. The final input is the residual
finiteness case in the proof of Elek–Szabó, Theorem 2. -/
theorem no_cubulation (cubeRF : CubulatedHyperbolicRF)
    (rf : ∀ (H : Type) [Group H], Group.ResiduallyFinite H → Sofic H)
    (H : Type) [Group H] (hh : Hyperbolic H) (hn : ¬ Sofic H) : ¬ Cubulated H := by
  exact fun hc => hn (rf H (cubeRF H hh hc))

end NonSofic
