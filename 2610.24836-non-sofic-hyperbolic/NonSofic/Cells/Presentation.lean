module
public import NonSofic.Cells.Injective
public import NonSofic.Cells.Section
public import NonSofic.Metric.Lift
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup
public import TauCeti.AlgebraicTopology.UniversalCover.SemilocallySimplyConnected
public import TauCeti.Topology.Homotopy.Monodromy.Basic

/-! Identification of the fundamental group, based at V, in path order. -/
@[expose] public noncomputable section
namespace NonSofic.Diagram
open Set Topology TauCeti.UniversalCover

variable {X E : Type} [MetricSpace X] [TopologicalSpace E] {D : Diagram}

theorem surjective_of_section (p : C(E,X)) (s : C(X,E)) {e : E} {x : X}
    (hp : p e = x) (hs : s x = e) (h : ∀ t, p (s t) = t) :
    Function.Surjective (FundamentalGroup.mapOfEq p hp) := by
  intro g
  refine ⟨FundamentalGroup.mapOfEq s hs g,?_⟩
  rw [FundamentalGroup.mapOfEq_comp]
  have hid : p.comp s = ContinuousMap.id X := ContinuousMap.ext h
  generalize_proofs he
  revert he
  rw [hid]
  exact fun h => FundamentalGroup.mapOfEq_id h g

namespace Charts
variable (C : D.Charts X)

theorem hom_surjective [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
    (h : Function.Bijective C.assemble) : Function.Surjective C.hom := by
  let H := C.hom.range.unop
  let p : C(SubgroupQuotient C.v H,X) :=
    ⟨subgroupQuotientProj C.v H,continuous_subgroupQuotientProj C.v H⟩
  have cov : IsCoveringMap p := isCoveringMap_subgroupQuotientProj C.v H
  let v : p ⁻¹' {C.v} := ⟨SubgroupQuotient.basepoint C.v H,subgroupQuotientProj_basepoint C.v H⟩
  have hr : (FundamentalGroup.mapOfEq p (show p v.val = C.v from v.property)).range = H :=
    range_mapOfEq_subgroupQuotientProj C.v H
  have fix (e : D.Edge) : cov.monodromy (.mk (C.based e)) v = v := by
    apply (cov.monodromy_eq_self_iff_mem_range v (loopClass (C.based e)).unop).mpr
    change (loopClass (C.based e)).unop ∈ (FundamentalGroup.mapOfEq p
      (show p v.val = C.v from v.property)).range
    rw [hr]
    exact ⟨D.edge e,C.hom_edge e⟩
  obtain ⟨s,hv,hs⟩ := C.section_of_fixed h cov v fix
  have top : H = ⊤ := hr.symm.trans (MonoidHom.range_eq_top.mpr
    (surjective_of_section p s v.property hv hs))
  intro g
  change g.unop ∈ H
  rw [top]
  exact Subgroup.mem_top _

theorem presentation [CompactSpace X] [PathConnectedSpace X]
    (h : Function.Bijective C.assemble) (hl : LocalCAT X) : C.Presentation := by
  obtain ⟨B,_,_⟩ := covering_development C.v hl (MulEquiv.refl _)
  have : TauCeti.IsLengthSpace B.Y := TauCeti.isLengthSpace_iff_exists_isApproxMidpoint.mpr (by
    intro x y ε he
    obtain ⟨m,hm⟩ := B.length x y ε he
    exact ⟨m,Metric.isApproxMidpoint_iff.mpr hm⟩)
  obtain ⟨hloc,hsemi⟩ :=
    (TauCeti.locallyPathConnectedSpace_and_semilocallySimplyConnectedSpace_iff_exists_universalCover X).mpr
      ⟨B.Y,_,TauCeti.IsLengthSpace.locallyPathConnectedSpace,B.p,B.cov,B.simple⟩
  exact ⟨MulEquiv.ofBijective C.hom ⟨C.hom_injective h,C.hom_surjective h⟩, C.hom_pair⟩

end Charts
end NonSofic.Diagram
