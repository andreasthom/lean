module
public import NonSofic.Cells.Loops

/-! If all edge generators fix a sheet, the lifts of the tree and then of
all edges and triangles glue to a section of the covering. -/
@[expose] public noncomputable section
namespace NonSofic.Diagram
open Set Topology
open scoped unitInterval

variable {X E : Type} [MetricSpace X] [TopologicalSpace E] {p : E → X} {D : Diagram}

theorem lift_edge (cov : IsCoveringMap p) {x y : X} (γ : Path x y)
    (u : p ⁻¹' {x}) (v : p ⁻¹' {y}) (h : cov.monodromy (.mk γ) u = v) :
    ∃ γ' : Path u.val v.val, ∀ t, p (γ' t) = γ t := by
  let e := γ.source.trans u.property.symm
  exact ⟨⟨cov.liftPath γ.toContinuousMap u.val e,cov.liftPath_zero γ.toContinuousMap u.val e,
    congrArg Subtype.val h⟩,congrFun (cov.liftPath_lifts γ.toContinuousMap u.val e)⟩

theorem lift_face (cov : IsCoveringMap p) {o v w : E}
    (l : Path o v) (a : Path v w) (b : Path o w) (F : C(triangle,X))
    (hl : ∀ t, F (sideL t) = p (l t)) (ha : ∀ t, F (sideA t) = p (a t))
    (hb : ∀ t, F (sideR t) = p (b t)) :
    ∃ F' : C(triangle,E), (∀ t, F' (sideL t) = l t) ∧ (∀ t, F' (sideR t) = b t) ∧
      (∀ t, F' (sideA t) = a t) ∧ ∀ z, p (F' z) = F z := by
  obtain ⟨F',⟨h₀,hF⟩,_⟩ := cov.existsUnique_continuousMap_lifts F (sideL 0) o
    (by rw [hl,Path.source])
  have eq {x y : E} (s : I → triangle) (hs : Continuous s) (γ : Path x y)
      (h : ∀ t, F (s t) = p (γ t)) (e : F' (s 0) = x) : ∀ t, F' (s t) = γ t :=
    congrFun (cov.eq_of_comp_eq (F'.continuous.comp hs) γ.continuous
      (funext fun t => (congrFun hF (s t)).trans (h t)) 0 (e.trans γ.source.symm))
  have el := eq sideL leftSide.continuous l hl h₀
  refine ⟨F',el,eq sideR rightSide.continuous b hb h₀,eq sideA topSide.continuous a ha ?_,congrFun hF⟩
  rw [show sideA 0 = sideL 1 from topSide.source,el,Path.target]

namespace Charts
variable (C : D.Charts X)

theorem section_of_fixed (h : Function.Bijective C.assemble) (cov : IsCoveringMap p)
    (v : p ⁻¹' {C.v}) (fix : ∀ e, cov.monodromy (.mk (C.based e)) v = v) :
    ∃ s : C(X,E), s C.v = v.val ∧ ∀ x, p (s x) = x := by
  let o := cov.monodromy (.mk C.toO) v
  let w := cov.monodromy (.mk C.toW) v
  have back : cov.monodromy (.mk C.toW.symm) w = v := by
    unfold w
    rw [← cov.monodromy_trans_apply,Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm,cov.monodromy_refl]
    rfl
  have la (e : D.A) : cov.monodromy (.mk (C.a e)) v = w := by
    apply (cov.monodromy_bijective (.mk C.toW.symm)).1
    rw [back,← cov.monodromy_trans_apply]
    exact fix (.inl e)
  have ll (e : D.L) : cov.monodromy (.mk (C.l e)) o = v := by
    unfold o
    rw [← cov.monodromy_trans_apply]
    exact fix (.inr (.inl e))
  have lb (e : D.R) : cov.monodromy (.mk (C.b e)) o = w := by
    apply (cov.monodromy_bijective (.mk C.toW.symm)).1
    unfold o
    rw [back,← cov.monodromy_trans_apply,← cov.monodromy_trans_apply,
      ← Path.Homotopic.Quotient.trans_assoc]
    exact fix (.inr (.inr e))
  choose a ha using fun e => lift_edge cov (C.a e) v w (la e)
  choose l hl using fun e => lift_edge cov (C.l e) o v (ll e)
  choose b hb using fun e => lift_edge cov (C.b e) o w (lb e)
  choose F fl fb fa fp using fun t => lift_face cov (l (D.l t)) (a (D.a t)) (b (D.b t))
    ⟨_,continuousOn_iff_continuous_domRestrict.mp (C.cont t)⟩
    (fun u => (C.left t u).trans (hl _ u).symm)
    (fun u => (C.top t u).trans (ha _ u).symm)
    (fun u => (C.right t u).trans (hb _ u).symm)
  obtain ⟨s,so,sv,sw,sa,sl,sb,sf⟩ := C.glue h o.val v.val w.val a l b F fl fb fa
  refine ⟨s,sv,fun x => ?_⟩
  obtain ⟨i,rfl⟩ := C.closed_surj h.2 x
  rcases i with i|⟨e,t⟩|⟨e,t⟩|⟨e,t⟩|⟨f,z⟩
  · fin_cases i
    · exact (congrArg p so).trans o.property
    · exact (congrArg p sv).trans v.property
    · exact (congrArg p sw).trans w.property
  · exact (congrArg p (sa e t)).trans (ha e t)
  · exact (congrArg p (sl e t)).trans (hl e t)
  · exact (congrArg p (sb e t)).trans (hb e t)
  · exact (congrArg p (sf f z)).trans (fp f z)
end Charts
end NonSofic.Diagram
