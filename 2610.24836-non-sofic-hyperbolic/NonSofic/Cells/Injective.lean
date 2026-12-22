module
public import NonSofic.Cells.Loops
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane

/-! As in Tau Ceti's PresentationComplex.fundamentalGroupHom_injective, map to
the classifying space of the presented group. The chosen tree has two edges. -/
@[expose] public noncomputable section
namespace NonSofic.Diagram
open Set Topology

variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {D : Diagram}

theorem loop_repr {y : Y} (g : (FundamentalGroup Y y)ᵐᵒᵖ) :
    ∃ p : Path y y, loopClass p = g := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.unop.toPath
  exact ⟨p,congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) hp⟩

def label (f : C(X,Y)) {x z : X} {y : Y} (hx : f x = y) (hz : f z = y)
    (p : Path x z) : (FundamentalGroup Y y)ᵐᵒᵖ :=
  loopClass ((p.map f.continuous).cast hx.symm hz.symm)

theorem label_loop (f : C(X,Y)) {x : X} {y : Y} (hx : f x = y) (p : Path x x) :
    MonoidHom.op (FundamentalGroup.mapOfEq f hx) (loopClass p) = label f hx hx p := by
  apply MulOpposite.unop_injective
  change FundamentalGroup.mapOfEq f hx (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.map f.continuous).cast hx.symm hx.symm))
  rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.mk_cast,Path.Homotopic.Quotient.mk_map]

theorem label_trans (f : C(X,Y)) {x z u : X} {y : Y}
    (hx : f x = y) (hz : f z = y) (hu : f u = y) (p : Path x z) (q : Path z u) :
    label f hx hu (p.trans q) = label f hx hz p * label f hz hu q := by
  unfold label
  rw [loop_mul,Path.map_trans]
  rfl

theorem label_symm (f : C(X,Y)) {x z : X} {y : Y}
    (hx : f x = y) (hz : f z = y) (p : Path x z) :
    label f hz hx p.symm = (label f hx hz p)⁻¹ := by
  unfold label
  rw [loop_inv,← Path.map_symm]
  rfl

theorem label_eq (f : C(X,Y)) {x z : X} {y : Y}
    (hx : f x = y) (hz : f z = y) {p : Path x z} {q : Path y y}
    (h : ∀ t, f (p t) = q t) : label f hx hz p = loopClass q :=
  congrArg loopClass (Path.ext (funext h))

namespace Charts
variable (C : D.Charts X)

theorem realize (h : Function.Bijective C.assemble)
    {y : Y} (φ : D.GroupOf →* (FundamentalGroup Y y)ᵐᵒᵖ) :
    ∃ (f : C(X,Y)) (hv : f C.v = y),
      (MonoidHom.op (FundamentalGroup.mapOfEq f hv)).comp C.hom = φ := by
  choose p hp using fun e : D.Edge => loop_repr (φ (D.edge e))
  let a := fun e => p (.inl e)
  let l := fun e => p (.inr (.inl e))
  let b := fun e => p (.inr (.inr e))
  have tri (t : D.T) : ((l (D.l t)).trans (a (D.a t))).Homotopic (b (D.b t)) := by
    have e : loopClass ((l (D.l t)).trans (a (D.a t))) = loopClass (b (D.b t)) := by
      unfold l a b
      rw [← loop_mul,hp,hp,hp,← map_mul]
      exact congrArg φ (mul_inv_eq_one.mp (D.face_relation t))
    exact Path.Homotopic.Quotient.exact (congrArg (fun g => g.unop.toPath) e)
  choose F hl hb ha using fun t => fill (tri t)
  obtain ⟨f,ho,hv,hw,fa,fl,fb,_⟩ := C.glue h y y y a l b F hl hb ha
  have labA (e : D.A) := (label_eq f hv hw (fa e)).trans (hp _)
  have labL (e : D.L) := (label_eq f ho hv (fl e)).trans (hp _)
  have labB (e : D.R) := (label_eq f ho hw (fb e)).trans (hp _)
  have to₀ : label f hv ho C.toO = 1 := by rw [toO,label_symm,labL,D.tree.1,map_one,inv_one]
  have tw : label f hv hw C.toW = 1 := by
    rw [toW,label_trans f hv ho hw,to₀,labB,D.tree.2,map_one,one_mul]
  refine ⟨f,hv,PresentedGroup.ext fun e => ?_⟩
  change MonoidHom.op _ (C.hom (D.edge e)) = φ (D.edge e)
  rw [hom_edge,label_loop]
  rcases e with e|e|e
  · rw [based,label_trans f hv hw hv,label_symm,tw,inv_one,mul_one,labA]
  · rw [based,label_trans f hv ho hv,to₀,one_mul,labL]
  · rw [based,label_trans f hv hw hv,label_symm,tw,inv_one,mul_one,
      label_trans f hv ho hw,to₀,one_mul,labB]

theorem hom_injective (h : Function.Bijective C.assemble) : Function.Injective C.hom := by
  let e := (TauCeti.classifyingSpaceFundamentalGroupMulEquiv D.GroupOf).symm.trans (MulEquiv.inv' _)
  obtain ⟨f,hv,hf⟩ := C.realize h e.toMonoidHom
  apply Function.Injective.of_comp (f := MonoidHom.op (FundamentalGroup.mapOfEq f hv))
  rw [← MonoidHom.coe_comp,hf]
  exact e.injective

end Charts
end NonSofic.Diagram
