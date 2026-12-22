module
public import NonSofic.Cells.Fill

/-! The spanning tree gives a homomorphism in path order. -/
@[expose] public noncomputable section
namespace NonSofic.Diagram
open Set Topology Path.Homotopic.Quotient
open scoped unitInterval

def leftSide : Path (sideL 0) (sideL 1) :=
  ⟨⟨sideL,by unfold sideL; fun_prop⟩,rfl,rfl⟩

def rightSide : Path (sideL 0) (sideR 1) :=
  ⟨⟨sideR,by unfold sideR; fun_prop⟩,rfl,rfl⟩

def topSide : Path (sideL 1) (sideR 1) :=
  ⟨⟨sideA,by unfold sideA; fun_prop⟩,by apply Subtype.ext; simp [sideA,sideL],
    by apply Subtype.ext; simp [sideA,sideR]⟩

variable {D : Diagram} {X Y : Type} [MetricSpace X] [TopologicalSpace Y]

theorem path_triangle {o v w : Y} (l : Path o v) (a : Path v w) (b : Path o w)
    (F : C(triangle,Y)) (hl : ∀ t, F (sideL t) = l t)
    (ha : ∀ t, F (sideA t) = a t) (hb : ∀ t, F (sideR t) = b t) :
    (l.trans a).Homotopic b := by
  have ho : F (sideL 0) = o := (hl 0).trans l.source
  have hv : F (sideL 1) = v := (hl 1).trans l.target
  have hw : F (sideR 1) = w := (hb 1).trans b.target
  subst o v w
  have h := (SimplyConnectedSpace.paths_homotopic (leftSide.trans topSide) rightSide).map F
  rw [Path.map_trans,show leftSide.map F.continuous = l from Path.ext (funext hl),
    show topSide.map F.continuous = a from Path.ext (funext ha),
    show rightSide.map F.continuous = b from Path.ext (funext hb)] at h
  exact h

def loopClass {x : Y} (p : Path x x) : (FundamentalGroup Y x)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))

theorem loop_mul {x : Y} (p q : Path x x) :
    loopClass p * loopClass q = loopClass (p.trans q) := rfl

theorem loop_inv {x : Y} (p : Path x x) : (loopClass p)⁻¹ = loopClass p.symm := rfl

namespace Charts
variable (C : D.Charts X)

def toO : Path C.v C.o := (C.l D.cv).symm
def toW : Path C.v C.w := C.toO.trans (C.b D.cw)

def based : D.Edge → Path C.v C.v
  | .inl e => (C.a e).trans C.toW.symm
  | .inr (.inl e) => C.toO.trans (C.l e)
  | .inr (.inr e) => (C.toO.trans (C.b e)).trans C.toW.symm

theorem rel : ∀ r ∈ D.relations, FreeGroup.lift (fun e => loopClass (C.based e)) r = 1 := by
  rintro r (⟨f,rfl⟩|rfl|rfl)
  · simp only [boundary,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one,loop_mul]
    apply congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
    have h := Path.Homotopic.Quotient.eq.mpr (path_triangle (C.l (D.l f)) (C.a (D.a f))
      (C.b (D.b f)) ⟨_,continuousOn_iff_continuous_domRestrict.mp (C.cont f)⟩
      (C.left f) (C.top f) (C.right f))
    rw [based,based,based,mk_trans,mk_trans,mk_trans,mk_trans,mk_trans,← h,mk_trans]
    simp only [trans_assoc]
  · rw [FreeGroup.lift_apply_of]
    exact congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
      (symm_trans (Path.Homotopic.Quotient.mk (C.l D.cv)))
  · rw [FreeGroup.lift_apply_of]
    exact congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
      (trans_symm (Path.Homotopic.Quotient.mk C.toW))

def hom : D.GroupOf →* (FundamentalGroup X C.v)ᵐᵒᵖ :=
  PresentedGroup.toGroup C.rel

theorem hom_edge (e : D.Edge) : C.hom (D.edge e) = loopClass (C.based e) :=
  PresentedGroup.toGroup.of C.rel

theorem hom_pair (a b : D.A) :
    C.hom (D.mid a * (D.mid b)⁻¹) = PairLoop (C.a a) (C.a b) := by
  rw [mid,mid,map_mul,map_inv,hom_edge,hom_edge,loop_inv,loop_mul]
  apply congrArg (fun p => MulOpposite.op (FundamentalGroup.fromPath p))
  simp only [based,Path.trans_symm,Path.symm_symm,mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk C.toW).symm,symm_trans,refl_trans]

end Charts
end NonSofic.Diagram
