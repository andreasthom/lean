module
public import NonSofic.TriangleGeometry

/-! Compactness, connectivity and gluing of maps on the closed cells. -/
@[expose] public noncomputable section
namespace NonSofic.Diagram
open Set Topology

def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

theorem convex_triangle : Convex ℝ triangle := by
  rintro x ⟨hx,hy,hxy⟩ y ⟨ha,hb,hab⟩ u v hu hv h
  simp only [triangle,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨by positivity,by positivity,by nlinarith⟩

instance : CompactSpace triangle := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := ((0,0) : ℝ × ℝ)) (b := (1,1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
    exact ⟨⟨hx,hy⟩,show x ≤ (1:ℝ) ∧ y ≤ 1 from ⟨by linarith,by linarith⟩⟩

def sideL (t : unitInterval) : triangle := ⟨(t.val,0),t.property.1,le_rfl,by simpa using t.property.2⟩
def sideR (t : unitInterval) : triangle := ⟨(0,t.val),le_rfl,t.property.1,by simpa using t.property.2⟩
def sideA (t : unitInterval) : triangle :=
  ⟨(1-t.val,t.val),sub_nonneg.mpr t.property.2,t.property.1,by simp⟩

instance : ContractibleSpace triangle := convex_triangle.contractibleSpace ⟨_,(sideL 0).property⟩
instance : LocallyPathConnectedSpace triangle := convex_triangle.locallyPathConnectedSpace _

variable {D : Diagram} {X Y : Type} [MetricSpace X] [TopologicalSpace Y]
namespace Charts
variable (C : D.Charts X)

abbrev ClosedCells (D : Diagram) :=
  Fin 3 ⊕ (Σ _ : D.A, unitInterval) ⊕ (Σ _ : D.L, unitInterval) ⊕ (Σ _ : D.R, unitInterval) ⊕ (Σ _ : D.T, triangle)

def closedMap : ClosedCells D → X :=
  Sum.elim ![C.o,C.v,C.w] (Sum.elim (fun p => C.a p.1 p.2)
    (Sum.elim (fun p => C.l p.1 p.2)
      (Sum.elim (fun p => C.b p.1 p.2) (fun p => C.face p.1 p.2.val))))

theorem closed_surj (h : Function.Surjective C.assemble) : Function.Surjective C.closedMap := by
  intro x
  obtain ⟨i,rfl⟩ := h x
  rcases i with i|⟨e,t⟩|⟨f,p,hx,hy,hp⟩
  · exact ⟨.inl i,rfl⟩
  · rcases e with e|e|e
    · exact ⟨.inr (.inl ⟨e,t.val⟩),rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨e,t.val⟩)),rfl⟩
    · exact ⟨.inr (.inr (.inr (.inl ⟨e,t.val⟩))),rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr ⟨f,⟨p,hx.le,hy.le,hp.le⟩⟩))),rfl⟩

theorem quotient (h : Function.Surjective C.assemble) : IsQuotientMap C.closedMap := by
  have hc : Continuous C.closedMap := by
    refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
      continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun e => (C.a e).continuous),
      continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun e => (C.l e).continuous),
      continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun e => (C.b e).continuous),
      continuous_sigma_iff.mpr (fun f => continuousOn_iff_continuous_domRestrict.mp (C.cont f))⟩⟩⟩⟩
  exact hc.isClosedMap.isQuotientMap hc (C.closed_surj h)

theorem compact (h : Function.Surjective C.assemble) : CompactSpace X :=
  (C.closed_surj h).compactSpace (C.quotient h).continuous

theorem connected (h : Function.Surjective C.assemble) : PathConnectedSpace X := by
  have join (x : X) : Joined C.o x := by
    have jv : Joined C.o C.v := ⟨C.l D.cv⟩
    have jw : Joined C.o C.w := ⟨C.b D.cw⟩
    have edge {a b : X} (p : Path a b) (t : unitInterval) : Joined a (p t) := by
      have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc 0 (1:ℝ)).isPathConnected ⟨0,left_mem_Icc.mpr zero_le_one⟩)
      simpa using (PathConnectedSpace.joined 0 t).map p.continuous
    obtain ⟨i,rfl⟩ := C.closed_surj h x
    rcases i with i|⟨e,t⟩|⟨e,t⟩|⟨e,t⟩|⟨f,p⟩
    · fin_cases i
      · exact Joined.refl _
      · exact jv
      · exact jw
    · exact jv.trans (edge (C.a e) t)
    · exact edge (C.l e) t
    · exact edge (C.b e) t
    · have h₀ : C.face f (sideL 0).val = C.o := (C.left f 0).trans (Path.source _)
      have j := (PathConnectedSpace.joined (sideL 0) p).map (continuousOn_iff_continuous_domRestrict.mp (C.cont f))
      change Joined (C.face f (sideL 0).val) (C.face f p.val) at j
      rw [h₀] at j
      exact j
  exact ⟨⟨C.o⟩, fun x y => (join x).symm.trans (join y)⟩
end Charts
namespace Charts

/-- Descend maps from closed cells by checking the three boundary restrictions. -/
theorem glue (C : D.Charts X) (h : Function.Bijective C.assemble)
    (o v w : Y) (a : D.A → Path v w) (l : D.L → Path o v) (b : D.R → Path o w)
    (F : D.T → C(triangle,Y))
    (hl : ∀ f t, F f (sideL t) = l (D.l f) t)
    (hb : ∀ f t, F f (sideR t) = b (D.b f) t)
    (ha : ∀ f t, F f (sideA t) = a (D.a f) t) :
    ∃ g : C(X,Y), g C.o = o ∧ g C.v = v ∧ g C.w = w ∧
      (∀ e t, g (C.a e t) = a e t) ∧ (∀ e t, g (C.l e t) = l e t) ∧
      (∀ e t, g (C.b e t) = b e t) ∧ (∀ f (p : triangle), g (C.face f p.val) = F f p) := by
  let val : D.Cells → Y
    | .inl i => ![o,v,w] i
    | .inr (.inl (.inl e,t)) => a e t.val
    | .inr (.inl (.inr (.inl e),t)) => l e t.val
    | .inr (.inl (.inr (.inr e),t)) => b e t.val
    | .inr (.inr (f,p)) => F f ⟨p.val,p.property.1.le,p.property.2.1.le,p.property.2.2.le⟩
  let g := val ∘ (Equiv.ofBijective C.assemble h).symm
  have eq (i : D.Cells) : g (C.assemble i) = val i :=
    congrArg val ((Equiv.ofBijective C.assemble h).symm_apply_apply i)
  have ho : g C.o = o := eq (.inl 0)
  have hv : g C.v = v := eq (.inl 1)
  have hw : g C.w = w := eq (.inl 2)
  have edge {x y : X} {s z : Y} (p : Path x y) (q : Path s z)
      (hx : g x = s) (hy : g y = z) (hi : ∀ t : openEdge, g (p t.val) = q t.val)
      (t : unitInterval) : g (p t) = q t := by
    rcases t.property.1.eq_or_lt with e|e
    · have he : t = 0 := Subtype.ext e.symm
      simpa [he] using hx
    rcases t.property.2.eq_or_lt with d|d
    · have he : t = 1 := Subtype.ext d
      simpa [he] using hy
    exact hi ⟨t,e,d⟩
  have ga (e : D.A) := edge (C.a e) (a e) hv hw (fun t => eq (.inr (.inl (.inl e,t))))
  have gl (e : D.L) := edge (C.l e) (l e) ho hv (fun t => eq (.inr (.inl (.inr (.inl e),t))))
  have gb (e : D.R) := edge (C.b e) (b e) ho hw (fun t => eq (.inr (.inl (.inr (.inr e),t))))
  have gf (f : D.T) (p : triangle) : g (C.face f p.val) = F f p := by
    rcases p with ⟨⟨x,y⟩,hx,hy,hxy⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change x+y ≤ 1 at hxy
    rcases hx.eq_or_lt with e|e
    · subst x
      let t : unitInterval := ⟨y,hy,by linarith⟩
      exact (congrArg g (C.right f t)).trans ((gb _ t).trans (hb f t).symm)
    rcases hy.eq_or_lt with d|d
    · subst y
      let t : unitInterval := ⟨x,hx,by linarith⟩
      exact (congrArg g (C.left f t)).trans ((gl _ t).trans (hl f t).symm)
    rcases hxy.eq_or_lt with k|k
    · have ex : x = 1-y := by linarith
      subst x
      let t : unitInterval := ⟨y,hy,by linarith⟩
      exact (congrArg g (C.top f t)).trans ((ga _ t).trans (ha f t).symm)
    exact eq (.inr (.inr (f,⟨(x,y),e,d,k⟩)))
  refine ⟨⟨g,(C.quotient h.2).continuous_iff.mpr ?_⟩,ho,hv,hw,ga,gl,gb,gf⟩
  refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
    continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun e => ?_),
    continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun e => ?_),
    continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun e => ?_),
    continuous_sigma_iff.mpr (fun f => ?_)⟩⟩⟩⟩
  · exact (a e).continuous.congr (fun t => (ga e t).symm)
  · exact (l e).continuous.congr (fun t => (gl e t).symm)
  · exact (b e).continuous.congr (fun t => (gb e t).symm)
  · exact (F f).continuous.congr (fun p => (gf f p).symm)

end Charts
end NonSofic.Diagram
