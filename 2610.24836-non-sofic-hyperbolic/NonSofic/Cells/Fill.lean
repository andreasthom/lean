module
public import NonSofic.Cells.Charts

/-! A triangle fills a pair of homotopic paths. We parameterize the triangle by
a square, collapsing the two edges where the path parameter is 0 or 1. -/
@[expose] public noncomputable section
namespace NonSofic.Diagram
open Set Topology
open scoped unitInterval

def width (t : I) := min (2*t.val) (2-2*t.val)

def sweep (p : I × I) : triangle :=
  let x := (1-p.1.val) * width p.2
  ⟨(x,p.2.val - x/2),by
    have hu := p.1.property
    have hv := p.2.property
    have h : 0 ≤ width p.2 := le_min (by linarith [hv.1]) (by linarith [hv.2])
    have e : x ≤ width p.2 := mul_le_of_le_one_left h (by linarith [hu.1])
    have e₁ : width p.2 ≤ 2*p.2.val := min_le_left _ _
    have e₂ : width p.2 ≤ 2-2*p.2.val := min_le_right _ _
    exact ⟨mul_nonneg (sub_nonneg.mpr hu.2) h,by dsimp; linarith,by dsimp; linarith⟩⟩

theorem sweep_quotient : IsQuotientMap sweep := by
  have hc : Continuous sweep := by apply Continuous.subtype_mk; unfold width; fun_prop
  refine hc.isClosedMap.isQuotientMap hc ?_
  rintro ⟨⟨x,y⟩,hx,hy,hxy⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x+y ≤ 1 at hxy
  let t : I := ⟨y+x/2, by constructor <;> linarith⟩
  have hw : x ≤ width t := by unfold width t; exact le_min (by dsimp; linarith) (by dsimp; linarith)
  have ex : ∃ s : I, (1-s.val) * width t = x := by
    rcases (hx.trans hw).eq_or_lt with e|e
    · exact ⟨0,by simp; linarith⟩
    exact ⟨⟨1-x/width t,sub_nonneg.mpr ((div_le_one e).mpr hw),
      sub_le_self _ (div_nonneg hx e.le)⟩,by dsimp; field_simp; ring⟩
  obtain ⟨s,hs⟩ := ex
  exact ⟨(s,t),Subtype.ext (Prod.ext hs (show t.val-(1-s.val)*width t/2 = y by
    rw [hs]; dsimp [t]; ring))⟩

variable {Y : Type} [TopologicalSpace Y] {o v w : Y} {l : Path o v} {a : Path v w} {b : Path o w}

theorem sweep_descend (H : (l.trans a).Homotopy b) :
    ∃ F : C(triangle,Y), ∀ p : I × I, F (sweep p) = H p := by
  have eq : ∀ p q : I × I, sweep p = sweep q → H p = H q := by
    rintro ⟨s,t⟩ ⟨u,r⟩ h
    have he : (1-s.val)*width t = (1-u.val)*width r :=
      congrArg (fun z : triangle => z.val.1) h
    have hf : t.val-(1-s.val)*width t/2 = r.val-(1-u.val)*width r/2 :=
      congrArg (fun z : triangle => z.val.2) h
    have er : t = r := Subtype.ext (by linarith)
    subst r
    rcases t.property.1.eq_or_lt with h₀|h₀
    · have e : t = 0 := Subtype.ext h₀.symm
      simp [e]
    rcases t.property.2.eq_or_lt with h₁|h₁
    · have e : t = 1 := Subtype.ext h₁
      simp [e]
    have hw : 0 < width t := lt_min (by linarith) (by linarith)
    have eu : s = u := Subtype.ext (by linarith [mul_right_cancel₀ hw.ne' he])
    rw [eu]
  choose g hg using sweep_quotient.surjective
  have h (p : I × I) := eq _ p (hg (sweep p))
  exact ⟨⟨fun z => H (g z),sweep_quotient.continuous_iff.mpr (H.continuous.congr fun p => (h p).symm)⟩,h⟩

theorem fill (h : (l.trans a).Homotopic b) :
    ∃ F : C(triangle,Y), (∀ t, F (sideL t) = l t) ∧ (∀ t, F (sideR t) = b t) ∧
      ∀ t, F (sideA t) = a t := by
  obtain ⟨H⟩ := h
  obtain ⟨F,hF⟩ := sweep_descend H
  refine ⟨F,?_,?_,?_⟩
  · intro t
    let u : I := ⟨t.val/2, by constructor <;> linarith [t.property.1,t.property.2]⟩
    have hu : u.val ≤ 1/2 := by dsimp [u]; linarith [t.property.2]
    have hw : width u = t.val := by
      unfold width
      rw [min_eq_left (by linarith)]
      dsimp [u]; ring
    have e : sweep (0,u) = sideL t := by
      apply Subtype.ext; simp [sweep,sideL,hw,u]
    rw [← e,hF]
    change H.toHomotopy (0,u) = _
    rw [ContinuousMap.Homotopy.apply_zero]
    change (l.trans a) u = l t
    rw [Path.trans_apply,dite_eq_left hu]
    exact congrArg l (Subtype.ext (by dsimp [u]; ring))
  · intro t
    have e : sweep (1,t) = sideR t := by apply Subtype.ext; simp [sweep,sideR]
    rw [← e,hF]
    exact H.toHomotopy.apply_one _
  · intro t
    let u : I := ⟨(1+t.val)/2, by constructor <;> linarith [t.property.1,t.property.2]⟩
    have hu : 1/2 ≤ u.val := by dsimp [u]; linarith [t.property.1]
    have hw : width u = 1-t.val := by
      unfold width
      rw [min_eq_right (by linarith)]
      dsimp [u]; ring
    have e : sweep (0,u) = sideA t := by
      apply Subtype.ext; simp [sweep,sideA,hw]; dsimp [u]; ring
    rw [← e,hF]
    change H.toHomotopy (0,u) = _
    rw [ContinuousMap.Homotopy.apply_zero]
    change (l.trans a) u = a t
    rw [Path.trans_apply]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (by dsimp [u] at h; change t.val = 0; linarith [t.property.1])
      have hu' : (⟨2*u.val,by constructor <;> linarith⟩ : I) = 1 :=
        Subtype.ext (by change 2*u.val = 1; linarith)
      rw [hu',ht,Path.target,Path.source]
    exact congrArg a (Subtype.ext (by dsimp [u]; ring))

end NonSofic.Diagram
