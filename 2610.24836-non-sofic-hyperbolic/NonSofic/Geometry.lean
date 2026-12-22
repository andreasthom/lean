module
public import NonSofic.Orbit
public import NonSofic.Girth
public import NonSofic.Metric.Global
public import NonSofic.Cells.Presentation

@[expose] public noncomputable section
namespace NonSofic
open Filter Topology

variable {X H : Type} [MetricSpace X] [Group H]

theorem lift_local (B : Lifted H X) (γ : C(unitInterval,B.Y)) (v : ℝ)
    (h : LocalLine (B.p ∘ γ) v) : LocalLine γ v := by
  intro t
  obtain ⟨U,hu,hU⟩ := h t
  obtain ⟨V,hv,hV⟩ := B.localIso (γ t)
  refine ⟨U ∩ γ ⁻¹' V, inter_mem hu (γ.continuous.continuousAt hv),?_⟩
  intro a ha b hb
  rw [← hV _ ha.2 _ hb.2]
  exact hU _ ha.1 _ hb.1

theorem not_null (B : Lifted H X)
    (hc : CATon (Set.univ : Set B.Y)) {x : X} (p : Path x x) (v : ℝ) (hv : 0 < v)
    (hl : LocalLine p v) : ¬ p.Homotopic (Path.refl x) := by
  intro he
  obtain ⟨y,hy⟩ := B.onto x
  have h0 : p.toContinuousMap 0 = B.p y := p.source.trans hy.symm
  let γ := B.cov.liftPath p.toContinuousMap y h0
  have hproj : B.p ∘ γ = p.toContinuousMap := B.cov.liftPath_lifts _ _ _
  have hstart : γ 0 = y := B.cov.liftPath_zero _ _ _
  have hend : γ 1 = y := by
    have hh : p.toContinuousMap.HomotopicRel (.const unitInterval x) {0,1} := he
    have heq := B.cov.liftPath_apply_one_eq_of_homotopicRel hh y h0 hy.symm
    rw [B.cov.liftPath_const] at heq
    exact heq
  have hl' : LocalLine γ v := lift_local B γ v (by rw [hproj]; exact hl)
  have := midpoint_comparison hc
  exact no_closed_local γ v hv hl' (hend.trans hstart.symm)

theorem torsion (B : Lifted H X) [Nonempty B.Y]
    (hc : CATon (Set.univ : Set B.Y)) : TorsionFree H := by
  intro g n hn he
  have hm : (B.action g)^n = 1 := by rw [← map_pow,he,map_one]
  have := midpoint_comparison hc
  obtain ⟨y,hy⟩ := finite_order_fixed _ n hn hm
  exact B.free g y hy

theorem faces_exist : Nonempty Face := by
  apply Fintype.card_pos_iff.mp
  rw [face_count]; norm_num [r_val,s,q_val]

theorem four_edges {D : Diagram} (C : D.Charts X)
    (B : Lifted D.GroupOf X) (hc : CATon (Set.univ : Set B.Y))
    (hpre : C.Presentation) (hang : C.Angles)
    (a b c d : D.A) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (ab : Separated D.a D.b a b) (bc : Separated D.a D.l b c)
    (cd : Separated D.a D.b c d) (da : Separated D.a D.l d a) :
    D.mid a * (D.mid b)⁻¹ * D.mid c * (D.mid d)⁻¹ ≠ 1 := by
  obtain ⟨v,hv,hl⟩ := hang a b c d hab hbc hcd hda ab bc cd da
  obtain ⟨E,hE⟩ := hpre
  intro he
  rw [mul_assoc (D.mid a * _) (D.mid c)] at he
  have he' := congrArg E he
  rw [map_mul,hE,hE,map_one] at he'
  apply not_null B hc _ v hv hl
  apply Path.Homotopic.Quotient.exact
  exact congrArg (fun z : (FundamentalGroup X C.v)ᵐᵒᵖ => z.unop.toPath) he'

/-- Lemma 4.3. All four turns, including the closing turn, are checked. -/
theorem rectangles (g : GirthTen K) (C : complex.Charts X)
    (B : Lifted G X) (hc : CATon (Set.univ : Set B.Y))
    (hpre : C.Presentation) (hang : C.Angles)
    (i : I) (u u' v v' : U) (hu : u ≠ u') (hv : v ≠ v') :
    rect (edgesA i.val) u u' v v' ≠ 1 := by
  let j : J := ⟨i.val,retained i.val i.property⟩
  let a : AE := (j,u,v)
  let b : AE := (j,u',v)
  let c : AE := (j,u',v')
  let d : AE := (j,u,v')
  unfold rect edgesA
  simp only [dite_eq_left (retained i.val i.property)]
  exact four_edges C B hc hpre hang a b c d
    (fun e => hu (congrArg (fun t : AE => t.2.1) e))
    (fun e => hv (congrArg (fun t : AE => t.2.2) e))
    (fun e => hu.symm (congrArg (fun t : AE => t.2.1) e))
    (fun e => hv.symm (congrArg (fun t : AE => t.2.2) e))
    ((links g).2 a b rfl).2 ((links g).2 b c rfl).1
    ((links g).2 c d rfl).2 ((links g).2 d a rfl).1

def Realized (D : Diagram) : Prop :=
  Nonempty D.T ∧ ∃ (X : Type) (_ : MetricSpace X) (C : D.Charts X),
    Function.Bijective C.assemble ∧ CompactSpace X ∧ PathConnectedSpace X ∧ LocalCAT X ∧
    C.Presentation ∧ ∃ B : Lifted D.GroupOf X, ProperSpace B.Y ∧
      CATon (Set.univ : Set B.Y) ∧ ContractibleSpace B.Y

theorem angle_test : AngleTest complex := by
  obtain ⟨ho,hv,hw⟩ := (links (Girth.ten K)).1
  have hp := Real.pi_pos
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro n v t h he
    have hn : (4:ℝ) ≤ n := by exact_mod_cast ho _ _ _ h he
    nlinarith
  · intro n v t h he
    have hn : (10:ℝ) ≤ n := by exact_mod_cast hv _ _ _ h he
    nlinarith
  · intro n v t h he
    have hn : (10:ℝ) ≤ n := by exact_mod_cast hw _ _ _ h he
    nlinarith

theorem example_group (geo : TriangleGeometry) :
    Realized complex ∧ TorsionFree G ∧ Hyperbolic G ∧ ¬ Sofic G := by
  obtain ⟨X,m,C,hC,hl,ha⟩ := geo.links complex faces_exist angle_test
  have hk := C.compact hC.2
  have hp := C.connected hC.2
  have he := C.presentation hC hl
  obtain ⟨B,hcat⟩ := metric_cover C.v hl he.choose
  have hproper := cover_proper B
  have : Nonempty B.Y := ⟨(B.onto C.v).choose⟩
  have := midpoint_comparison hcat
  refine ⟨⟨faces_exist,X,m,C,hC,hk,hp,hl,he,B,hproper,hcat,
    TauCeti.IsCATZeroSpace.contractibleSpace⟩,
    torsion B hcat,orbit_hyperbolic hcat B.action B.geometric,?_⟩
  exact not_sofic edgesA edgesL edgesR triangles_hold (rectangles (Girth.ten K) C B hcat he ha)

end NonSofic
