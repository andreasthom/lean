module
public import NonSofic.Metric.Local
public import NonSofic.OpenAI.Development

/-! The deck action of the space of based local geodesics in the length metric.
The base metric may differ globally from that length metric. -/
@[expose] public noncomputable section
namespace NonSofic
open Metric Real Set Filter Topology
open OAI.HyperbolicObstruction OAI.HyperbolicObstruction.LocalGeodesic

variable {X Y H : Type} [MetricSpace X] [MetricSpace Y] [Group H]

theorem convex_ball (hc : CATZero Y) (o : Y) (s : ℝ) (a : Y) (ha : a ∈ ball o s)
    (b : Y) (hb : b ∈ ball o s) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ dist a b) :
    ∃ p ∈ ball o s, dist a p = t ∧ dist p b = dist a b - t := by
  rcases (dist_nonneg (x:=a) (y:=b)).eq_or_lt with he|he
  · have h0 : t = 0 := by linarith
    subst t
    exact ⟨a,ha,dist_self _,by ring⟩
  let u := t / dist a b
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht he.le,(div_le_one he).2 ht'⟩
  have heq : u * dist a b = t := div_mul_cancel₀ _ he.ne'
  refine ⟨CATZero.segment hc a b u,?_,(CATZero.segment_left hc a b hu).trans heq,?_⟩
  · rw [mem_ball,dist_comm] at ha hb ⊢
    have hs := dist_nonneg.trans_lt ha
    have ha₂ := (sq_lt_sq₀ dist_nonneg hs.le).mpr ha
    have hb₂ := (sq_lt_sq₀ dist_nonneg hs.le).mpr hb
    have h₁ := CATZero.segment_cn hc a b o hu
    have h₂ := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg (dist a b))
    apply (sq_lt_sq₀ dist_nonneg hs.le).mp
    rcases hu.1.eq_or_lt with h|h
    · rw [← h] at h₁ ⊢
      linarith
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha₂.le (sub_nonneg.mpr hu.2),
      mul_lt_mul_of_pos_left hb₂ h]
  · rw [CATZero.segment_right hc a b hu]; linarith

def UniformNeg (Y : Type) [MetricSpace Y] : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x : Y, CATon (ball x r)

theorem lift_uniform (hc : CATZero Y) {r : ℝ} (hr : 0 < r)
    (h : ∀ a : X, CATon (closedBall a r)) (p : Y → X)
    (hp : ∀ a b, dist a b < r / 32000 → dist (p a) (p b) = dist a b) :
    ∀ x : Y, CATon (ball x (r / 100000)) := by
  intro o
  have eq (a : Y) (ha : a ∈ ball o (r/100000)) (b : Y) (hb : b ∈ ball o (r/100000)) :
      dist (p a) (p b) = dist a b := by
    apply hp
    rw [mem_ball] at ha hb
    linarith [dist_triangle a o b,dist_comm o b]
  have sub (a : Y) (ha : a ∈ ball o (r/100000)) : p a ∈ closedBall (p o) r := by
    rw [mem_closedBall,eq a ha o (mem_ball_self (by positivity))]
    exact (mem_ball.mp ha).le.trans (by linarith)
  refine ⟨convex_ball hc o _,?_⟩
  intro a ha b hb z hz m hm hab
  have cmp := (h (p o)).2 _ (sub a ha) _ (sub b hb) _ (sub z hz) _ (sub m hm)
  rw [eq a ha m hm,eq m hm b hb,eq a ha b hb,eq z hz m hm,eq z hz a ha,eq z hz b hb] at cmp
  exact cmp hab

theorem assemble_lift [ProperSpace Y] [SimplyConnectedSpace Y]
    {r : ℝ} (hr : 0 < r) (h : ∀ a : X, CATon (closedBall a r))
    (p : Y → X) (cov : IsCoveringMap p) (onto : Function.Surjective p)
    (hp : ∀ a b, dist a b < r / 32000 → dist (p a) (p b) = dist a b)
    (hc : CATZero Y)
    {G : Type} [Group G] (e : H ≃* G) (A : GeometricAction G Y)
    (proj : ∀ g y, p (A.act g y) = p y) (free : ∀ g y, A.act g y = y → g = 1) :
    ∃ B : Lifted H X, CATZero B.Y ∧ UniformNeg B.Y := by
  have neg := lift_uniform hc hr h p hp
  have geo : IsGeodesic Y := fun x y => ⟨CATZero.segment hc x y,CATZero.segment_spec hc x y⟩
  refine ⟨{ Y := Y
            p := p
            cov := cov
            onto := onto
            localIso := ?_
            cat := fun y => ⟨_,by positivity,neg y⟩
            length := ?_
            action := A.act.comp e.toMonoidHom
            projects := fun g y => proj (e g) y
            free := ?_
            geometric := ?_ },hc,_,by positivity,neg⟩
  · intro y
    refine ⟨ball y (r/100000),ball_mem_nhds _ (by positivity),?_⟩
    intro a ha b hb
    apply hp
    rw [mem_ball] at ha hb
    linarith [dist_triangle a y b,dist_comm y b]
  · intro a b ε hε
    obtain ⟨m,hm,hm'⟩ := geodesic_point geo a b (show 0 ≤ dist a b / 2 by positivity) (half_le_self dist_nonneg)
    exact ⟨m,by linarith,by linarith⟩
  · intro g y hy
    exact e.injective ((free _ y hy).trans (map_one e).symm)
  · constructor
    · intro K hK
      exact (A.proper K hK).preimage e.injective.injOn
    · obtain ⟨K,hK,hs⟩ := A.cocompact
      refine ⟨K,hK,fun y => ?_⟩
      obtain ⟨g,x,hx,rfl⟩ := hs y
      obtain ⟨a,rfl⟩ := e.surjective g
      exact ⟨a,x,hx,rfl⟩

theorem covering_development [CompactSpace X] [PreconnectedSpace X] (o : X) (hl : LocalCAT X)
    (iso : H ≃* (FundamentalGroup X o)ᵐᵒᵖ) :
    ∃ B : Lifted H X, CATZero B.Y ∧ UniformNeg B.Y := by
  obtain ⟨r,hr,h⟩ := uniform_local hl
  have g := Intrinsic.base_geodesic hr h
  have c := Intrinsic.base_uniform hr h
  have pos : 0 < r/4 := by positivity
  have small (a b : X) (hab : Intrinsic.rho r a b < r/32000) :
      dist a b = Intrinsic.rho r a b :=
    (Intrinsic.rho_short hr ((Intrinsic.le_rho hr a b).trans_lt (by linarith))).symm
  have finish (Y G : Type) [MetricSpace Y] [ProperSpace Y] [SimplyConnectedSpace Y] [Group G] :=
    assemble_lift (Y:=Y) (H:=H) (G:=G) hr h
  let M := Intrinsic.metric (X:=X) hr
  let E := @LocalGeodesic X M o
  let P : E → X := @endpoint X M o
  let D := @Deck X M o
  let J := iso.trans (MulEquiv.inv' (FundamentalGroup X o)).symm
  let e : H ≃* D := J.trans (deckPiOneEquiv (o:=o) pos c g)
  let A := deckGeometricAction (o:=o) pos c g
  let my : MetricSpace E := intrinsicMetric (o:=o) pos c g
  have prop : ProperSpace E := developed_proper (o:=o) pos c g
  have simple : SimplyConnectedSpace E := inferInstanceAs (SimplyConnectedSpace (@LocalGeodesic X M o))
  refine finish E D P (isCoveringMap pos c g) (endpoint_surjective g)
    ?_ (developed_catZero pos c g) e A (fun d y => deck_endpoint d y) ?_
  · intro a b hab
    have hh := endpoint_dist_eq_of_short pos c g (a:=a) (b:=b) (by
      change dist a b < r/4/8000
      linarith)
    exact (small (P a) (P b) (hh.trans_lt hab)).trans hh
  · intro d y hd
    exact deck_ext pos c g (d:=d) (e:=1) y hd

theorem universal_cover (D : Diagram) {X : Type} [MetricSpace X] (C : D.Charts X)
    (_ : Function.Bijective C.assemble) (hk : CompactSpace X) (hp : PathConnectedSpace X)
    (hl : LocalCAT X) (he : C.Presentation) : Nonempty (Lifted D.GroupOf X) := by
  obtain ⟨iso,_⟩ := he
  obtain ⟨B,_⟩ := covering_development C.v hl iso
  exact ⟨B⟩

end NonSofic
