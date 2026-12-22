module
public import NonSofic.Metric.Intrinsic
@[expose] public noncomputable section
namespace NonSofic
open Set Real Metric Filter Topology
open OAI.HyperbolicObstruction

variable {X : Type} [MetricSpace X]

theorem CATon.closed {S : Set X} {o : X} {r : ℝ} (h : CATon S)
    (hr : 0 ≤ r) (sub : closedBall o r ⊆ S) : CATon (closedBall o r) := by
  refine ⟨?_,fun a ha b hb z hz p hp => h.2 a (sub ha) b (sub hb) z (sub hz) p (sub hp)⟩
  intro a ha b hb t ht ht'
  rcases (dist_nonneg (x:=a) (y:=b)).eq_or_lt with he|he
  · have h0 : t = 0 := by linarith
    subst t
    exact ⟨a,ha,dist_self _,by ring⟩
  obtain ⟨p,hp,hap,hpb⟩ := h.1 _ (sub ha) _ (sub hb) _ ht ht'
  refine ⟨p,?_,hap,hpb⟩
  have cmp := h.2 a (sub ha) b (sub hb) o (sub (mem_closedBall_self hr)) p hp (by linarith)
  have bd (x : X) (hx : x ∈ closedBall o r) : cosh (dist o x) ≤ cosh r := by
    rw [Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hr,dist_comm]
    exact hx
  have ha' := mul_le_mul_of_nonneg_right (bd a ha) (sinh_nonneg_iff.mpr (dist_nonneg (x:=p) (y:=b)))
  have hb' := mul_le_mul_of_nonneg_right (bd b hb) (sinh_nonneg_iff.mpr (dist_nonneg (x:=a) (y:=p)))
  have sh : sinh (dist a p) + sinh (dist p b) ≤ sinh (dist a b) := by
    rw [show dist a b = dist a p + dist p b by linarith,Real.sinh_add]
    exact add_le_add (le_mul_of_one_le_right (sinh_nonneg_iff.mpr dist_nonneg) (one_le_cosh _))
      (le_mul_of_one_le_left (sinh_nonneg_iff.mpr dist_nonneg) (one_le_cosh _))
  have cm : cosh (dist o p) ≤ cosh r := by
    apply le_of_mul_le_mul_right _ (Real.sinh_pos_iff.mpr he)
    linarith only [cmp,ha',hb',mul_le_mul_of_nonneg_left sh (cosh_pos r).le]
  rw [Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hr,dist_comm] at cm
  exact cm

theorem uniform_local [CompactSpace X] (h : LocalCAT X) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, CATon (closedBall x r) := by
  choose r hr hc using h
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x : X => isOpen_ball (x:=x) (ε:=r x))
    (show (univ : Set X) ⊆ ⋃ x : X, ball x (r x) from by
      intro x _; exact mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  refine ⟨δ/2,by positivity,fun x => ?_⟩
  obtain ⟨y,hy⟩ := hd x (mem_univ x)
  exact (hc y).closed (by positivity) ((closedBall_subset_ball (half_lt_self hδ)).trans hy)

theorem CATon.toOpenAI {S : Set X} [CompleteSpace S] (h : CATon S) : CATNegOne S := by
  have hs : CATon (univ : Set S) := by
    refine ⟨?_,fun a _ b _ z _ p _ => h.2 a a.property b b.property z z.property p p.property⟩
    intro a _ b _ t ht ht'
    obtain ⟨p,hp,hp₁,hp₂⟩ := h.1 _ a.property _ b.property t ht ht'
    exact ⟨⟨p,hp⟩,trivial,hp₁,hp₂⟩
  have cat := midpoint_comparison hs
  intro a b
  obtain ⟨γ,hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
  refine ⟨γ,⟨hγ.source,hγ.target,hγ.dist_eq⟩,fun z => ?_⟩
  have hm := isMetricMidpoint_iff.mp hγ.isMetricMidpoint_apply_half
  apply (le_div_iff₀ (by positivity : 0 < 2 * cosh (dist a b / 2))).mpr
  have hcmp := Metric.IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half hm.1 hm.2 z
  linarith only [hcmp]

theorem geodesic_point (g : IsGeodesic X) (x y : X) {t : ℝ} (ht : 0 ≤ t)
    (hle : t ≤ dist x y) : ∃ z, dist x z = t ∧ dist z y = dist x y - t := by
  have : TauCeti.IsGeodesicSpace X := ⟨by
    intro a b
    obtain ⟨γ,hγ⟩ := g a b
    exact ⟨γ,hγ.1,hγ.2.1,hγ.2.2⟩⟩
  exact TauCeti.IsGeodesicSpace.exists_dist_eq_dist_sub ht hle

namespace Intrinsic
variable [CompactSpace X] [PreconnectedSpace X] {r : ℝ} (hr : 0 < r)
  (h : ∀ a : X, CATon (closedBall a r))
include hr h

theorem base_geodesic : @IsGeodesic X (metric hr) := by
  apply geodesic hr
  intro a b hab u hu hub
  obtain ⟨c,_,ha,hb⟩ := (h a).1 a (mem_closedBall_self hr.le) b
    (mem_closedBall.mpr (by rw [dist_comm]; exact hab.le)) u hu hub
  exact ⟨c,ha,hb⟩

theorem base_uniform :
    @UniformLocalCATZero X (metric hr) (r/4) := by
  intro a
  let S := closedBall a (r/4)
  have sub (x : X) (hx : rho r x a < r/4) : x ∈ S := (le_rho hr x a).trans hx.le
  have eq (x y : X) (hx : x ∈ S) (hy : y ∈ S) : rho r x y = dist x y := by
    apply rho_short hr
    change dist x a ≤ r/4 at hx
    change dist y a ≤ r/4 at hy
    linarith [dist_triangle x a y,dist_comm a y]
  have hs := (h a).closed (by positivity : 0 ≤ r/4) (closedBall_subset_closedBall (by linarith))
  have cs : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  have cat : CATZero S := hs.toOpenAI.catZero
  refine ⟨S,fun {x} hx => sub x hx,?_⟩
  intro x y
  obtain ⟨γ,hγ,hcn⟩ := cat x y
  have e (b c : S) : rho r b.val c.val = dist b c := eq _ _ b.property c.property
  refine ⟨γ,⟨hγ.1,hγ.2.1,?_⟩,?_⟩
  · intro s hs' t ht
    change rho r (γ s).val (γ t).val = |s-t| * rho r x.val y.val
    rw [e,e]
    exact hγ.2.2 s hs' t ht
  · intro z t ht
    change rho r z.val (γ t).val ^ 2 ≤ (1-t)*rho r z.val x.val ^ 2 +
      t*rho r z.val y.val ^ 2 - t*(1-t)*rho r x.val y.val ^ 2
    rw [e,e,e,e]
    exact hcn z t ht

end Intrinsic
end NonSofic
