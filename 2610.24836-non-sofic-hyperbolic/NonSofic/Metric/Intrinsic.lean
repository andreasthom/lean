module
public import NonSofic.Comparison
public import NonSofic.OpenAI.Comparison

/-! A compact connected locally geodesic space need not have its length metric.
We take short chains, keeping both the topology and all sufficiently small distances. -/
@[expose] public noncomputable section
namespace NonSofic.Intrinsic
open Set Metric Filter Topology
open OAI.HyperbolicObstruction

variable {X : Type} [MetricSpace X] {r : ℝ}

inductive Chain (r : ℝ) : X → X → ℝ → Prop where
  | step {x y : X} (h : dist x y < r) : Chain r x y (dist x y)
  | join {x y z : X} {s t : ℝ} : Chain r x y s → Chain r y z t → Chain r x z (s+t)

theorem Chain.lower {x y : X} {t : ℝ} (p : Chain r x y t) : dist x y ≤ t := by
  induction p with
  | step => exact le_rfl
  | join _ _ ha hb => exact (dist_triangle _ _ _).trans (add_le_add ha hb)

theorem Chain.rev {x y : X} {t : ℝ} (p : Chain r x y t) : Chain r y x t := by
  induction p with
  | @step a b h => rw [dist_comm]; exact .step (by rwa [dist_comm])
  | join _ _ ha hb => rw [add_comm]; exact .join hb ha

def costs (r : ℝ) (x y : X) := {s | Chain r x y s}

theorem reachable [PreconnectedSpace X] (hr : 0 < r) (x y : X) : (costs r x y).Nonempty := by
  apply isPreconnected_univ.induction₂ (fun x y : X => (costs r x y).Nonempty) _ _ _ (mem_univ x) (mem_univ y)
  · intro a _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
    exact ⟨dist a b,Chain.step (by rw [dist_comm]; exact hb)⟩
  · rintro a b c _ _ _ ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s+t,Chain.join hs ht⟩
  · rintro a b _ _ ⟨s,hs⟩
    exact ⟨s,Chain.rev hs⟩

def rho (r : ℝ) (x y : X) := sInf (costs r x y)

theorem rho_le {x y : X} {s : ℝ} (p : Chain r x y s) : rho r x y ≤ s :=
  csInf_le (s := costs r x y) ⟨dist x y,fun _ h => Chain.lower h⟩ p

variable [PreconnectedSpace X] (hr : 0 < r)
include hr

theorem le_rho (x y : X) : dist x y ≤ rho r x y :=
  le_csInf (reachable hr x y) fun _ p => Chain.lower p

theorem rho_short {x y : X} (h : dist x y < r) : rho r x y = dist x y :=
  le_antisymm (rho_le (.step h)) (le_rho hr x y)

theorem rho_comm (x y : X) : rho r x y = rho r y x := by
  refine le_antisymm (le_csInf (reachable hr y x) ?_) (le_csInf (reachable hr x y) ?_)
  all_goals exact fun _ p => rho_le (Chain.rev p)

theorem rho_triangle (x y z : X) : rho r x z ≤ rho r x y + rho r y z := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (reachable hr x y)
  intro u hu
  apply sub_le_iff_le_add'.mpr
  apply sub_le_iff_le_add.mp
  apply le_csInf (reachable hr y z)
  intro v hv
  apply sub_le_iff_le_add'.mpr
  exact rho_le (Chain.join hu hv)

@[instance_reducible] def metric (hr : 0 < r) : MetricSpace X :=
  MetricSpace.ofDistTopology (rho r) (fun x => (rho_short hr (x:=x) (y:=x)
    (by simpa using hr)).trans (dist_self _)) (rho_comm hr) (rho_triangle hr)
    (by
      intro s
      rw [Metric.isOpen_iff]
      constructor
      · intro hs a ha
        obtain ⟨ε,hε,he⟩ := hs a ha
        exact ⟨ε,hε,fun b hb => he (by rw [mem_ball,dist_comm]; exact (le_rho hr a b).trans_lt hb)⟩
      · intro hs a ha
        obtain ⟨ε,hε,he⟩ := hs a ha
        refine ⟨min ε r,lt_min hε hr,fun b hb => ?_⟩
        have h : dist a b < min ε r := by simpa [mem_ball,dist_comm] using hb
        exact he b ((rho_short hr (lt_min_iff.mp h).2).trans_lt (lt_min_iff.mp h).1))
    (fun x y h => dist_eq_zero.mp (le_antisymm ((le_rho hr x y).trans h.le) dist_nonneg))

omit hr [PreconnectedSpace X] in
theorem Chain.split {x y : X} {s : ℝ} (p : Chain r x y s)
    (short : ∀ a b : X, dist a b < r → ∀ u : ℝ, 0 ≤ u → u ≤ dist a b →
      ∃ c, dist a c = u ∧ dist c b = dist a b - u)
    (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
    ∃ z, Chain r x z t ∧ Chain r z y (s-t) := by
  induction p generalizing t with
  | @step a b h =>
    obtain ⟨c,hc,hc'⟩ := short a b h t ht hts
    exact ⟨c,hc ▸ (Chain.step (hc.trans_lt (hts.trans_lt h))),
      hc' ▸ (Chain.step (hc'.trans_lt (by linarith)))⟩
  | @join a b c u v p q ih jh =>
    by_cases h : t ≤ u
    · obtain ⟨z,hz,hz'⟩ := ih _ ht h
      rw [show u+v-t=u-t+v by ring]
      exact ⟨z,hz,.join hz' q⟩
    · obtain ⟨z,hz,hz'⟩ := jh (t-u) (by linarith) (by linarith)
      exact ⟨z,by simpa using p.join hz,by rw [show u+v-t=v-(t-u) by ring]; exact hz'⟩

theorem geodesic [CompactSpace X]
    (short : ∀ a b : X, dist a b < r → ∀ u : ℝ, 0 ≤ u → u ≤ dist a b →
      ∃ c, dist a c = u ∧ dist c b = dist a b - u) :
    @IsGeodesic X (metric hr) := by
  have approx (x y : X) (ε : ℝ) (he : 0 < ε) :
      ∃ z, rho r x z ≤ rho r x y / 2 + ε ∧ rho r z y ≤ rho r x y / 2 + ε := by
    obtain ⟨s,hs,hse⟩ := exists_lt_of_csInf_lt (reachable hr x y) (lt_add_of_pos_right (rho r x y) he)
    have h : Chain r x y s := hs
    have hn := dist_nonneg.trans h.lower
    obtain ⟨z,hz,hz'⟩ := h.split short (s/2) (by positivity) (half_le_self hn)
    refine ⟨z,?_⟩
    constructor <;> linarith only [rho_le hz,rho_le hz',hse,he]
  let m : MetricSpace X := metric hr
  have length : TauCeti.IsLengthSpace X := TauCeti.isLengthSpace_iff_exists_isApproxMidpoint.mpr (by
    intro x y ε he
    obtain ⟨z,hz⟩ := approx x y ε he
    exact ⟨z,Metric.isApproxMidpoint_iff.mpr hz⟩)
  have geo : TauCeti.IsGeodesicSpace X := TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace
  intro x y
  obtain ⟨γ,h⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨γ,h.source,h.target,h.dist_eq⟩

end NonSofic.Intrinsic
