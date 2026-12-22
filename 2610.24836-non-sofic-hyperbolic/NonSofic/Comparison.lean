module
public import NonSofic.TriangleGeometry
public import NonSofic.PaperLib.Geometry.Metric.CATNegOne
public import NonSofic.PaperLib.Geometry.Metric.HopfRinow
public import TauCeti.Topology.MetricSpace.CATZero.Circumcenter

@[expose] public noncomputable section
namespace NonSofic

open Set Real Filter Topology

theorem cover_proper {H X : Type} [Group H] [MetricSpace X] (B : Lifted H X) :
    ProperSpace B.Y := by
  have : TauCeti.IsLengthSpace B.Y := TauCeti.isLengthSpace_iff_exists_isApproxMidpoint.mpr (by
    intro x y ε he
    obtain ⟨m,hm⟩ := B.length x y ε he
    exact ⟨m,Metric.isApproxMidpoint_iff.mpr hm⟩)
  exact TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace

variable {Y : Type} [MetricSpace Y]

/-- At the midpoint the two sinh coefficients agree. This gives
PaperLib's hyperbolic median comparison with the same curvature. -/
theorem midpoint_comparison [CompleteSpace Y] (h : CATon (Set.univ : Set Y)) :
    Metric.IsCATNegOneSpace Y where
  toIsGeodesicSpace := TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint.mpr (by
    intro x y
    obtain ⟨p,_,hp,hq⟩ := h.1 x trivial y trivial (dist x y / 2)
      (by positivity) (half_le_self dist_nonneg)
    exact ⟨p,Metric.isMetricMidpoint_iff.mpr ⟨hp,by linarith⟩⟩)
  cosh_dist_le_of_dist_eq_half {x y m} hx hy z := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hp
    · have hxy := dist_eq_zero.mp he.symm
      subst y
      simp only [dist_self,zero_div,dist_eq_zero] at hx
      subst m
      simp only [dist_self,zero_div,cosh_zero]
      linarith
    have hh := h.2 x trivial y trivial z trivial m trivial (by linarith)
    rw [hx,hy,show sinh (dist x y) = 2*sinh (dist x y/2)*cosh (dist x y/2) by
      rw [← Real.sinh_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]] at hh
    apply le_of_mul_le_mul_right _ (Real.sinh_pos_iff.mpr (half_pos hp))
    linarith only [hh]

theorem finite_order_fixed [Nonempty Y] [CompleteSpace Y] [TauCeti.IsCATZeroSpace Y]
    (g : Y ≃ᵢ Y) (n : ℕ) (hn : n ≠ 0) (he : g ^ n = 1) : ∃ y, g y = y := by
  let G := Subgroup.zpowers g
  have : Finite G := finite_zpowers.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,Nat.pos_of_ne_zero hn,he⟩)
  let act : MulAction G Y := {
    smul s y := s.val y
    one_smul _ := rfl
    mul_smul _ _ _ := rfl }
  have : IsIsometricSMul G Y := ⟨fun s => s.val.isometry⟩
  let y : Y := Classical.arbitrary Y
  have hb : Bornology.IsBounded (MulAction.orbit G y) :=
    (Set.finite_range (fun s : G => s • y)).isBounded
  obtain ⟨x,hx⟩ := TauCeti.exists_forall_smul_eq_of_isBounded_orbit hb
  exact ⟨x,hx ⟨g,Subgroup.mem_zpowers g⟩⟩

/-- Only the closed case of the local geodesic criterion is needed.
A positive-speed loop cannot attain its maximal distance from its
basepoint at a midpoint of a nonconstant geodesic segment. -/
theorem no_closed_local [TauCeti.IsCATZeroSpace Y] (p : C(unitInterval,Y))
    (v : ℝ) (hv : 0 < v) (hl : LocalLine p v) (he : p 1 = p 0) : False := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_const.dist p.continuous : Continuous (fun t => dist (p 0) (p t))).continuousOn
  have hm (r : unitInterval) : dist (p 0) (p r) ≤ dist (p 0) (p t) := ht (Set.mem_univ r)
  have hc : ∃ c : unitInterval, 0 < c.val ∧ c.val < 1 ∧
      ∀ r : unitInterval, dist (p 0) (p r) ≤ dist (p 0) (p c) := by
    by_cases hz : dist (p 0) (p t) = 0
    · refine ⟨⟨1/2, by norm_num, by norm_num⟩,by norm_num, by norm_num,fun r =>
        (hm r).trans (hz.le.trans dist_nonneg)⟩
    refine ⟨t,lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_,hm⟩
    · intro h
      have h0 : t = 0 := Subtype.ext h.symm
      exact hz (by rw [h0,dist_self])
    · intro h
      have h1 : t = 1 := Subtype.ext h
      exact hz (by rw [h1,he,dist_self])
  obtain ⟨c,hc0,hc1,hmax⟩ := hc
  obtain ⟨U,hu,hline⟩ := hl c
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let δ := min (r/2) (min c.val (1-c.val))
  have hd : 0 < δ := lt_min (half_pos hr) (lt_min hc0 (by linarith))
  have hdr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hdl : δ ≤ c.val := (min_le_right _ _).trans (min_le_left _ _)
  have hdu : δ ≤ 1 - c.val := (min_le_right _ _).trans (min_le_right _ _)
  let a : unitInterval := ⟨c.val - δ,by linarith,by linarith⟩
  let b : unitInterval := ⟨c.val + δ,by linarith,by linarith⟩
  have ha : dist a c = δ := by
    change dist (c.val - δ) c.val = δ
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd]
  have hb : dist b c = δ := by
    change dist (c.val + δ) c.val = δ
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]
  have hab : dist a b = 2*δ := by
    change dist (c.val - δ) (c.val + δ) = 2*δ
    rw [Real.dist_eq,show c.val - δ - (c.val + δ) = -(2*δ) by ring,abs_neg,abs_of_pos (by positivity)]
  have hau : a ∈ U := hsub (Metric.mem_ball.mpr (ha.trans_lt hdr))
  have hbu : b ∈ U := hsub (Metric.mem_ball.mpr (hb.trans_lt hdr))
  have hcu := mem_of_mem_nhds hu
  have heq := hline a hau b hbu
  rw [hab] at heq
  have hmid := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
    (x := p a) (y := p b) (m := p c)
    (by rw [hline a hau c hcu,ha,heq]; ring)
    (by rw [dist_comm,hline b hbu c hcu,hb,heq]; ring) (p 0)
  have hp : 0 < dist (p a) (p b) := heq.symm ▸ (by positivity : 0 < v * (2*δ))
  have sq (x : unitInterval) := pow_le_pow_left₀ dist_nonneg (hmax x) 2
  nlinarith only [sq a,sq b,hmid,sq_pos_of_pos hp]

end NonSofic
