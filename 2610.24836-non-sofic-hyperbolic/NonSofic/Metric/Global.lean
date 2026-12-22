/-
The maximum argument in compare_along is adapted from Google DeepMind's PaperLib,
Geometry/Metric/CATNegOne.lean, lines 534–575, Apache-2.0. Here comparison is
available only on short subintervals with both endpoints in a controlled ball.
-/
module
public import NonSofic.Metric.Patch

@[expose] public noncomputable section
namespace NonSofic.Patch
open Set Real Metric
open OAI.HyperbolicObstruction
variable {X : Type} [MetricSpace X]

theorem Compare.median {x y m z : X} (cmp : Compare z x y)
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) :
    2 * cosh (dist x y / 2) * cosh (dist z m) ≤ cosh (dist z x) + cosh (dist z y) := by
  rcases (dist_nonneg (x:=x) (y:=y)).eq_or_lt with he|hp
  · have hxy := dist_eq_zero.mp he.symm
    subst y
    simp only [dist_self,zero_div,dist_eq_zero] at hx
    subst m
    simp only [dist_self,zero_div,cosh_zero]
    linarith
  have hh := cmp m (by linarith)
  rw [hx,hy,show sinh (dist x y) = 2*sinh (dist x y/2)*cosh (dist x y/2) by
    rw [← Real.sinh_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]] at hh
  apply le_of_mul_le_mul_right _ (Real.sinh_pos_iff.mpr (half_pos hp))
  linarith only [hh]

theorem compare_along {R : ℝ} (c : CATZero X) (s : Scale X R) (hr : 0 < R) {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X)
    (hx : dist z x ≤ 3/2*R) (hy : dist z y ≤ 3/2*R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinh (dist x y) * Real.cosh (dist z (γ t)) ≤
      Real.sinh ((1 - t) * dist x y) * Real.cosh (dist z x) +
        Real.sinh (t * dist x y) * Real.cosh (dist z y) := by
  set L := dist x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hL0 | hL
  · change (0 : ℝ) = L at hL0; simp [← hL0]
  let g : ℝ → ℝ := fun u ↦ Real.sinh L * Real.cosh (dist z (γ u)) -
    (Real.sinh ((1 - u) * L) * Real.cosh (dist z x) + Real.sinh (u * L) * Real.cosh (dist z y))
  suffices hg : g t ≤ 0 from sub_nonpos.1 hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn
      ((continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn))).sub
    (((Real.continuous_sinh.comp_continuousOn (by fun_prop)).mul continuousOn_const).add
      ((Real.continuous_sinh.comp_continuousOn (by fun_prop)).mul continuousOn_const))
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hgc
  suffices hu₀_le : g u₀ ≤ 0 from (hmax ht).trans hu₀_le
  by_contra! hpos
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 fun h ↦ by simp [g, hγ.source, ← h] at hpos
  have hu₀_lt : u₀ < 1 := lt_of_le_of_ne hu₀.2 fun h ↦ by simp [g, hγ.target, h] at hpos
  set δ := min (min u₀ (1-u₀)) (R/4/L)
  have hδ : 0 < δ := lt_min (lt_min hu₀_pos (sub_pos.2 hu₀_lt)) (by positivity)
  have hδl : δ ≤ u₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ 1 - u₀ := (min_le_left _ _).trans (min_le_right _ _)
  have haI : u₀ - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbI : u₀ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have bound (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : dist z (γ u) ≤ 3/2*R := by
    apply convex_closed c hx hy
    rw [hγ.dist_source_apply hu,hγ.dist_apply_target hu]; ring
  have hs : dist (γ (u₀-δ)) (γ (u₀+δ)) ≤ R/2 := by
    rw [hγ.dist_eq _ haI _ hbI,show u₀-δ-(u₀+δ) = -(2*δ) by ring,abs_neg,abs_of_pos (by positivity)]
    have hh : δ*L ≤ R/4 := (le_div_iff₀ hL).mp (min_le_right _ _)
    linarith
  have hcat := (short_compare c s hs (bound _ haI) (bound _ hbI)).median
    (hγ.dist_apply_apply_midpoint haI hbI) (hγ.dist_apply_midpoint_apply haI hbI)
  rw [show midpoint ℝ (u₀ - δ) (u₀ + δ) = u₀ by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring,
    hγ.dist_eq _ haI _ hbI, show u₀ - δ - (u₀ + δ) = -(2 * δ) by ring, abs_neg,
    abs_of_pos (by positivity), show 2 * δ * L / 2 = δ * L by ring] at hcat
  have hid (w : ℝ) : 2 * Real.cosh (δ * L) * Real.sinh (w * L) =
      Real.sinh ((w - δ) * L) + Real.sinh ((w + δ) * L) := by
    rw [sub_mul, add_mul, Real.sinh_sub, Real.sinh_add]; ring
  have hid1 := hid (1 - u₀); have hid2 := hid u₀
  rw [show 1 - u₀ - δ = 1 - (u₀ + δ) by ring, show 1 - u₀ + δ = 1 - (u₀ - δ) by ring] at hid1
  have hlin : 2 * Real.cosh (δ * L) * g u₀ - (g (u₀ - δ) + g (u₀ + δ)) =
      Real.sinh L * (2 * Real.cosh (δ * L) * Real.cosh (dist z (γ u₀)) -
        (Real.cosh (dist z (γ (u₀ - δ))) + Real.cosh (dist z (γ (u₀ + δ))))) := by
    dsimp only [g]; linear_combination -Real.cosh (dist z x) * hid1 - Real.cosh (dist z y) * hid2
  have hga : g (u₀ - δ) ≤ g u₀ := hmax haI; have hgb : g (u₀ + δ) ≤ g u₀ := hmax hbI
  nlinarith [mul_le_mul_of_nonneg_left hcat (Real.sinh_pos_iff.2 hL).le,
    Real.one_lt_cosh.2 (mul_pos hδ hL).ne']

theorem grow (c : CATZero X) {R : ℝ} (hr : 0 < R) (s : Scale X R) : Scale X (3/2*R) := by
  intro z x y hx hy p hp
  rcases (dist_nonneg (x:=x) (y:=y)).eq_or_lt with he|hd
  · have hxp : dist x p = 0 := by linarith [dist_nonneg (x:=x) (y:=p),dist_nonneg (x:=p) (y:=y)]
    have hpy : dist p y = 0 := by linarith
    simp [hxp,hpy,← he]
  let t := dist x p / dist x y
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg dist_nonneg hd.le,(div_le_one hd).mpr (by linarith [dist_nonneg (x:=p) (y:=y)])⟩
  have e : dist x p = t * dist x y := (div_mul_cancel₀ _ hd.ne').symm
  have f : dist p y = (1-t) * dist x y := by linarith
  have h := CATZero.segment_spec c x y
  have hγ : TauCeti.IsGeodesicSegment (CATZero.segment c x y) x y := ⟨h.1,h.2.1,h.2.2⟩
  have est := compare_along c s hr hγ z hx hy ht
  rw [← CATZero.eq_segment_of_dist c ht e f,← f,← e] at est
  linarith only [est]

theorem global_comparison (c : CATZero X) (h : UniformNeg X) : CATon (Set.univ : Set X) := by
  obtain ⟨r,hr,h⟩ := h
  have first : Scale X (r/2) := by
    intro z x y hx hy p hp
    have hm := convex_closed c hx hy hp
    apply (h z).2 _ _ _ _ _ (mem_ball_self hr) _ _ hp
    all_goals rw [mem_ball,dist_comm]; linarith
  have all (n : ℕ) : Scale X ((3/2)^n * (r/2)) := by
    induction n with
    | zero => simpa using first
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact grow c (by positivity) ih
  constructor
  · intro x _ y _ t ht ht'
    obtain ⟨p,hp⟩ := geodesic_point (geodesic c) x y ht ht'
    exact ⟨p,trivial,hp⟩
  · intro x _ y _ z _ p _ hp
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (dist z x) (dist z y)/(r/2))
      (show (1:ℝ) < 3/2 by norm_num)
    obtain ⟨ha,hb⟩ := max_lt_iff.mp ((div_lt_iff₀ (half_pos hr)).mp hn)
    exact all n z x y ha.le hb.le p hp

end NonSofic.Patch

namespace NonSofic
theorem metric_cover {H X : Type} [Group H] [MetricSpace X] [CompactSpace X]
    [PreconnectedSpace X] (o : X) (hl : LocalCAT X) (iso : H ≃* (FundamentalGroup X o)ᵐᵒᵖ) :
    ∃ B : Lifted H X, CATon (Set.univ : Set B.Y) := by
  obtain ⟨B,hc,hu⟩ := covering_development o hl iso
  exact ⟨B,Patch.global_comparison hc hu⟩
end NonSofic
