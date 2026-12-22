/-
Adapted from OpenAI, A hyperbolic group with no geometric CAT(0) action, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups
Selected and ported to Lean 4.37.0 from Basic, CATZero, TangentRay, ConeData,
GeometricAction and IndexedFillingValue.
-/
module
public import Mathlib

@[expose] public section
noncomputable section
namespace OAI.HyperbolicObstruction
/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

/-- The CN characterization of CAT(0), with whole metric segments. -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2

/-- The hyperbolic-cosh midpoint characterization of CAT(-1). -/
def CATNegOne (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, Real.cosh (dist z (γ (1 / 2))) ≤
      (Real.cosh (dist z x) + Real.cosh (dist z y)) /
        (2 * Real.cosh (dist x y / 2))

/-- A proper, cocompact isometric action of a discrete group. -/
structure GeometricAction (G X : Type*) [Group G] [MetricSpace X] where
  act : G →* (X ≃ᵢ X)
  proper : ∀ C : Set X, IsCompact C →
    {g : G | ∃ x ∈ C, act g x ∈ C}.Finite
  cocompact : ∃ C : Set X, IsCompact C ∧ ∀ x : X, ∃ g : G, ∃ y ∈ C, act g y = x

namespace CATZero

variable {X : Type*} [MetricSpace X]

/-- The comparison segment chosen from the CAT(0) comparison condition. -/
def segment (h : CATZero X) (x y : X) : ℝ → X := (h x y).choose

theorem segment_spec (h : CATZero X) (x y : X) :
    IsSegment (segment h x y) x y := (h x y).choose_spec.1

theorem segment_cn (h : CATZero X) (x y z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (h x y).choose_spec.2 z t ht

theorem segment_left (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (segment h x y t) = t * dist x y := by
  have hs := (segment_spec h x y).2.2 0 (by norm_num) t ht
  rw [(segment_spec h x y).1] at hs
  simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hs

theorem segment_right (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y t) y = (1 - t) * dist x y := by
  have hs := (segment_spec h x y).2.2 t ht 1 (by norm_num)
  rw [(segment_spec h x y).2.1] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hs
  simpa only [neg_sub] using hs

/-- CAT(0) comparison applies to any point with the prescribed division
    distances, rather than just to the initially chosen segment. -/
theorem eq_segment_of_dist (h : CATZero X) {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    p = segment h x y t := by
  have hc := segment_cn h x y p ht
  rw [dist_comm p x, hx, hy] at hc
  have hz : dist p (segment h x y t) ^ 2 ≤ 0 := by nlinarith [hc]
  have hn : 0 ≤ dist p (segment h x y t) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

theorem cn_of_dist (h : CATZero X) {x y p : X} (z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  rw [eq_segment_of_dist h ht hx hy]
  exact segment_cn h x y z ht

/-- Metric midpoint, available without completeness or properness. -/
def mid (h : CATZero X) (x y : X) : X := segment h x y (1 / 2)

theorem dist_left_mid (h : CATZero X) (x y : X) :
    dist x (mid h x y) = dist x y / 2 := by
  simpa [mid, div_eq_mul_inv, mul_comm] using segment_left h x y (t := 1 / 2) (by norm_num)

theorem dist_mid_right (h : CATZero X) (x y : X) :
    dist (mid h x y) y = dist x y / 2 := by
  have hs := segment_right h x y (t := 1 / 2) (by norm_num)
  norm_num at hs
  simpa [mid, div_eq_mul_inv, mul_comm] using hs

theorem mid_cn (h : CATZero X) (x y z : X) :
    dist z (mid h x y) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hc := segment_cn h x y z (t := 1 / 2) (by norm_num)
  dsimp [mid]
  linarith [hc]

/-- Radial contraction, used in the construction of the tangent pseudometric. -/
theorem radial_contraction (h : CATZero X) (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h o x t) (segment h o y t) ≤ t * dist x y := by
  have ha := segment_cn h o y (segment h o x t) ht
  have hb := segment_cn h o x y ht
  rw [dist_comm (segment h o x t) o, segment_left h o x ht,
    dist_comm (segment h o x t) y] at ha
  rw [dist_comm y o, dist_comm y x] at hb
  have hab : dist (segment h o x t) (segment h o y t) ^ 2 ≤ t ^ 2 * dist x y ^ 2 := by
    nlinarith [mul_nonneg ht.1
      (show 0 ≤ (1 - t) * dist o y ^ 2 + t * dist x y ^ 2 -
        t * (1 - t) * dist o x ^ 2 - dist y (segment h o x t) ^ 2 by linarith)]
  nlinarith [dist_nonneg (x := segment h o x t) (y := segment h o y t),
    mul_nonneg ht.1 (dist_nonneg (x := x) (y := y))]

theorem mid_swap (h : CATZero X) (x y : X) : mid h y x = mid h x y := by
  apply eq_segment_of_dist h (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  · rw [dist_comm,dist_mid_right,dist_comm y x]; ring
  · rw [dist_comm,dist_left_mid,dist_comm y x]; ring

theorem dist_mid_mid_le (h : CATZero X) (a b c d : X) :
    dist (mid h a b) (mid h c d) ≤ (dist a c + dist b d) / 2 := by
  have h₁ := radial_contraction h a b d (t := 1 / 2) (by norm_num)
  have h₂ := radial_contraction h d a c (t := 1 / 2) (by norm_num)
  change dist (mid h a b) (mid h a d) ≤ _ at h₁
  change dist (mid h d a) (mid h d c) ≤ _ at h₂
  rw [mid_swap h a d, mid_swap h c d] at h₂
  have ht := dist_triangle (mid h a b) (mid h a d) (mid h c d)
  linarith


end CATZero
/-! The real comparison inequality needed to pass the manuscript's exact
cosh-midpoint CAT(-1) definition to the Euclidean CN midpoint inequality. -/
namespace CurvatureComparison

section
open Set Real

lemma sinh_cosh_bound {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x * cosh x := by
  have h := (Real.self_le_sinh_iff).mpr (show 0 ≤ 2*x by positivity)
  rw [Real.sinh_two_mul] at h
  nlinarith

lemma tanhOver_antitone : AntitoneOn (fun x : ℝ => sinh x / (x * cosh x)) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact continuous_sinh.continuousOn.div
      (continuous_id.mul continuous_cosh).continuousOn
      (fun x hx => mul_ne_zero (ne_of_gt hx) (cosh_pos x).ne')
  · intro x hx
    simp only [interior_Ioi,mem_Ioi] at hx
    exact (((hasDerivAt_sinh x).div
      ((hasDerivAt_id x).mul (hasDerivAt_cosh x)) (mul_ne_zero hx.ne' (cosh_pos x).ne')).differentiableAt).differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ioi,mem_Ioi] using hx
    have hd := (hasDerivAt_sinh x).div
      ((hasDerivAt_id x).mul (hasDerivAt_cosh x)) (by positivity : x * cosh x ≠ 0)
    change deriv (sinh / (id * cosh)) x ≤ 0
    rw [hd.deriv]
    simp only [Pi.mul_apply,id_eq]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h := sinh_cosh_bound hx'.le
    have hsq := Real.cosh_sq_sub_sinh_sq x
    have hh := congrArg (fun t : ℝ => x*t) hsq
    nlinarith

lemma deriv_logCoshSqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log (cosh (sqrt t)))
      (sinh (sqrt x) / (2 * sqrt x * cosh (sqrt x))) x := by
  convert ((Real.hasDerivAt_cosh (sqrt x)).comp x (Real.hasDerivAt_sqrt hx.ne')).log
    (by positivity : cosh (sqrt x) ≠ 0) using 1 <;> simp only [Function.comp_def]
  field_simp

lemma logCoshSqrt_concave : ConcaveOn ℝ (Ici 0) (fun x : ℝ => log (cosh (sqrt x))) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
  · fun_prop (disch := intros; positivity)
  · rw [interior_Ici]
    intro x hx
    exact (deriv_logCoshSqrt hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(deriv_logCoshSqrt hx).deriv,(deriv_logCoshSqrt hy).deriv]
    have h := tanhOver_antitone (sqrt_pos.mpr hx) (sqrt_pos.mpr hy) (sqrt_le_sqrt hxy)
    convert div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

lemma concave_balance {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {a b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hca : c ≤ a) :
    f a + f b ≤ f c + f (a+b-c) := by
  by_cases he : a = b
  · have hc : c = b := le_antisymm (he ▸ hca) hbc
    subst a; subst c; simp
  have hba : b < a := lt_of_le_of_ne (hbc.trans hca) (Ne.symm he)
  let t := (c-b)/(a-b)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hba.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hba)).mpr (by linarith)
  have h1 := hf.2 hb (hb.trans hba.le) (show 0 ≤ 1-t by linarith) ht (by ring : (1-t)+t=1)
  have h2 := hf.2 hb (hb.trans hba.le) ht (show 0 ≤ 1-t by linarith) (by ring : t+(1-t)=1)
  have he1 : (1-t)*b+t*a = c := by dsimp [t]; field_simp; ring
  have he2 : t*b+(1-t)*a = a+b-c := by dsimp [t]; field_simp; ring
  simp only [smul_eq_mul,he1,he2] at h1 h2
  nlinarith

lemma cosh_balance {x y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hzx : z ≤ x) :
    cosh x * cosh y / cosh z ≤ cosh (sqrt (x^2+y^2-z^2)) := by
  have hz := hy.trans hyz
  have hx := hz.trans hzx
  have h := concave_balance logCoshSqrt_concave (sq_nonneg y)
    (sq_le_sq₀ hy hz |>.mpr hyz) (sq_le_sq₀ hz hx |>.mpr hzx)
  simp only [sqrt_sq hx,sqrt_sq hy,sqrt_sq hz] at h
  rw [←log_mul (cosh_pos x).ne' (cosh_pos y).ne',
    ←log_mul (cosh_pos z).ne' (cosh_pos _).ne'] at h
  have hp := (log_le_log_iff (mul_pos (cosh_pos x) (cosh_pos y))
    (mul_pos (cosh_pos z) (cosh_pos _))).mp h
  exact (div_le_iff₀ (cosh_pos z)).mpr (by simpa only [mul_comm] using hp)

lemma cosh_triangle_comparison {a b c : ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c)
    (hab : a ≤ b+c) (hba : b ≤ a+c) (hca : c ≤ a+b) :
    (cosh a+cosh b)/(2*cosh (c/2)) ≤
      cosh (sqrt ((a^2+b^2)/2-c^2/4)) := by
  have h := cosh_balance (show 0 ≤ |a-b|/2 by positivity)
    (show |a-b|/2 ≤ c/2 by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    (show c/2 ≤ (a+b)/2 by linarith)
  have hs : ((a+b)/2)^2+(|a-b|/2)^2-(c/2)^2 = (a^2+b^2)/2-c^2/4 := by
    simp only [div_pow, sq_abs]; ring
  have hh : cosh ((a+b)/2)*cosh (|a-b|/2) = (cosh a+cosh b)/2 := by
    rw [show |a-b|/2 = |(a-b)/2| by rw [abs_div]; norm_num,cosh_abs]
    have h1 := cosh_add ((a+b)/2) ((a-b)/2)
    have h2 := cosh_sub ((a+b)/2) ((a-b)/2)
    rw [show (a+b)/2+(a-b)/2=a by ring] at h1
    rw [show (a+b)/2-(a-b)/2=b by ring] at h2
    linarith
  rw [hs,hh] at h
  convert h using 1; ring

end

/-! A continuous midpoint-convex function on the unit interval lies below
its endpoint chord. The elementary maximum-principle proof avoids invoking
any curvature globalization theorem. -/
open Set
lemma midpoint_nonpos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      f ((s+t)/2) ≤ (f s+f t)/2) (h0 : f 0 ≤ 0) (h1 : f 1 ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t ≤ 0 := by
  intro t ht
  by_contra! hpos
  let ε := f t / 2
  have he : 0 < ε := by dsimp [ε]; positivity
  let g : ℝ → ℝ := fun s => f s+ε*s^2
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.add ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hg
  have hlarge : ε < g x := by
    have h := hm ht
    have hn : 0 ≤ ε*t^2 := mul_nonneg he.le (sq_nonneg t)
    dsimp [g,ε] at *
    linarith
  have hx0 : 0 < x := by
    by_contra hh
    have heq : x=0 := le_antisymm (not_lt.mp hh) hx.1
    subst x
    simp only [g,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hlarge
    linarith
  have hx1 : x < 1 := by
    by_contra hh
    have heq : x=1 := le_antisymm hx.2 (not_lt.mp hh)
    subst x
    simp only [g,one_pow,mul_one] at hlarge
    linarith
  let r := min x (1-x) / 2
  have hr : 0 < r := by dsimp [r]; exact div_pos (lt_min hx0 (sub_pos.mpr hx1)) (by norm_num)
  have hrx : r ≤ x := by
    have h := min_le_left x (1-x)
    dsimp [r]
    linarith
  have hr1 : r ≤ 1-x := by
    have h := min_le_right x (1-x)
    dsimp [r]
    linarith
  have hl : x-r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hu : x+r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hcv := hmid (x-r) hl (x+r) hu
  rw [show ((x-r)+(x+r))/2=x by ring] at hcv
  have hml := hm hl
  have hmu := hm hu
  have hp : 0 < ε*r^2 := mul_pos he (sq_pos_of_pos hr)
  dsimp [g] at hml hmu
  nlinarith

end CurvatureComparison

/-! The global cosh-midpoint comparison implies whole-segment CAT(0)
comparison. No completeness or globalization
hypothesis is hidden in this elementary curvature-monotonicity step. -/
section
open Set Real CurvatureComparison
variable {X : Type*} [MetricSpace X]

lemma IsSegment.continuousOn {γ : ℝ → X} {x y : X} (h : IsSegment γ x y) :
    ContinuousOn γ (Icc 0 1) := by
  apply LipschitzOnWith.continuousOn (K := ⟨dist x y,dist_nonneg⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [h.2.2 s hs t ht,Real.dist_eq]
  exact le_of_eq (mul_comm _ _)

lemma CATNegOne.midpoint_cn (h : CATNegOne X) (x y : X) :
    ∃ γ, IsSegment γ x y ∧ ∀ z : X,
      dist z (γ (1/2))^2 ≤ (dist z x^2+dist z y^2)/2 - dist x y^2/4 := by
  obtain ⟨γ,hγ,hcosh⟩ := h x y
  refine ⟨γ,hγ,fun z => ?_⟩
  have hc := cosh_triangle_comparison (dist_nonneg (x:=z) (y:=x))
    (dist_nonneg (x:=z) (y:=y)) (dist_nonneg (x:=x) (y:=y))
    (by simpa only [dist_comm y x] using dist_triangle z y x)
    (dist_triangle z x y) (by simpa only [dist_comm x z] using dist_triangle x z y)
  have hm := (cosh_le_cosh).mp ((hcosh z).trans hc)
  rw [abs_of_nonneg dist_nonneg,abs_of_nonneg (sqrt_nonneg _)] at hm
  have htri : dist x y ≤ dist z x+dist z y := by
    simpa only [dist_comm x z] using dist_triangle x z y
  have hr : 0 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4 := by
    have hs := sq_le_sq₀ (dist_nonneg (x:=x) (y:=y))
      (add_nonneg (dist_nonneg (x:=z) (y:=x)) (dist_nonneg (x:=z) (y:=y))) |>.mpr htri
    nlinarith [sq_nonneg (dist z x-dist z y)]
  have hsq := sq_le_sq₀ (dist_nonneg (x:=z) (y:=γ (1/2))) (sqrt_nonneg _) |>.mpr hm
  rwa [sq_sqrt hr] at hsq

lemma CATNegOne.cn_of_midpoint (h : CATNegOne X) (x y m : X)
    (hx : dist x m = dist x y/2) (hy : dist y m = dist x y/2) (z : X) :
    dist z m^2 ≤ (dist z x^2+dist z y^2)/2 - dist x y^2/4 := by
  obtain ⟨γ,hγ,hcn⟩ := h.midpoint_cn x y
  have hm := hcn m
  rw [dist_comm m x,dist_comm m y,hx,hy] at hm
  have he : γ (1/2) = m := by
    apply dist_eq_zero.mp
    have hd := dist_nonneg (x:=m) (y:=γ (1/2))
    have hz : dist m (γ (1/2))=0 := by nlinarith [sq_nonneg (dist m (γ (1/2)))]
    simpa only [dist_comm] using hz
  simpa only [he] using hcn z

lemma IsSegment.midpoint_dist {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (γ s) (γ ((s+t)/2)) = dist (γ s) (γ t)/2 := by
  have hm : (s+t)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1,ht.1],by linarith [hs.2,ht.2]⟩
  rw [h.2.2 s hs ((s+t)/2) hm,h.2.2 s hs t ht,
    show s-(s+t)/2=(s-t)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- Curvature monotonicity for the exact definitions used in the main. -/
theorem CATNegOne.catZero (h : CATNegOne X) : CATZero X := by
  intro x y
  obtain ⟨γ,hγ,hmid⟩ := h.midpoint_cn x y
  refine ⟨γ,hγ,fun z t ht => ?_⟩
  let F : ℝ → ℝ := fun s => dist z (γ s)^2 -
    ((1-s)*dist z x^2+s*dist z y^2-s*(1-s)*dist x y^2)
  have hF : ContinuousOn F (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)).pow 2
    · fun_prop
  have hF0 : F 0 ≤ 0 := by simp [F,hγ.1]
  have hF1 : F 1 ≤ 0 := by simp [F,hγ.2.1]
  have hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      F ((s+t)/2) ≤ (F s+F t)/2 := by
    intro s hs t ht
    have hl := hγ.midpoint_dist hs ht
    have hr := hγ.midpoint_dist ht hs
    rw [add_comm t s,dist_comm (γ t) (γ s)] at hr
    have hh := h.cn_of_midpoint (γ s) (γ t) (γ ((s+t)/2)) hl hr z
    rw [hγ.2.2 s hs t ht,mul_pow,sq_abs] at hh
    dsimp [F]
    nlinarith
  have hh := midpoint_nonpos hF hm hF0 hF1 t ht
  dsimp [F] at hh
  linarith

end

section

/-! Uniform local comparison, extracted from compactness and the precise
hypothetical metric in the main. The midpoint is an actual ambient midpoint;
its local uniqueness and estimates are proved, not postulated. -/
open Set Metric
variable {X : Type*} [MetricSpace X]

namespace IsGeodesic

def midpoint (h : IsGeodesic X) (x y : X) : X := (h x y).choose (1/2)

lemma dist_left_midpoint (h : IsGeodesic X) (x y : X) :
    dist x (h.midpoint x y) = dist x y / 2 := by
  have hh := (h x y).choose_spec.2.2 0 (by norm_num) (1/2) (by norm_num)
  rw [(h x y).choose_spec.1] at hh
  simpa [midpoint,div_eq_mul_inv,mul_comm] using hh

lemma dist_midpoint_right (h : IsGeodesic X) (x y : X) :
    dist (h.midpoint x y) y = dist x y / 2 := by
  have hh := (h x y).choose_spec.2.2 (1/2) (by norm_num) 1 (by norm_num)
  rw [(h x y).choose_spec.2.1] at hh
  norm_num at hh
  simpa [midpoint,div_eq_mul_inv,mul_comm] using hh

end IsGeodesic

/-- A uniform ambient neighborhood lies in a CAT(0) subspace. -/
def UniformLocalCATZero (r : ℝ) : Prop :=
  ∀ x : X, ∃ U : Set X, ball x r ⊆ U ∧ CATZero U

lemma uniformLocalCATZero_of_compact [CompactSpace X]
    (h : ∀ x : X, ∃ r : ℝ, 0 < r ∧ CATNegOne (ball x r)) :
    ∃ r : ℝ, 0 < r ∧ UniformLocalCATZero (X:=X) r := by
  choose r hr hc using h
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x : X => isOpen_ball (x:=x) (ε:=r x))
    (show (univ : Set X) ⊆ ⋃ x : X, ball x (r x) from by
      intro x _; exact mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  refine ⟨δ,hδ,fun x => ?_⟩
  obtain ⟨y,hy⟩ := hd x (mem_univ x)
  exact ⟨ball y (r y),hy,(hc y).catZero⟩

lemma midpoint_eq_subtype {U : Set X} (hU : CATZero U) (g : IsGeodesic X)
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) (hm : g.midpoint a b ∈ U) :
    (⟨g.midpoint a b,hm⟩ : U) = CATZero.mid hU ⟨a,ha⟩ ⟨b,hb⟩ := by
  apply CATZero.eq_segment_of_dist hU (by norm_num : (1/2:ℝ) ∈ Icc 0 1)
  · change dist a (g.midpoint a b) = (1/2)*dist a b
    rw [g.dist_left_midpoint]
    simp [div_eq_mul_inv,mul_comm]
  · change dist (g.midpoint a b) b = (1-1/2)*dist a b
    rw [g.dist_midpoint_right]
    norm_num
    ring

lemma IsGeodesic.midpoint_mem_ball (g : IsGeodesic X) {o a b : X} {r : ℝ}
    (ha : a ∈ ball o (r/3)) (hb : b ∈ ball o (r/3)) :
    g.midpoint a b ∈ ball o r := by
  rw [mem_ball] at *
  have hab := dist_triangle a o b
  rw [dist_comm o b] at hab
  have hm := dist_triangle (g.midpoint a b) a o
  rw [dist_comm (g.midpoint a b) a,g.dist_left_midpoint] at hm
  have hr : 0 < r := by linarith [dist_nonneg (x:=a) (y:=o)]
  linarith

lemma UniformLocalCATZero.midpoint_lipschitz {r : ℝ} (h : UniformLocalCATZero (X:=X) r)
    (g : IsGeodesic X) {o a b c d : X}
    (ha : a ∈ ball o (r/3)) (hb : b ∈ ball o (r/3))
    (hc : c ∈ ball o (r/3)) (hd : d ∈ ball o (r/3)) :
    dist (g.midpoint a b) (g.midpoint c d) ≤ (dist a c+dist b d)/2 := by
  have hr : 0 < r := by have hh := dist_nonneg (x:=a) (y:=o); rw [mem_ball] at ha; linarith
  obtain ⟨U,hU,hcat⟩ := h o
  have sub : ball o (r/3) ⊆ U := (ball_subset_ball (by linarith)).trans hU
  have hm₁ := midpoint_eq_subtype hcat g (sub ha) (sub hb) (hU (g.midpoint_mem_ball ha hb))
  have hm₂ := midpoint_eq_subtype hcat g (sub hc) (sub hd) (hU (g.midpoint_mem_ball hc hd))
  have hh := CATZero.dist_mid_mid_le hcat (⟨a,sub ha⟩ : U) ⟨b,sub hb⟩ ⟨c,sub hc⟩ ⟨d,sub hd⟩
  rw [←hm₁,←hm₂] at hh
  exact hh

lemma UniformLocalCATZero.midpoint_cn {r : ℝ} (h : UniformLocalCATZero (X:=X) r)
    (g : IsGeodesic X) {o a b z : X}
    (ha : a ∈ ball o (r/3)) (hb : b ∈ ball o (r/3)) (hz : z ∈ ball o (r/3)) :
    dist z (g.midpoint a b)^2 ≤ (dist z a^2+dist z b^2)/2-dist a b^2/4 := by
  have hr : 0 < r := by have hh := dist_nonneg (x:=a) (y:=o); rw [mem_ball] at ha; linarith
  obtain ⟨U,hU,hcat⟩ := h o
  have sub : ball o (r/3) ⊆ U := (ball_subset_ball (by linarith)).trans hU
  have hm := midpoint_eq_subtype hcat g (sub ha) (sub hb) (hU (g.midpoint_mem_ball ha hb))
  have hh := CATZero.mid_cn hcat (⟨a,sub ha⟩ : U) ⟨b,sub hb⟩ ⟨z,sub hz⟩
  rw [←hm] at hh
  exact hh

end

end OAI.HyperbolicObstruction
