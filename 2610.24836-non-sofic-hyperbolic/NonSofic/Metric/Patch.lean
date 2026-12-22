module
public import NonSofic.Metric.Lift
/-! Gluing comparison triangles along a median. The proof uses the hyperbolic law of
cosines in sinh coordinates. It only needs vertex-to-side estimates. -/
@[expose] public noncomputable section
namespace NonSofic.Patch
open Set Real Metric
open OAI.HyperbolicObstruction

variable {Y : Type} [MetricSpace Y]

def Compare (z x y : Y) : Prop :=
  ∀ p : Y, dist x p + dist p y = dist x y →
  cosh (dist z p) * sinh (dist x y) ≤
    cosh (dist z x) * sinh (dist p y) + cosh (dist z y) * sinh (dist x p)

theorem Compare.flip {z x y : Y} (h : Compare z x y) : Compare z y x := by
  intro p hp
  rw [dist_comm y x,dist_comm p x,dist_comm y p,add_comm]
  rw [dist_comm y p,dist_comm p x,dist_comm y x,add_comm] at hp
  exact h p hp

/-- Minimize a weighted upper bound on the common segment of the triangles. -/
theorem minimize {U V B a N : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ U) (hv : B ≤ V)
    (hb : 0 ≤ B) (h₀ : N ≤ U^2) (h₁ : N ≤ V^2)
    (h : ∀ t ∈ Icc 0 a, ∀ C : ℝ, 0 ≤ C → U = C * cosh t → V = C * cosh (a-t) → N ≤ C^2) :
    N ≤ (U - B * cosh a)^2 + 2*B*V - B^2 := by
  by_cases hv' : U * cosh a ≤ V
  · have hs : 1 ≤ cosh a ^ 2 := one_le_pow₀ (one_le_cosh a)
    linarith only [h₀,mul_le_mul_of_nonneg_left hv' hb,mul_le_mul_of_nonneg_left hs (sq_nonneg B)]
  by_cases hu' : V * cosh a ≤ U
  · have hs : V-B ≤ U-B*cosh a := by
      linarith only [hu',mul_le_mul_of_nonneg_left (one_le_cosh a) (sub_nonneg.mpr hv)]
    have hs' := pow_le_pow_left₀ (sub_nonneg.mpr hv) hs 2
    linarith only [h₁,hs']
  let f (t : ℝ) := V * cosh t - U * cosh (a-t)
  have f₀ : f 0 ≤ 0 := by simp only [f,cosh_zero,mul_one,sub_zero]; linarith
  have f₁ : 0 ≤ f a := by simp only [f,sub_self,cosh_zero,mul_one]; linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc ha (show ContinuousOn f (Icc 0 a) by unfold f; fun_prop)
    (show (0:ℝ) ∈ Icc (f 0) (f a) from ⟨f₀,f₁⟩)
  let C := U / cosh t
  have hc : 0 ≤ C := div_nonneg hu (cosh_pos _).le
  have e : U = C * cosh t := (div_mul_cancel₀ _ (cosh_pos t).ne').symm
  have e' : V = C * cosh (a-t) := by
    apply mul_right_cancel₀ (cosh_pos t).ne'
    unfold f at he
    linear_combination he + cosh (a-t) * e
  have hn := h t ht C hc e e'
  rw [e,e',cosh_sub]
  have hid : (C * cosh t - B * cosh a)^2 + 2*B*(C * cosh a * cosh t - C * sinh a * sinh t) - B^2 =
      C^2 + (C * sinh t - B * sinh a)^2 := by
    rw [sub_sq, mul_pow, mul_pow, cosh_sq, cosh_sq]
    ring
  apply hn.trans
  convert le_add_of_nonneg_right (a:=C^2) (sq_nonneg (C * sinh t - B * sinh a)) using 1
  linear_combination hid

theorem norm_bound (z p u : Y) {A : ℝ} (ha : 0 ≤ A) :
    A^2 + 1 + 2*A*cosh (dist z p) ≤ (A*cosh (dist z u)+cosh (dist p u))^2 := by
  have h : cosh (dist z p) ≤ cosh (dist z u + dist p u) := by
    rw [cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg (by positivity),dist_comm p u]
    exact dist_triangle _ _ _
  rw [cosh_add] at h
  have hh := mul_le_mul_of_nonneg_left h ha
  rw [add_sq,mul_pow,cosh_sq,cosh_sq]
  linarith only [hh,sq_nonneg (A*sinh (dist z u)-sinh (dist p u))]

/-- The two comparison inequalities along the same edge can be combined before
eliminating the intermediate point. -/
theorem combine (g : IsGeodesic Y) {p q z y : Y}
    (cp : Compare p q y) (cz : Compare z q y)
    {A B U : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hby : B ≤ cosh (dist p y))
    (hU : A*cosh (dist z q)+cosh (dist p q) ≤ U) :
    A^2 + 1 + 2*A*cosh (dist z p) ≤
      (U - B*cosh (dist q y))^2 + 2*B*(A*cosh (dist z y)+cosh (dist p y)) - B^2 := by
  have hu : 0 ≤ A*cosh (dist z q)+cosh (dist p q) := by positivity
  apply minimize dist_nonneg (hu.trans hU)
    (hby.trans (le_add_of_nonneg_left (by positivity))) hb
    ((norm_bound z p q ha).trans (pow_le_pow_left₀ hu hU 2)) (norm_bound z p y ha)
  intro t ht C hC he he'
  rcases (dist_nonneg (x:=q) (y:=y)).eq_or_lt with h0|hd
  · rw [← h0] at ht
    have ht0 : t = 0 := by exact le_antisymm ht.2 ht.1
    rw [ht0,cosh_zero,mul_one] at he
    exact (norm_bound z p q ha).trans (pow_le_pow_left₀ hu (hU.trans_eq he) 2)
  obtain ⟨u,hqu,huy⟩ := geodesic_point g q y ht.1 ht.2
  have hq : dist q u + dist u y = dist q y := by linarith
  have hp := cp u hq
  have hz := cz u hq
  have hcp : A*cosh (dist z u)+cosh (dist p u) ≤ C := by
    apply le_of_mul_le_mul_right _ (sinh_pos_iff.mpr hd)
    have hsum : C * sinh (dist q y) =
        U * sinh (dist u y) + (A*cosh (dist z y)+cosh (dist p y))*sinh (dist q u) := by
      rw [he,he',← hqu,show dist q y - dist q u = dist u y by linarith,← hq,sinh_add]; ring
    rw [hsum]
    linarith only [mul_le_mul_of_nonneg_left hz ha,hp,
      mul_le_mul_of_nonneg_right hU (sinh_nonneg_iff.mpr (dist_nonneg (x:=u) (y:=y)))]
  exact (norm_bound z p u ha).trans (pow_le_pow_left₀ (by positivity) hcp 2)

theorem weights {u v : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < u+v) :
    let A := sinh v / sinh (u+v)
    let B := sinh u / sinh (u+v)
    B ≤ cosh v ∧ A^2 + 2*B*cosh v - B^2 = 1 := by
  have hs := sinh_pos_iff.mpr hd
  dsimp only
  constructor
  · have h : sinh u ≤ sinh (u+v) := Real.sinh_le_sinh.mpr (by linarith)
    exact (div_le_one hs).mpr h |>.trans (one_le_cosh _)
  · have hu' : sinh u = sinh (u+v) * cosh v - cosh (u+v) * sinh v := by
      rw [← sinh_sub,add_sub_cancel_right]
    field_simp
    linear_combination -(sinh u - sinh (u+v) * cosh v - cosh (u+v) * sinh v) * hu' +
      sinh (u+v)^2 * cosh_sq_sub_sinh_sq v - sinh v ^ 2 * cosh_sq_sub_sinh_sq (u+v)


theorem glue (g : IsGeodesic Y) {z x y q : Y} (h₁ : dist z q = dist z x / 2)
    (h₂ : dist q x = dist z x / 2) (cq : Compare q x y) (cz : Compare z q y)
    (cp : ∀ p : Y, dist x p + dist p y = dist x y → Compare p q y) : Compare z x y := by
  intro p hp
  rcases (dist_nonneg (x:=p) (y:=y)).eq_or_lt with h|h
  · have hpy := dist_eq_zero.mp h.symm
    subst p
    simp
  have hd : 0 < dist x y := by linarith [dist_nonneg (x:=x) (y:=p)]
  have hs := sinh_pos_iff.mpr hd
  let A := sinh (dist p y) / sinh (dist x y)
  let B := sinh (dist x p) / sinh (dist x y)
  have ha : 0 < A := div_pos (sinh_pos_iff.mpr h) hs
  have hb : 0 ≤ B := div_nonneg (sinh_nonneg_iff.mpr dist_nonneg) hs.le
  have hw := weights (dist_nonneg (x:=x) (y:=p)) h.le (hp.trans_gt hd)
  rw [hp] at hw
  change B ≤ cosh (dist p y) ∧ A^2 + 2*B*cosh (dist p y) - B^2 = 1 at hw
  have hq : cosh (dist p q) ≤ A * cosh (dist q x) + B * cosh (dist q y) := by
    rw [dist_comm p q]
    dsimp [A,B]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hs]
    linarith only [cq p hp]
  let U := 2*A*cosh (dist z q)+B*cosh (dist q y)
  have hU : A*cosh (dist z q)+cosh (dist p q) ≤ U := by
    dsimp [U]
    rw [h₂,← h₁] at hq
    linarith
  have bound := combine g (cp p hp) cz ha.le hb hw.1 hU
  have hzx : cosh (dist z x) = 2 * cosh (dist z q)^2 - 1 := by
    rw [show dist z x = 2 * dist z q by linarith, Real.cosh_two_mul]
    linarith only [cosh_sq_sub_sinh_sq (dist z q)]
  have est : cosh (dist z p) ≤ A * cosh (dist z x) + B * cosh (dist z y) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
    dsimp [U] at bound
    rw [hzx]
    linarith only [bound,hw.2]
  dsimp [A,B] at est
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hs] at est
  linarith only [est]

theorem convex_closed (c : CATZero Y) {z x y p : Y} {R : ℝ} (hx : dist z x ≤ R)
    (hy : dist z y ≤ R) (hp : dist x p + dist p y = dist x y) : dist z p ≤ R := by
  have hr := dist_nonneg.trans hx
  rcases (dist_nonneg (x:=x) (y:=y)).eq_or_lt with h|h
  · have hxp : dist x p = 0 := by linarith [dist_nonneg (x:=x) (y:=p),dist_nonneg (x:=p) (y:=y)]
    rwa [← dist_eq_zero.mp hxp]
  let t := dist x p / dist x y
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg dist_nonneg h.le,(div_le_one h).mpr (by linarith [dist_nonneg (x:=p) (y:=y)])⟩
  have e : dist x p = t * dist x y := (div_mul_cancel₀ _ h.ne').symm
  have hcn := CATZero.cn_of_dist c z ht e (by linarith : dist p y = (1-t) * dist x y)
  apply (sq_le_sq₀ dist_nonneg hr).mp
  linarith only [hcn,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hx 2) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy 2) ht.1,
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (dist x y))]

def Scale (Y : Type) [MetricSpace Y] (R : ℝ) :=
  ∀ z x y : Y, dist z x ≤ R → dist z y ≤ R → Compare z x y

theorem geodesic (c : CATZero Y) : IsGeodesic Y :=
  fun x y => ⟨CATZero.segment c x y,CATZero.segment_spec c x y⟩

theorem bridge (c : CATZero Y) {R : ℝ} (s : Scale Y R) {x y z : Y}
    (hxy : dist x y ≤ R) (hzx : dist z x ≤ 2*R) (hs : dist x y + dist z y ≤ 2*R)
    (step : ∀ q : Y, dist z q ≤ R → dist q y ≤ R → Compare z q y) : Compare z x y := by
  let q := CATZero.mid c z x
  have ha : dist z q = dist z x/2 := CATZero.dist_left_mid c z x
  have hb : dist q x = dist z x/2 := CATZero.dist_mid_right c z x
  have hq : dist q y ≤ R := by
    have hh := CATZero.dist_mid_mid_le c z x y y
    have hyy : CATZero.mid c y y = y := dist_eq_zero.mp (by rw [CATZero.dist_mid_right,dist_self]; norm_num)
    rw [hyy] at hh
    exact hh.trans (by linarith)
  apply glue (geodesic c) ha hb (s q x y (by linarith) hq) (step q (by linarith) hq)
  intro p hp
  apply s
  · rw [dist_comm]; exact convex_closed c (by linarith : dist q x ≤ R) hq hp
  · linarith [dist_nonneg (x:=x) (y:=p)]

theorem short_compare (c : CATZero Y) {R : ℝ} (s : Scale Y R)
    {x y z : Y} (hxy : dist x y ≤ R/2) (hx : dist z x ≤ 3/2*R)
    (hy : dist z y ≤ 3/2*R) : Compare z x y := by
  have hr : 0 ≤ R := by linarith [dist_nonneg (x:=x) (y:=y)]
  apply bridge c s (by linarith) (by linarith) (by linarith)
  intro q hq hqy
  apply Compare.flip
  apply bridge c s (by rw [dist_comm]; exact hqy) (by linarith) (by rw [dist_comm y q]; linarith)
  exact fun b h₁ _ => s _ _ _ h₁ hq

end NonSofic.Patch
