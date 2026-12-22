/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/ComparisonAngle/CATZero.lean
Adjusted local import paths.
-/
module

public import NonSofic.PaperLib.Geometry.Metric.ComparisonAngle.Basic
public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Comparison Angle Monotonicity and Alexandrov Angles in $\mathrm{CAT}(0)$ Spaces

This module establishes the coordinatewise monotonicity of Euclidean comparison angles, the
existence and infimum formula for Alexandrov angles, and the Alexandrov hinge triangle inequality
along nondegenerate minimizing geodesic segments in $\mathrm{CAT}(0)$ spaces:

- Coordinatewise antitonicity of the Euclidean comparison cosine
  (`Metric.comparisonCos_anti_of_isCATZeroSpace`) and coordinatewise monotonicity of the Euclidean
  comparison angle (`Metric.comparisonAngle_mono_of_isCATZeroSpace`) on $(0, 1]^2$.
- Automatic existence (`Metric.hasAlexandrovAngle_of_isCATZeroSpace`), infimum formula
  (`Metric.alexandrovAngle_eq_sInf_of_isCATZeroSpace`), and comparison upper bounds
  (`Metric.alexandrovAngle_le_comparisonAngle_of_isCATZeroSpace`,
  `Metric.alexandrovAngle_le_comparisonAngle_endpoints_of_isCATZeroSpace`) for Alexandrov angles.
- Range containment (`Metric.alexandrovAngle_mem_Icc_of_isCATZeroSpace`) and unconditional triangle
  inequality (`Metric.alexandrovAngle_triangle_of_isCATZeroSpace`).

## Main declarations

- `Metric.comparisonCos_anti_of_isCATZeroSpace`, `Metric.comparisonAngle_mono_of_isCATZeroSpace`:
  $\mathrm{CAT}(0)$ coordinatewise monotonicity of comparison cosines and angles.
- `Metric.hasAlexandrovAngle_of_isCATZeroSpace`,
  `Metric.alexandrovAngle_eq_sInf_of_isCATZeroSpace`: existence and infimum formula for Alexandrov
  angles in $\mathrm{CAT}(0)$ spaces.
- `Metric.alexandrovAngle_le_comparisonAngle_of_isCATZeroSpace`,
  `Metric.alexandrovAngle_le_comparisonAngle_endpoints_of_isCATZeroSpace`,
  `Metric.alexandrovAngle_mem_Icc_of_isCATZeroSpace`,
  `Metric.alexandrovAngle_triangle_of_isCATZeroSpace`: upper bounds and triangle inequality for
  Alexandrov angles in $\mathrm{CAT}(0)$ spaces.
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Monotonicity and Infimum Formula in $\mathrm{CAT}(0)$ Spaces -/

section OrderLimits

private lemma tendsto_nhdsGT_prod_sInf_of_mono {g : ℝ × ℝ → ℝ}
    (hbdd : ∀ q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, 0 ≤ g q)
    (hmono : ∀ q₁ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      ∀ q₂ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        q₁.1 ≤ q₂.1 → q₁.2 ≤ q₂.2 → g q₁ ≤ g q₂) :
    Tendsto g (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (sInf (g '' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)))) := by
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hS_ne : (g '' S).Nonempty := ⟨g (1, 1), (1, 1), ⟨⟨zero_lt_one, le_rfl⟩,
    ⟨zero_lt_one, le_rfl⟩⟩, rfl⟩
  have hS_bdd : BddBelow (g '' S) := ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hbdd q hq⟩
  have hIoc : ∀ {r : ℝ}, 0 < r → Ioc (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := fun hr ↦
    mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Ioc_self
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.prod_mem_prod (hIoc one_pos) (hIoc one_pos)] with q hq
    exact ha.trans_le (csInf_le hS_bdd ⟨q, hq, rfl⟩)
  · obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne hb
    filter_upwards [Filter.prod_mem_prod (hIoc hq₀.1.1) (hIoc hq₀.2.1)] with q hq
    have hqS : q ∈ S := ⟨⟨hq.1.1, hq.1.2.trans hq₀.1.2⟩, ⟨hq.2.1, hq.2.2.trans hq₀.2.2⟩⟩
    exact (hmono q hqS q₀ hq₀ hq.1.2 hq.2.2).trans_lt hlt

end OrderLimits

section CATZero

variable {X : Type*} [MetricSpace X]

private lemma comparisonCos_anti_left_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') :
    comparisonCos p (γ s') (σ t) ≤ comparisonCos p (γ s) (σ t) := by
  have ha : 0 < dist p x := dist_pos.2 hx.symm
  have hb : 0 < dist p y := dist_pos.2 hy.symm
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
  have hs'I : s' ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs'
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  set r := s / s'
  have hrpos : 0 < r := div_pos hs.1 hs'.1
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hrpos.le, (div_le_one hs'.1).2 hss'⟩
  have hsr : r * s' = s := div_mul_cancel₀ s hs'.1.ne'
  have hτ := hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) hs'I
  rw [hγ.source] at hτ
  have hline : AffineMap.lineMap (0 : ℝ) s' r = s := by
    rw [AffineMap.lineMap_apply_ring', ← hsr]; ring
  have hcat := hτ.dist_sq_le (σ t) hrI
  rw [hline, dist_comm (σ t) (γ s), dist_comm (σ t) p, dist_comm (σ t) (γ s'),
    hγ.dist_source_apply hs'I, hσ.dist_source_apply htI] at hcat
  have hs_sq : (s * dist p x) ^ 2 = r ^ 2 * (s' * dist p x) ^ 2 := by rw [← hsr]; ring
  have hnum :
      r * ((s' * dist p x) ^ 2 + (t * dist p y) ^ 2 - dist (γ s') (σ t) ^ 2) ≤
        (s * dist p x) ^ 2 + (t * dist p y) ^ 2 - dist (γ s) (σ t) ^ 2 := by
    rw [hs_sq]; nlinarith
  rw [comparisonCos_def, comparisonCos_def, hγ.dist_source_apply hs'I, hγ.dist_source_apply hsI,
    hσ.dist_source_apply htI,
    div_le_div_iff₀ (mul_pos (mul_pos two_pos (mul_pos hs'.1 ha)) (mul_pos ht.1 hb))
      (mul_pos (mul_pos two_pos (mul_pos hs.1 ha)) (mul_pos ht.1 hb)),
    show 2 * (s * dist p x) * (t * dist p y) = r * (2 * (s' * dist p x) * (t * dist p y)) by
      rw [← hsr]; ring]
  nlinarith [mul_pos (mul_pos two_pos (mul_pos hs'.1 ha)) (mul_pos ht.1 hb)]

/-- In a $\mathrm{CAT}(0)$ space, the Euclidean comparison cosine along nondegenerate geodesic
segments $\gamma, \sigma$ issuing from $p$ is coordinatewise nonincreasing on $(0, 1]^2$. -/
theorem comparisonCos_anti_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X] {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonCos p (γ s') (σ t') ≤ comparisonCos p (γ s) (σ t) := by
  calc
    comparisonCos p (γ s') (σ t') = comparisonCos p (σ t') (γ s') := comparisonCos_comm _ _ _
    _ ≤ comparisonCos p (σ t) (γ s') :=
      comparisonCos_anti_left_of_isCATZeroSpace hy hx hσ hγ ht ht' hs' htt'
    _ = comparisonCos p (γ s') (σ t) := comparisonCos_comm _ _ _
    _ ≤ comparisonCos p (γ s) (σ t) :=
      comparisonCos_anti_left_of_isCATZeroSpace hx hy hγ hσ hs hs' ht hss'

/-- In a $\mathrm{CAT}(0)$ space, the Euclidean comparison angle
$\tilde{\angle}_0(\gamma(s)\, p\, \sigma(t))$ along nondegenerate geodesic segments $\gamma, \sigma$
issuing from $p$ is coordinatewise nondecreasing on $(0, 1]^2$. -/
theorem comparisonAngle_mono_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X] {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') (htt' : t ≤ t') :
    comparisonAngle p (γ s) (σ t) ≤ comparisonAngle p (γ s') (σ t') := by
  rw [comparisonAngle_def, comparisonAngle_def]
  exact Real.arccos_le_arccos
    (comparisonCos_anti_of_isCATZeroSpace hx hy hγ hσ hs hs' ht ht' hss' htt')

private lemma tendsto_comparisonAngle_sInf_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (sInf ((fun q : ℝ × ℝ ↦ comparisonAngle p (γ q.1) (σ q.2)) ''
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)))) :=
  tendsto_nhdsGT_prod_sInf_of_mono
    (fun q _ ↦ comparisonAngle_nonneg p (γ q.1) (σ q.2))
    (fun _ hq₁ _ hq₂ h₁ h₂ ↦
      comparisonAngle_mono_of_isCATZeroSpace hx hy hγ hσ hq₁.1 hq₂.1 hq₁.2 hq₂.2 h₁ h₂)

/-- Every pair of nondegenerate minimizing geodesic segments starting at $p$ in a $\mathrm{CAT}(0)$
space admits an Alexandrov angle. -/
theorem hasAlexandrovAngle_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X] {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    HasAlexandrovAngle γ σ :=
  hasAlexandrovAngle_iff.2
    ⟨_, (tendsto_comparisonAngle_sInf_of_isCATZeroSpace hx hy hγ hσ).congr fun _ ↦ by
      rw [hγ.source]⟩

/-- In a $\mathrm{CAT}(0)$ space, the Alexandrov angle between nondegenerate minimizing geodesic
segments $\gamma, \sigma$ starting at $p$ equals the infimum of
$\tilde{\angle}_0(\gamma(s)\, p\, \sigma(t))$ over $(s, t) \in (0, 1]^2$. -/
theorem alexandrovAngle_eq_sInf_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    alexandrovAngle γ σ =
      sInf ((fun q : ℝ × ℝ ↦ comparisonAngle p (γ q.1) (σ q.2)) ''
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
  alexandrovAngle_eq_of_tendsto
    ((tendsto_comparisonAngle_sInf_of_isCATZeroSpace hx hy hγ hσ).congr fun _ ↦ by
      rw [hγ.source])

/-- In a $\mathrm{CAT}(0)$ space, the Alexandrov angle at $p$ is bounded above by the comparison
angle $\tilde{\angle}_0(\gamma(s)\, p\, \sigma(t))$ for all $s, t \in (0, 1]$. -/
theorem alexandrovAngle_le_comparisonAngle_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    alexandrovAngle γ σ ≤ comparisonAngle p (γ s) (σ t) := by
  rw [alexandrovAngle_eq_sInf_of_isCATZeroSpace hx hy hγ hσ]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_nonneg _ _ _⟩
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩

/-- In a $\mathrm{CAT}(0)$ space, the Alexandrov angle between nondegenerate minimizing geodesics
from $p$ to $x$ and $y$ is at most $\tilde{\angle}_0(x p y)$. -/
theorem alexandrovAngle_le_comparisonAngle_endpoints_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    alexandrovAngle γ σ ≤ comparisonAngle p x y := by
  simpa only [hγ.target, hσ.target] using
    alexandrovAngle_le_comparisonAngle_of_isCATZeroSpace hx hy hγ hσ
      ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩

/-- In a $\mathrm{CAT}(0)$ space, the Alexandrov angle between nondegenerate minimizing geodesics
issuing from $p$ lies in $[0, \pi]$. -/
theorem alexandrovAngle_mem_Icc_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) :
    alexandrovAngle γ σ ∈ Icc 0 Real.pi :=
  (hasAlexandrovAngle_of_isCATZeroSpace hx hy hγ hσ).alexandrovAngle_mem_Icc

/-- Triangle inequality for Alexandrov angles in $\mathrm{CAT}(0)$ spaces without explicit
angle-existence hypotheses. -/
theorem alexandrovAngle_triangle_of_isCATZeroSpace [TauCeti.IsCATZeroSpace X]
    {p x₁ x₂ x₃ : X} {γ₁ γ₂ γ₃ : ℝ → X}
    (hx₁ : x₁ ≠ p) (hx₂ : x₂ ≠ p) (hx₃ : x₃ ≠ p)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ p x₁)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ p x₂)
    (hγ₃ : TauCeti.IsGeodesicSegment γ₃ p x₃) :
    alexandrovAngle γ₁ γ₃ ≤ alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₃ :=
  alexandrovAngle_triangle hx₁ hx₂ hx₃ hγ₁ hγ₂ hγ₃
    (hasAlexandrovAngle_of_isCATZeroSpace hx₁ hx₂ hγ₁ hγ₂)
    (hasAlexandrovAngle_of_isCATZeroSpace hx₂ hx₃ hγ₂ hγ₃)
    (hasAlexandrovAngle_of_isCATZeroSpace hx₁ hx₃ hγ₁ hγ₃)

end CATZero

end Metric

end
