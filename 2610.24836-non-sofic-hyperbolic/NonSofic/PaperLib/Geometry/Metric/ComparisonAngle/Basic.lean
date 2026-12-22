module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Euclidean Comparison Angles and Alexandrov Angles: Basic Theory

This module develops Euclidean comparison cosines, Euclidean comparison angles, and Alexandrov
hinge angles in pseudometric spaces, metric spaces, and real inner product spaces:

- Euclidean comparison cosine (`Metric.comparisonCos`), Euclidean comparison angle
  (`Metric.comparisonAngle`), existence predicate (`Metric.HasAlexandrovAngle`), and Alexandrov
  hinge angle (`Metric.alexandrovAngle`), together with symmetry, self-angle, continuity,
  convergence (`Metric.tendsto_comparisonAngle_of_tendsto`), and isometry-invariance APIs.
- Bounds in $[-1, 1]$ and $[0, \pi]$, the Euclidean law of cosines
  (`Metric.dist_sq_eq_of_comparisonAngle`), and alignment characterizations of angle $\pi$
  (`Metric.comparisonAngle_eq_pi_iff`) and angle $0$ (`Metric.comparisonAngle_eq_zero_iff`).
- Compatibility with `InnerProductGeometry.angle` (`Metric.comparisonAngle_eq_innerProduct_angle`)
  in real inner product spaces.
- The triangle inequality for Alexandrov angles (`Metric.alexandrovAngle_triangle`) along triples of
  nondegenerate minimizing geodesic segments.

## Main declarations

- `Metric.comparisonCos`, `Metric.comparisonAngle`: Euclidean comparison cosine and comparison angle
  at a basepoint $p$.
- `Metric.HasAlexandrovAngle`, `Metric.alexandrovAngle`: existence and value of the Alexandrov angle
  between curves as $(s, t) \to (0^+, 0^+)$.
- `Metric.continuousAt_comparisonCos`, `Metric.continuousAt_comparisonAngle`,
  `Metric.tendsto_comparisonAngle_of_tendsto`: joint continuity and convergence of comparison
  cosines and angles away from degenerate triples.
- `Metric.dist_sq_eq_of_comparisonAngle`, `Metric.comparisonAngle_eq_pi_iff`,
  `Metric.comparisonAngle_eq_zero_iff`, `Metric.comparisonAngle_eq_innerProduct_angle`,
  `Metric.alexandrovAngle_triangle`: law of cosines, alignment characterizations, inner-product
  compatibility, and hinge triangle inequality.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Metric

/-! ### Definitions and Pseudo-Metric Properties -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The Euclidean comparison cosine at $p$ between $x$ and $y$, defined by
$(d(p, x)^2 + d(p, y)^2 - d(x, y)^2) / (2 \, d(p, x) \, d(p, y))$. -/
noncomputable def comparisonCos (p x y : X) : ℝ :=
  (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y)

/-- Definitional formula for `Metric.comparisonCos`. -/
lemma comparisonCos_def (p x y : X) :
    comparisonCos p x y =
      (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y) := by
  rfl

/-- The Euclidean comparison angle $\tilde{\angle}_0(x p y) \in [0, \pi]$ at $p$ between $x$ and
$y$, defined as the arccosine of `Metric.comparisonCos p x y`. -/
noncomputable def comparisonAngle (p x y : X) : ℝ :=
  Real.arccos (comparisonCos p x y)

/-- Definitional formula for `Metric.comparisonAngle`. -/
lemma comparisonAngle_def (p x y : X) :
    comparisonAngle p x y = Real.arccos (comparisonCos p x y) := by
  rfl

/-- Two curves $\gamma, \sigma : \mathbb{R} \to X$ have an Alexandrov angle at $\gamma(0)$ if the
comparison angle $\tilde{\angle}_0(\gamma(s)\, \gamma(0)\, \sigma(t))$ converges as
$(s, t) \to (0^+, 0^+)$. -/
def HasAlexandrovAngle (γ σ : ℝ → X) : Prop :=
  ∃ θ : ℝ,
    Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ)

/-- Definitional equality for `Metric.HasAlexandrovAngle`. -/
lemma hasAlexandrovAngle_def (γ σ : ℝ → X) :
    HasAlexandrovAngle γ σ =
      ∃ θ : ℝ,
        Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
          (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) := by
  rfl

/-- Unfolding equivalence for `Metric.HasAlexandrovAngle`. -/
@[simp, grind =]
lemma hasAlexandrovAngle_iff {γ σ : ℝ → X} :
    HasAlexandrovAngle γ σ ↔
      ∃ θ : ℝ,
        Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
          (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) := by
  rfl

/-- The Alexandrov angle between $\gamma$ and $\sigma$ at $\gamma(0)$, defined as the limit of
$\tilde{\angle}_0(\gamma(s)\, \gamma(0)\, \sigma(t))$ along $(s, t) \to (0^+, 0^+)$. -/
noncomputable def alexandrovAngle (γ σ : ℝ → X) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
    (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))

/-- Definitional formula for `Metric.alexandrovAngle`. -/
lemma alexandrovAngle_def (γ σ : ℝ → X) :
    alexandrovAngle γ σ =
      limUnder (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
        (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2)) := by
  rfl

private lemma nhdsGT_zero_prod_neBot :
    Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  have h0 : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact Filter.prod_neBot.2 ⟨h0, h0⟩

/-- If $\tilde{\angle}_0(\gamma(s)\, \gamma(0)\, \sigma(t)) \to \theta$ as $(s, t) \to (0^+, 0^+)$,
then $\theta$ equals `Metric.alexandrovAngle γ σ`. -/
lemma alexandrovAngle_eq_of_tendsto {γ σ : ℝ → X} {θ : ℝ}
    (hθ : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ)) :
    alexandrovAngle γ σ = θ := by
  have := nhdsGT_zero_prod_neBot
  rw [alexandrovAngle_def, hθ.limUnder_eq]

/-- When `Metric.HasAlexandrovAngle γ σ` holds, the comparison angle converges to
`Metric.alexandrovAngle γ σ` as $(s, t) \to (0^+, 0^+)$. -/
lemma HasAlexandrovAngle.tendsto_alexandrovAngle {γ σ : ℝ → X} (h : HasAlexandrovAngle γ σ) :
    Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (alexandrovAngle γ σ)) := by
  obtain ⟨θ, hθ⟩ := h
  rwa [alexandrovAngle_eq_of_tendsto hθ]

/-- The Euclidean comparison cosine is symmetric in its outer arguments. -/
lemma comparisonCos_comm (p x y : X) : comparisonCos p x y = comparisonCos p y x := by
  rw [comparisonCos_def, comparisonCos_def, dist_comm x y]
  ring

/-- The Euclidean comparison angle is symmetric in its outer arguments. -/
lemma comparisonAngle_comm (p x y : X) : comparisonAngle p x y = comparisonAngle p y x := by
  rw [comparisonAngle_def, comparisonAngle_def, comparisonCos_comm]

/-- Symmetry of `Metric.HasAlexandrovAngle` for curves sharing their initial point. -/
lemma HasAlexandrovAngle.symm {γ σ : ℝ → X} (h : HasAlexandrovAngle γ σ) (h0 : γ 0 = σ 0) :
    HasAlexandrovAngle σ γ := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ, (hθ.comp (tendsto_snd.prodMk tendsto_fst)).congr fun q ↦ ?_⟩
  simp only [Function.comp_apply, h0, comparisonAngle_comm]

/-- Equivalence of `Metric.HasAlexandrovAngle γ σ` and `Metric.HasAlexandrovAngle σ γ` when
$\gamma(0) = \sigma(0)$. -/
lemma hasAlexandrovAngle_comm {γ σ : ℝ → X} (h0 : γ 0 = σ 0) :
    HasAlexandrovAngle γ σ ↔ HasAlexandrovAngle σ γ :=
  ⟨fun h ↦ h.symm h0, fun h ↦ h.symm h0.symm⟩

/-- Symmetry of `Metric.alexandrovAngle` for curves sharing their initial point. -/
lemma alexandrovAngle_comm {γ σ : ℝ → X} (h0 : γ 0 = σ 0) :
    alexandrovAngle γ σ = alexandrovAngle σ γ := by
  rw [alexandrovAngle_def, alexandrovAngle_def]
  change lim ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)).map _) =
    lim ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)).map _)
  congr 1
  nth_rw 2 [Filter.prod_comm (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))]
  rw [Filter.map_map]
  congr 1
  ext ⟨s, t⟩
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, h0, comparisonAngle_comm]

/-- Degenerate comparison cosine when the first outer point coincides with the basepoint. -/
@[simp, grind =]
lemma comparisonCos_left_self (p y : X) : comparisonCos p p y = 0 := by
  simp [comparisonCos_def]

/-- Degenerate comparison cosine when the second outer point coincides with the basepoint. -/
@[simp, grind =]
lemma comparisonCos_right_self (p x : X) : comparisonCos p x p = 0 := by
  simp [comparisonCos_def]

/-- Degenerate comparison angle $\pi / 2$ when the first outer point equals the basepoint. -/
@[simp, grind =]
lemma comparisonAngle_left_self (p y : X) : comparisonAngle p p y = Real.pi / 2 := by
  simp [comparisonAngle_def]

/-- Degenerate comparison angle $\pi / 2$ when the second outer point equals the basepoint. -/
@[simp, grind =]
lemma comparisonAngle_right_self (p x : X) : comparisonAngle p x p = Real.pi / 2 := by
  simp [comparisonAngle_def]

/-- When $d(p, x) > 0$, the comparison cosine of $(p, x, x)$ equals $1$. -/
lemma comparisonCos_self_of_dist_pos {p x : X} (hx : 0 < dist p x) :
    comparisonCos p x x = 1 := by
  rw [comparisonCos_def, dist_self]
  have hne : dist p x ≠ 0 := hx.ne'
  field_simp
  ring

/-- When $d(p, x) > 0$, the comparison angle of $(p, x, x)$ equals $0$. -/
lemma comparisonAngle_self_of_dist_pos {p x : X} (hx : 0 < dist p x) :
    comparisonAngle p x x = 0 := by
  rw [comparisonAngle_def, comparisonCos_self_of_dist_pos hx, Real.arccos_one]

/-- The Euclidean comparison cosine is bounded below by $-1$. -/
lemma neg_one_le_comparisonCos (p x y : X) : -1 ≤ comparisonCos p x y := by
  rw [comparisonCos_def]
  by_cases h0 : 2 * dist p x * dist p y = 0
  · rw [h0, div_zero]; norm_num
  · rw [le_div_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    have htri : dist x y ≤ dist p x + dist p y := by
      simpa only [dist_comm x p] using dist_triangle x p y
    nlinarith [(dist_nonneg : 0 ≤ dist x y), sq_nonneg (dist p x + dist p y - dist x y)]

/-- The Euclidean comparison cosine is bounded above by $1$. -/
lemma comparisonCos_le_one (p x y : X) : comparisonCos p x y ≤ 1 := by
  rw [comparisonCos_def]
  by_cases h0 : 2 * dist p x * dist p y = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    have h1 : dist p x ≤ dist p y + dist x y := by
      simpa only [dist_comm y x] using dist_triangle p y x
    nlinarith [dist_triangle p x y, sq_nonneg (dist p x - dist p y)]

/-- The Euclidean comparison cosine always lies in $[-1, 1]$. -/
lemma comparisonCos_mem_Icc (p x y : X) : comparisonCos p x y ∈ Icc (-1 : ℝ) 1 :=
  ⟨neg_one_le_comparisonCos p x y, comparisonCos_le_one p x y⟩

/-- The Euclidean comparison angle is nonnegative. -/
lemma comparisonAngle_nonneg (p x y : X) : 0 ≤ comparisonAngle p x y :=
  Real.arccos_nonneg _

/-- The Euclidean comparison angle is at most $\pi$. -/
lemma comparisonAngle_le_pi (p x y : X) : comparisonAngle p x y ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The Euclidean comparison angle always lies in $[0, \pi]$. -/
lemma comparisonAngle_mem_Icc (p x y : X) : comparisonAngle p x y ∈ Icc 0 Real.pi :=
  ⟨comparisonAngle_nonneg p x y, comparisonAngle_le_pi p x y⟩

/-- Taking the cosine of the Euclidean comparison angle recovers the comparison cosine. -/
lemma cos_comparisonAngle (p x y : X) :
    Real.cos (comparisonAngle p x y) = comparisonCos p x y :=
  Real.cos_arccos (neg_one_le_comparisonCos p x y) (comparisonCos_le_one p x y)

/-- Euclidean law of cosines for `Metric.comparisonAngle`:
$d(x, y)^2 = d(p, x)^2 + d(p, y)^2 - 2 \, d(p, x) \, d(p, y) \cos \tilde{\angle}_0(x p y)$. -/
theorem dist_sq_eq_of_comparisonAngle (p x y : X) :
    dist x y ^ 2 =
      dist p x ^ 2 + dist p y ^ 2 -
        2 * dist p x * dist p y * Real.cos (comparisonAngle p x y) := by
  rw [cos_comparisonAngle, comparisonCos_def]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx
  · have hxy : dist x y = dist p y := le_antisymm
      (by simpa [dist_comm x p, ← hpx] using dist_triangle x p y)
      (by simpa [← hpx] using dist_triangle p x y)
    simp [← hpx, hxy]
  · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
    · have hxy : dist x y = dist p x := le_antisymm
        (by simpa [dist_comm x p, ← hpy] using dist_triangle x p y)
        (by simpa [← hpy, dist_comm] using dist_triangle p y x)
      simp [← hpy, hxy]
    · have hne : 2 * dist p x * dist p y ≠ 0 := by positivity
      field_simp; ring

/-- Any existing Alexandrov angle lies in $[0, \pi]$. -/
lemma HasAlexandrovAngle.alexandrovAngle_mem_Icc {γ σ : ℝ → X} (h : HasAlexandrovAngle γ σ) :
    alexandrovAngle γ σ ∈ Icc 0 Real.pi := by
  have := nhdsGT_zero_prod_neBot
  exact isClosed_Icc.mem_of_tendsto h.tendsto_alexandrovAngle
    (Eventually.of_forall fun _ ↦ comparisonAngle_mem_Icc _ _ _)

/-- Any existing Alexandrov angle is nonnegative. -/
lemma HasAlexandrovAngle.alexandrovAngle_nonneg {γ σ : ℝ → X} (h : HasAlexandrovAngle γ σ) :
    0 ≤ alexandrovAngle γ σ :=
  h.alexandrovAngle_mem_Icc.1

/-- Any existing Alexandrov angle is at most $\pi$. -/
lemma HasAlexandrovAngle.alexandrovAngle_le_pi {γ σ : ℝ → X} (h : HasAlexandrovAngle γ σ) :
    alexandrovAngle γ σ ≤ Real.pi :=
  h.alexandrovAngle_mem_Icc.2

/-- Isometries preserve the Euclidean comparison cosine. -/
theorem _root_.Isometry.comparisonCos_eq {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (p x y : X) :
    comparisonCos (f p) (f x) (f y) = comparisonCos p x y := by
  simp only [comparisonCos_def, hf.dist_eq]

/-- Isometries preserve the Euclidean comparison angle. -/
theorem _root_.Isometry.comparisonAngle_eq {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (p x y : X) :
    comparisonAngle (f p) (f x) (f y) = comparisonAngle p x y := by
  rw [comparisonAngle_def, comparisonAngle_def, hf.comparisonCos_eq]

/-- Postcomposition with an isometry preserves `Metric.HasAlexandrovAngle`. -/
theorem _root_.Isometry.hasAlexandrovAngle_comp_iff {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {γ σ : ℝ → X} :
    HasAlexandrovAngle (f ∘ γ) (f ∘ σ) ↔ HasAlexandrovAngle γ σ := by
  simp only [Metric.hasAlexandrovAngle_iff, Function.comp_apply, hf.comparisonAngle_eq]

/-- Postcomposition with an isometry preserves `Metric.alexandrovAngle`. -/
theorem _root_.Isometry.alexandrovAngle_comp_eq {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (γ σ : ℝ → X) :
    alexandrovAngle (f ∘ γ) (f ∘ σ) = alexandrovAngle γ σ := by
  simp only [Metric.alexandrovAngle_def, Function.comp_apply, hf.comparisonAngle_eq]

/-- Isometric equivalences preserve the Euclidean comparison cosine. -/
@[simp, grind =]
theorem _root_.IsometryEquiv.comparisonCos_map {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    (p x y : X) :
    comparisonCos (e p) (e x) (e y) = comparisonCos p x y :=
  e.isometry.comparisonCos_eq p x y

/-- Isometric equivalences preserve the Euclidean comparison angle. -/
@[simp, grind =]
theorem _root_.IsometryEquiv.comparisonAngle_map {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    (p x y : X) :
    comparisonAngle (e p) (e x) (e y) = comparisonAngle p x y :=
  e.isometry.comparisonAngle_eq p x y

end PseudoMetricSpace

/-! ### Nondegenerate Metric Space Properties and Continuity -/

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the comparison cosine of $(p, x, x)$ equals $1$ whenever $x \ne p$. -/
@[simp, grind =]
lemma comparisonCos_self {p x : X} (hx : x ≠ p) : comparisonCos p x x = 1 :=
  comparisonCos_self_of_dist_pos (dist_pos.2 hx.symm)

/-- In a metric space, the comparison angle of $(p, x, x)$ equals $0$ whenever $x \ne p$. -/
@[simp, grind =]
lemma comparisonAngle_self {p x : X} (hx : x ≠ p) : comparisonAngle p x x = 0 :=
  comparisonAngle_self_of_dist_pos (dist_pos.2 hx.symm)

/-- Joint continuity of `Metric.comparisonCos` at any triple $(p, x, y)$ with $x \ne p$ and
$y \ne p$. -/
theorem continuousAt_comparisonCos {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    ContinuousAt (fun q : X × X × X ↦ comparisonCos q.1 q.2.1 q.2.2) (p, x, y) := by
  simp only [comparisonCos_def]
  have hne : 2 * dist p x * dist p y ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (dist_ne_zero.2 hx.symm)) (dist_ne_zero.2 hy.symm)
  fun_prop (disch := exact hne)

/-- Joint continuity of `Metric.comparisonAngle` at any triple $(p, x, y)$ with $x \ne p$ and
$y \ne p$. -/
theorem continuousAt_comparisonAngle {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    ContinuousAt (fun q : X × X × X ↦ comparisonAngle q.1 q.2.1 q.2.2) (p, x, y) :=
  Real.continuous_arccos.continuousAt.comp (continuousAt_comparisonCos hx hy)

/-- Convergence of `Metric.comparisonAngle` along convergent triples $(f_p, f_x, f_y)$ whose limit
$(p, x, y)$ satisfies $x \ne p$ and $y \ne p$. -/
lemma tendsto_comparisonAngle_of_tendsto {α : Type*} {l : Filter α} {fp fx fy : α → X}
    {p x y : X} (hp : Tendsto fp l (𝓝 p)) (hx' : Tendsto fx l (𝓝 x)) (hy' : Tendsto fy l (𝓝 y))
    (hx : x ≠ p) (hy : y ≠ p) :
    Tendsto (fun a ↦ comparisonAngle (fp a) (fx a) (fy a)) l (𝓝 (comparisonAngle p x y)) :=
  ((continuousAt_comparisonAngle hx hy).tendsto.comp
    (hp.prodMk_nhds (hx'.prodMk_nhds hy'))).congr fun _ ↦ rfl

/-- For $x \ne p$ and $y \ne p$, the comparison cosine equals $-1$ if and only if $p$ lies
metrically between $x$ and $y$, i.e., $d(x, y) = d(x, p) + d(p, y)$. -/
theorem comparisonCos_eq_neg_one_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    comparisonCos p x y = -1 ↔ dist x y = dist x p + dist p y := by
  have hpx : 0 < dist p x := dist_pos.2 hx.symm
  have hpy : 0 < dist p y := dist_pos.2 hy.symm
  have hden : 0 < 2 * dist p x * dist p y := by positivity
  rw [comparisonCos_def, div_eq_iff hden.ne', dist_comm x p,
    ← sq_eq_sq₀ dist_nonneg (by positivity)]
  constructor <;> intro h <;> linarith

/-- For $x \ne p$ and $y \ne p$, the comparison angle equals $\pi$ if and only if
$d(x, y) = d(x, p) + d(p, y)$. -/
theorem comparisonAngle_eq_pi_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    comparisonAngle p x y = Real.pi ↔ dist x y = dist x p + dist p y := by
  rw [comparisonAngle_def, Real.arccos_eq_pi, ← comparisonCos_eq_neg_one_iff hx hy]
  exact ⟨fun h ↦ le_antisymm h (neg_one_le_comparisonCos p x y), fun h ↦ h.le⟩

/-- For $x \ne p$ and $y \ne p$, the comparison cosine equals $1$ if and only if
$d(x, y) = |d(p, x) - d(p, y)|$. -/
theorem comparisonCos_eq_one_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    comparisonCos p x y = 1 ↔ dist x y = |dist p x - dist p y| := by
  have hpx : 0 < dist p x := dist_pos.2 hx.symm
  have hpy : 0 < dist p y := dist_pos.2 hy.symm
  have hden : 0 < 2 * dist p x * dist p y := by positivity
  rw [comparisonCos_def, div_eq_iff hden.ne', ← sq_eq_sq₀ dist_nonneg (abs_nonneg _), sq_abs]
  constructor <;> intro h <;> linarith

/-- For $x \ne p$ and $y \ne p$, the comparison angle equals $0$ if and only if
$d(x, y) = |d(p, x) - d(p, y)|$. -/
theorem comparisonAngle_eq_zero_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    comparisonAngle p x y = 0 ↔ dist x y = |dist p x - dist p y| := by
  rw [comparisonAngle_def, Real.arccos_eq_zero, ← comparisonCos_eq_one_iff hx hy]
  exact ⟨fun h ↦ le_antisymm (comparisonCos_le_one p x y) h, fun h ↦ h.ge⟩

end MetricSpace

/-! ### Compatibility with Inner Product Space Angles -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space, the Euclidean comparison angle $\tilde{\angle}_0(x p y)$
agrees identically with the unoriented inner-product angle
`InnerProductGeometry.angle (x - p) (y - p)`, including degenerate cases where $x = p$ or
$y = p$. -/
theorem comparisonAngle_eq_innerProduct_angle (p x y : E) :
    comparisonAngle p x y = InnerProductGeometry.angle (x - p) (y - p) := by
  by_cases hx : x = p
  · subst hx; simp
  by_cases hy : y = p
  · subst hy; simp
  refine Real.injOn_cos (comparisonAngle_mem_Icc p x y)
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ?_
  rw [cos_comparisonAngle, InnerProductGeometry.cos_angle, comparisonCos_def, dist_eq_norm' p x,
    dist_eq_norm' p y, dist_eq_norm, show x - y = (x - p) - (y - p) by abel,
    norm_sub_sq_real (x - p) (y - p)]
  have hnx : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hny : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  field_simp
  ring

end InnerProductSpace

/-! ### Triangle Inequality for Alexandrov Angles -/

section TriangleInequality

private lemma tendsto_nhdsGT_mul_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u * c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa only [zero_mul] using
      (Continuous.tendsto (f := fun u : ℝ ↦ u * c) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_pos hu hc

private lemma tendsto_nhdsGT_prod_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto (fun u : ℝ ↦ (u * c₁, u * c₂)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
  (tendsto_nhdsGT_mul_const hc₁).prodMk (tendsto_nhdsGT_mul_const hc₂)

private lemma tendsto_div_dist_of_hasAlexandrovAngle {X : Type*} [MetricSpace X] {p x₁ x₂ : X}
    {γ₁ γ₂ : ℝ → X} (hx₁ : x₁ ≠ p) (hx₂ : x₂ ≠ p)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ p x₁) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ p x₂)
    (h₁₂ : HasAlexandrovAngle γ₁ γ₂) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto
      (fun r : ℝ ↦ dist (γ₁ (r * (u / dist p x₁))) (γ₂ (r * (v / dist p x₂))) / r)
      (𝓝[>] 0)
      (𝓝 (Real.sqrt (u ^ 2 + v ^ 2 - 2 * u * v * Real.cos (alexandrovAngle γ₁ γ₂)))) := by
  set L₁ := dist p x₁
  set L₂ := dist p x₂
  have hL₁ : 0 < L₁ := dist_pos.2 hx₁.symm
  have hL₂ : 0 < L₂ := dist_pos.2 hx₂.symm
  have hang :
      Tendsto (fun r : ℝ ↦ comparisonAngle p (γ₁ (r * (u / L₁))) (γ₂ (r * (v / L₂))))
        (𝓝[>] 0) (𝓝 (alexandrovAngle γ₁ γ₂)) :=
    (h₁₂.tendsto_alexandrovAngle.comp
      (tendsto_nhdsGT_prod_mul (div_pos hu hL₁) (div_pos hv hL₂))).congr fun _ ↦ by
      rw [Function.comp_apply, hγ₁.source]
  have hcos := (Real.continuous_cos.continuousAt.tendsto.comp hang).congr fun _ ↦ rfl
  have hrad :
      Tendsto
        (fun r : ℝ ↦
          Real.sqrt
            (u ^ 2 + v ^ 2 -
              2 * u * v * Real.cos (comparisonAngle p (γ₁ (r * (u / L₁))) (γ₂ (r * (v / L₂))))))
        (𝓝[>] 0)
        (𝓝 (Real.sqrt (u ^ 2 + v ^ 2 - 2 * u * v * Real.cos (alexandrovAngle γ₁ γ₂)))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcos))).congr fun _ ↦ rfl
  refine hrad.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hL₁ hu) (div_pos hL₂ hv))] with r hr
  have hr0 : 0 < r := hr.1
  have hsI : r * (u / L₁) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc]
    exact (div_le_one hL₁).2 ((lt_div_iff₀ hu).1 (hr.2.trans_le (min_le_left _ _))).le
  have htI : r * (v / L₂) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc]
    exact (div_le_one hL₂).2 ((lt_div_iff₀ hv).1 (hr.2.trans_le (min_le_right _ _))).le
  have hd₁ : dist p (γ₁ (r * (u / L₁))) = r * u := by
    rw [hγ₁.dist_source_apply hsI]
    change r * (u / L₁) * L₁ = r * u
    rw [mul_assoc, div_mul_cancel₀ _ hL₁.ne']
  have hd₂ : dist p (γ₂ (r * (v / L₂))) = r * v := by
    rw [hγ₂.dist_source_apply htI]
    change r * (v / L₂) * L₂ = r * v
    rw [mul_assoc, div_mul_cancel₀ _ hL₂.ne']
  have hsq := dist_sq_eq_of_comparisonAngle p (γ₁ (r * (u / L₁))) (γ₂ (r * (v / L₂)))
  rw [hd₁, hd₂] at hsq
  have hdiv_sq :
      (dist (γ₁ (r * (u / L₁))) (γ₂ (r * (v / L₂))) / r) ^ 2 =
        u ^ 2 + v ^ 2 -
          2 * u * v * Real.cos (comparisonAngle p (γ₁ (r * (u / L₁))) (γ₂ (r * (v / L₂)))) := by
    rw [div_pow, hsq]
    have hrne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
    field_simp
  rw [← hdiv_sq, Real.sqrt_sq (div_nonneg dist_nonneg hr0.le)]

/-- Triangle inequality for Alexandrov angles: for three nondegenerate constant-speed minimizing
geodesics $\gamma_1, \gamma_2, \gamma_3$ starting at $p$ whose pairwise Alexandrov angles exist,
$\angle_p(\gamma_1, \gamma_3) \le \angle_p(\gamma_1, \gamma_2) + \angle_p(\gamma_2, \gamma_3)$. -/
theorem alexandrovAngle_triangle {X : Type*} [MetricSpace X] {p x₁ x₂ x₃ : X}
    {γ₁ γ₂ γ₃ : ℝ → X} (hx₁ : x₁ ≠ p) (hx₂ : x₂ ≠ p) (hx₃ : x₃ ≠ p)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ p x₁)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ p x₂)
    (hγ₃ : TauCeti.IsGeodesicSegment γ₃ p x₃)
    (h₁₂ : HasAlexandrovAngle γ₁ γ₂) (h₂₃ : HasAlexandrovAngle γ₂ γ₃)
    (h₁₃ : HasAlexandrovAngle γ₁ γ₃) :
    alexandrovAngle γ₁ γ₃ ≤ alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₃ := by
  set α₁₂ := alexandrovAngle γ₁ γ₂
  set α₂₃ := alexandrovAngle γ₂ γ₃
  set α₁₃ := alexandrovAngle γ₁ γ₃
  have hα₁₂ : α₁₂ ∈ Icc 0 Real.pi := h₁₂.alexandrovAngle_mem_Icc
  have hα₂₃ : α₂₃ ∈ Icc 0 Real.pi := h₂₃.alexandrovAngle_mem_Icc
  have hα₁₃ : α₁₃ ∈ Icc 0 Real.pi := h₁₃.alexandrovAngle_mem_Icc
  have hlim_ineq :
      ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w →
        Real.sqrt (u ^ 2 + w ^ 2 - 2 * u * w * Real.cos α₁₃) ≤
          Real.sqrt (u ^ 2 + v ^ 2 - 2 * u * v * Real.cos α₁₂) +
            Real.sqrt (v ^ 2 + w ^ 2 - 2 * v * w * Real.cos α₂₃) := by
    intro u v w hu hv hw
    have ht₁₃ := tendsto_div_dist_of_hasAlexandrovAngle hx₁ hx₃ hγ₁ hγ₃ h₁₃ hu hw
    have ht₁₂ := tendsto_div_dist_of_hasAlexandrovAngle hx₁ hx₂ hγ₁ hγ₂ h₁₂ hu hv
    have ht₂₃ := tendsto_div_dist_of_hasAlexandrovAngle hx₂ hx₃ hγ₂ hγ₃ h₂₃ hv hw
    have hnb : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    refine le_of_tendsto_of_tendsto ht₁₃ (ht₁₂.add ht₂₃) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hr.le
  rcases le_or_gt Real.pi (α₁₂ + α₂₃) with hsum | hsum
  · exact hα₁₃.2.trans hsum
  rcases eq_or_lt_of_le hα₁₂.1 with h12_zero | h12_pos
  · have hstep := hlim_ineq one_pos one_pos one_pos
    rw [← h12_zero, Real.cos_zero] at hstep
    norm_num at hstep
    have hnn₂₃ : 0 ≤ 2 - 2 * Real.cos α₂₃ := by linarith [Real.cos_le_one α₂₃]
    have hsq := (Real.sqrt_le_sqrt_iff hnn₂₃).1 (by simpa [one_pow] using hstep)
    have hle : α₁₃ ≤ α₂₃ := (Real.strictAntiOn_cos.le_iff_ge hα₂₃ hα₁₃).1 (by linarith)
    linarith
  rcases eq_or_lt_of_le hα₂₃.1 with h23_zero | h23_pos
  · have hstep := hlim_ineq one_pos one_pos one_pos
    rw [← h23_zero, Real.cos_zero] at hstep
    norm_num at hstep
    have hnn₁₂ : 0 ≤ 2 - 2 * Real.cos α₁₂ := by linarith [Real.cos_le_one α₁₂]
    have hsq := (Real.sqrt_le_sqrt_iff hnn₁₂).1 (by simpa [one_pow] using hstep)
    have hle : α₁₃ ≤ α₁₂ := (Real.strictAntiOn_cos.le_iff_ge hα₁₂ hα₁₃).1 (by linarith)
    linarith
  · set a := Real.sin α₂₃
    set c := Real.sin α₁₂
    set b := Real.sin (α₁₂ + α₂₃) / 2
    have ha : 0 < a := Real.sin_pos_of_pos_of_lt_pi h23_pos (by linarith [hα₁₂.1])
    have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi h12_pos (by linarith [hα₂₃.1])
    have hb : 0 < b :=
      half_pos (Real.sin_pos_of_pos_of_lt_pi (add_pos h12_pos h23_pos) hsum)
    have hstep := hlim_ineq ha hb hc
    set D := a ^ 2 + c ^ 2 - 2 * a * c * Real.cos (α₁₂ + α₂₃)
    have hD_nonneg : 0 ≤ D := by
      nlinarith [Real.cos_le_one (α₁₂ + α₂₃), sq_nonneg (a - c), mul_pos ha hc]
    have hD₁ : a ^ 2 + b ^ 2 - 2 * a * b * Real.cos α₁₂ = D / 4 := by
      simp only [a, b, c, D, Real.sin_add, Real.cos_add]
      linear_combination
        -(3 / 4 * Real.sin α₂₃ ^ 2) * Real.sin_sq_add_cos_sq α₁₂ +
          (1 / 4 * Real.sin α₁₂ ^ 2) * Real.sin_sq_add_cos_sq α₂₃
    have hD₂ : b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α₂₃ = D / 4 := by
      simp only [a, b, c, D, Real.sin_add, Real.cos_add]
      linear_combination
        -(3 / 4 * Real.sin α₁₂ ^ 2) * Real.sin_sq_add_cos_sq α₂₃ +
          (1 / 4 * Real.sin α₂₃ ^ 2) * Real.sin_sq_add_cos_sq α₁₂
    have hsum_sqrt :
        Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos α₁₂) +
          Real.sqrt (b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α₂₃) = Real.sqrt D := by
      rw [hD₁, hD₂, Real.sqrt_div hD_nonneg, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]
      ring
    rw [hsum_sqrt] at hstep
    have hsq := (Real.sqrt_le_sqrt_iff hD_nonneg).1 hstep
    have hcos : Real.cos (α₁₂ + α₂₃) ≤ Real.cos α₁₃ := by nlinarith [mul_pos ha hc]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, hsum.le⟩ hα₁₃).1 hcos

end TriangleInequality

end Metric

end
