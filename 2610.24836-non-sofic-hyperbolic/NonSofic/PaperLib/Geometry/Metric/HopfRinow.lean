/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/HopfRinow.lean
Selected declarations and reduced imports.
-/
module

public import TauCeti.Topology.MetricSpace.Length

import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Approximate Midpoints, Geodesics, and the Metric Hopf–Rinow Theorem

This module develops metric and approximate midpoints, the dyadic midpoint recursion in complete
metric spaces, the Menger–Aronszajn midpoint characterizations of complete length and geodesic
spaces, and the metric Hopf–Rinow–Cohn-Vossen theorem:

- Exact metric midpoints (`Metric.IsMetricMidpoint`) and $\varepsilon$-approximate midpoints
  (`Metric.IsApproxMidpoint`), with symmetry, monotonicity, self-midpoint, geodesic-midpoint, and
  isometry-transfer APIs.
- Dyadic midpoint recursion (`Metric.exists_lipschitzOnWith_of_approx_midpoint`): in a complete
  metric space, $(\eta 4^{-(n+1)})$-approximate midpoints at all dyadic scales assemble into a
  $(d(x, y) + \eta)$-Lipschitz curve joining any pair of points $x, y$.
- Midpoint characterizations of complete length and geodesic spaces
  (`TauCeti.isLengthSpace_iff_exists_isApproxMidpoint`,
  `TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint`).
- Geodesicity of proper length spaces (`TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace`) and
  the metric Hopf–Rinow–Cohn-Vossen theorem
  (`TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace`,
  `TauCeti.IsLengthSpace.hopf_rinow`): every complete, locally compact length space is proper and
  geodesic.
- Nontrivial positive and negative separation witnesses on $\mathbb{R}$ and $\mathbb{Z}$
  (`Metric.isMetricMidpoint_real_zero_half_one`, `Metric.not_exists_isMetricMidpoint_int_zero_one`,
  `Metric.not_isApproxMidpoint_real_quarter`, `TauCeti.hopf_rinow_real`,
  `TauCeti.not_isLengthSpace_int`).

## Main declarations

- `Metric.IsMetricMidpoint`, `Metric.IsApproxMidpoint`: exact and $\varepsilon$-approximate metric
  midpoints in pseudometric spaces.
- `Metric.exists_lipschitzOnWith_of_approx_midpoint`: Lipschitz curve construction via dyadic
  approximate midpoints in complete metric spaces.
- `TauCeti.isLengthSpace_iff_exists_isApproxMidpoint`,
  `TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint`: midpoint characterizations of complete
  length spaces and complete geodesic spaces.
- `TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace`: proper length spaces are geodesic spaces.
- `TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace`, `TauCeti.IsLengthSpace.hopf_rinow`:
  metric Hopf–Rinow–Cohn-Vossen theorem for complete locally compact length spaces.
-/

public section

open Filter Set
open scoped Topology ENNReal unitInterval

namespace Metric

/-! ### Metric Midpoints and Approximate Midpoints -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A point $m \in X$ is a metric midpoint of $x$ and $y$ if
$d(x, m) = d(x, y) / 2$ and $d(m, y) = d(x, y) / 2$. -/
def IsMetricMidpoint (x m y : X) : Prop :=
  dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

/-- Definitional equality for `Metric.IsMetricMidpoint`. -/
lemma isMetricMidpoint_def (x m y : X) :
    IsMetricMidpoint x m y = (dist x m = dist x y / 2 ∧ dist m y = dist x y / 2) := by
  rfl

/-- Unfolding equivalence for `Metric.IsMetricMidpoint`. -/
@[grind =]
lemma isMetricMidpoint_iff {x m y : X} :
    IsMetricMidpoint x m y ↔ dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  rfl

/-- Distance from the left endpoint to a metric midpoint. -/
lemma IsMetricMidpoint.dist_left {x m y : X} (h : IsMetricMidpoint x m y) :
    dist x m = dist x y / 2 :=
  h.1

/-- Distance from a metric midpoint to the right endpoint. -/
lemma IsMetricMidpoint.dist_right {x m y : X} (h : IsMetricMidpoint x m y) :
    dist m y = dist x y / 2 :=
  h.2

/-- Symmetry of `Metric.IsMetricMidpoint` under swapping the outer endpoints. -/
lemma IsMetricMidpoint.symm {x m y : X} (h : IsMetricMidpoint x m y) :
    IsMetricMidpoint y m x := by
  rw [isMetricMidpoint_iff] at h ⊢
  rw [dist_comm y m, dist_comm m x, dist_comm y x]
  exact ⟨h.2, h.1⟩

/-- Equivalence of `Metric.IsMetricMidpoint x m y` and `Metric.IsMetricMidpoint y m x`. -/
lemma isMetricMidpoint_comm {x m y : X} :
    IsMetricMidpoint x m y ↔ IsMetricMidpoint y m x :=
  ⟨IsMetricMidpoint.symm, IsMetricMidpoint.symm⟩

/-- Every point is a metric midpoint of itself and itself. -/
@[simp, grind .]
lemma isMetricMidpoint_self (x : X) : IsMetricMidpoint x x x := by
  simp [isMetricMidpoint_iff]

/-- By the triangle inequality, $m$ is a metric midpoint of $x$ and $y$ if and only if both
$d(x, m) \le d(x, y) / 2$ and $d(m, y) \le d(x, y) / 2$. -/
lemma isMetricMidpoint_iff_dist_le {x m y : X} :
    IsMetricMidpoint x m y ↔ dist x m ≤ dist x y / 2 ∧ dist m y ≤ dist x y / 2 := by
  rw [isMetricMidpoint_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have htri := dist_triangle x m y
  constructor <;> linarith

/-- A point $m \in X$ is an $\varepsilon$-approximate midpoint of $x$ and $y$ if
$d(x, m) \le d(x, y) / 2 + \varepsilon$ and $d(m, y) \le d(x, y) / 2 + \varepsilon$. -/
def IsApproxMidpoint (ε : ℝ) (x m y : X) : Prop :=
  dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε

/-- Definitional equality for `Metric.IsApproxMidpoint`. -/
lemma isApproxMidpoint_def (ε : ℝ) (x m y : X) :
    IsApproxMidpoint ε x m y =
      (dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε) := by
  rfl

/-- Unfolding equivalence for `Metric.IsApproxMidpoint`. -/
@[grind =]
lemma isApproxMidpoint_iff {ε : ℝ} {x m y : X} :
    IsApproxMidpoint ε x m y ↔
      dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε := by
  rfl

/-- Left-endpoint distance bound for an $\varepsilon$-approximate midpoint. -/
lemma IsApproxMidpoint.dist_left_le {ε : ℝ} {x m y : X} (h : IsApproxMidpoint ε x m y) :
    dist x m ≤ dist x y / 2 + ε :=
  h.1

/-- Right-endpoint distance bound for an $\varepsilon$-approximate midpoint. -/
lemma IsApproxMidpoint.dist_right_le {ε : ℝ} {x m y : X} (h : IsApproxMidpoint ε x m y) :
    dist m y ≤ dist x y / 2 + ε :=
  h.2

/-- A $0$-approximate midpoint is precisely an exact metric midpoint. -/
@[simp, grind =]
lemma isApproxMidpoint_zero_iff {x m y : X} :
    IsApproxMidpoint 0 x m y ↔ IsMetricMidpoint x m y := by
  rw [isApproxMidpoint_iff, add_zero, isMetricMidpoint_iff_dist_le]

/-- Symmetry of `Metric.IsApproxMidpoint` under swapping the outer endpoints. -/
lemma IsApproxMidpoint.symm {ε : ℝ} {x m y : X} (h : IsApproxMidpoint ε x m y) :
    IsApproxMidpoint ε y m x := by
  rw [isApproxMidpoint_iff] at h ⊢
  rw [dist_comm y m, dist_comm m x, dist_comm y x]
  exact ⟨h.2, h.1⟩

/-- Equivalence of `Metric.IsApproxMidpoint ε x m y` and `Metric.IsApproxMidpoint ε y m x`. -/
lemma isApproxMidpoint_comm {ε : ℝ} {x m y : X} :
    IsApproxMidpoint ε x m y ↔ IsApproxMidpoint ε y m x :=
  ⟨IsApproxMidpoint.symm, IsApproxMidpoint.symm⟩

/-- Monotonicity of `Metric.IsApproxMidpoint` in the error tolerance $\varepsilon$. -/
lemma IsApproxMidpoint.mono {ε₁ ε₂ : ℝ} {x m y : X} (h : IsApproxMidpoint ε₁ x m y)
    (hε : ε₁ ≤ ε₂) : IsApproxMidpoint ε₂ x m y :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Every exact metric midpoint is an $\varepsilon$-approximate midpoint for any
$\varepsilon \ge 0$. -/
lemma IsMetricMidpoint.isApproxMidpoint {ε : ℝ} {x m y : X} (h : IsMetricMidpoint x m y)
    (hε : 0 ≤ ε) : IsApproxMidpoint ε x m y :=
  (isApproxMidpoint_zero_iff.2 h).mono hε

/-- Isometries preserve exact metric midpoints. -/
theorem _root_.Isometry.isMetricMidpoint_iff {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) {x m y : X} :
    IsMetricMidpoint (f x) (f m) (f y) ↔ IsMetricMidpoint x m y := by
  simp only [Metric.isMetricMidpoint_iff, hf.dist_eq]

/-- Isometries preserve $\varepsilon$-approximate midpoints. -/
theorem _root_.Isometry.isApproxMidpoint_iff {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) {ε : ℝ} {x m y : X} :
    IsApproxMidpoint ε (f x) (f m) (f y) ↔ IsApproxMidpoint ε x m y := by
  simp only [Metric.isApproxMidpoint_iff, hf.dist_eq]

/-- Along any geodesic segment $\gamma$ from $x$ to $y$, the point $\gamma(1/2)$ is a metric
midpoint of $x$ and $y$. -/
theorem _root_.TauCeti.IsGeodesicSegment.isMetricMidpoint_apply_half {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    IsMetricMidpoint x (γ (1 / 2)) y := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [isMetricMidpoint_iff, hγ.dist_source_apply hmem, hγ.dist_apply_target hmem]
  constructor <;> ring

end PseudoMetricSpace

/-! ### Dyadic Midpoint Recursion in Complete Metric Spaces -/

section DyadicRecursion

private def dyadicStep {X : Type*} (mid : X → X → ℕ → X) (n : ℕ) (g : ℕ → X) (j : ℕ) : X :=
  if j % 2 = 0 then g (j / 2)
  else if j < 2 ^ (n + 1) then mid (g (j / 2)) (g (j / 2 + 1)) n
  else g (2 ^ n)

private lemma dyadicStep_two_mul {X : Type*} (mid : X → X → ℕ → X) (n : ℕ) (g : ℕ → X) (k : ℕ) :
    dyadicStep mid n g (2 * k) = g k := by
  simp [dyadicStep]

private lemma dyadicStep_two_mul_add_one {X : Type*} (mid : X → X → ℕ → X) (n : ℕ) (g : ℕ → X)
    {k : ℕ} (hk : k < 2 ^ n) :
    dyadicStep mid n g (2 * k + 1) = mid (g k) (g (k + 1)) n := by
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hlt : 2 * k + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
  simp [dyadicStep, hodd, hdiv, hlt]

private def dyadicGrid {X : Type*} (x y : X) (mid : X → X → ℕ → X) : ℕ → ℕ → X
  | 0 => fun k ↦ if k = 0 then x else y
  | n + 1 => dyadicStep mid n (dyadicGrid x y mid n)

private lemma dyadicGrid_zero_zero {X : Type*} (x y : X) (mid : X → X → ℕ → X) :
    dyadicGrid x y mid 0 0 = x :=
  rfl

private lemma dyadicGrid_zero_one {X : Type*} (x y : X) (mid : X → X → ℕ → X) :
    dyadicGrid x y mid 0 1 = y :=
  rfl

private lemma dyadicGrid_succ_two_mul {X : Type*} (x y : X) (mid : X → X → ℕ → X) (n k : ℕ) :
    dyadicGrid x y mid (n + 1) (2 * k) = dyadicGrid x y mid n k :=
  dyadicStep_two_mul mid n _ k

private lemma dyadicGrid_succ_two_mul_add_one {X : Type*} (x y : X) (mid : X → X → ℕ → X) (n : ℕ)
    {k : ℕ} (hk : k < 2 ^ n) :
    dyadicGrid x y mid (n + 1) (2 * k + 1) =
      mid (dyadicGrid x y mid n k) (dyadicGrid x y mid n (k + 1)) n :=
  dyadicStep_two_mul_add_one mid n _ hk

private lemma dyadicGrid_zero_at {X : Type*} (x y : X) (mid : X → X → ℕ → X) (n : ℕ) :
    dyadicGrid x y mid n 0 = x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa using (dyadicGrid_succ_two_mul x y mid n 0).trans ih

private lemma dyadicGrid_pow_two_at {X : Type*} (x y : X) (mid : X → X → ℕ → X) (n : ℕ) :
    dyadicGrid x y mid n (2 ^ n) = y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', dyadicGrid_succ_two_mul, ih]

private lemma dyadicGrid_add_pow_mul {X : Type*} (x y : X) (mid : X → X → ℕ → X) (n d k : ℕ) :
    dyadicGrid x y mid (n + d) (2 ^ d * k) = dyadicGrid x y mid n k := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    have hmul : 2 ^ (d + 1) * k = 2 * (2 ^ d * k) := by rw [pow_succ]; ring
    rw [← add_assoc, hmul, dyadicGrid_succ_two_mul, ih]

private lemma dyadicGrid_adj_dist_le {X : Type*} [PseudoMetricSpace X] (x y : X) {η : ℝ}
    {mid : X → X → ℕ → X}
    (hmid : ∀ u v : X, ∀ n : ℕ, IsApproxMidpoint (η / 4 ^ (n + 1)) u (mid u v n) v) :
    ∀ n : ℕ, ∀ k < 2 ^ n,
      dist (dyadicGrid x y mid n k) (dyadicGrid x y mid n (k + 1)) ≤
        (dist x y + η * (1 - (1 / 2 : ℝ) ^ n)) / (2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [dyadicGrid_zero_zero, dyadicGrid_zero_one]
  | succ n ih =>
    intro j hj
    have hpow4 : (4 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ']; ring
    have hbound : ∀ {m : ℕ}, m < 2 ^ n →
        dist (dyadicGrid x y mid n m) (dyadicGrid x y mid n (m + 1)) / 2 + η / 4 ^ (n + 1) ≤
          (dist x y + η * (1 - (1 / 2 : ℝ) ^ (n + 1))) / (2 : ℝ) ^ (n + 1) := by
      intro m hm
      have hstep := ih m hm
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc
        dist (dyadicGrid x y mid n m) (dyadicGrid x y mid n (m + 1)) / 2 + η / 4 ^ (n + 1)
          ≤ ((dist x y + η * (1 - (1 / 2 : ℝ) ^ n)) / (2 : ℝ) ^ n) / 2 +
              η / 4 ^ (n + 1) := by linarith
        _ = (dist x y + η * (1 - (1 / 2 : ℝ) ^ (n + 1))) / (2 : ℝ) ^ (n + 1) := by
          rw [hpow4, one_div_pow, one_div_pow, pow_succ']
          have hp_ne : (2 : ℝ) ^ n ≠ 0 := hp_pos.ne'
          field_simp; ring
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hj; omega
      have happ := hmid (dyadicGrid x y mid n m) (dyadicGrid x y mid n (m + 1)) n
      rw [dyadicGrid_succ_two_mul x y mid n m, dyadicGrid_succ_two_mul_add_one x y mid n hm]
      exact happ.1.trans (hbound hm)
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hj; omega
      have happ := hmid (dyadicGrid x y mid n m) (dyadicGrid x y mid n (m + 1)) n
      have h2 :
          dyadicGrid x y mid (n + 1) (2 * m + 1 + 1) = dyadicGrid x y mid n (m + 1) := by
        simpa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] using
          dyadicGrid_succ_two_mul x y mid n (m + 1)
      rw [dyadicGrid_succ_two_mul_add_one x y mid n hm, h2]
      exact happ.2.trans (hbound hm)

private lemma dist_le_mul_of_adj_le {X : Type*} [PseudoMetricSpace X] {g : ℕ → X} {N : ℕ} {α : ℝ}
    (hadj : ∀ k < N, dist (g k) (g (k + 1)) ≤ α) :
    ∀ {j k : ℕ}, j ≤ N → k ≤ N → dist (g j) (g k) ≤ |(j : ℝ) - (k : ℝ)| * α := by
  have hle : ∀ {j d : ℕ}, j + d ≤ N → dist (g j) (g (j + d)) ≤ (d : ℝ) * α := by
    intro j d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hjd
      calc
        dist (g j) (g (j + (d + 1)))
          ≤ dist (g j) (g (j + d)) + dist (g (j + d)) (g (j + d + 1)) := dist_triangle _ _ _
        _ ≤ (d : ℝ) * α + α := add_le_add (ih (by omega)) (hadj (j + d) (by omega))
        _ = ((d + 1 : ℕ) : ℝ) * α := by push_cast; ring
  intro j k hj hk
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have habs : |(j : ℝ) - ((j + d : ℕ) : ℝ)| = (d : ℝ) := by
      push_cast
      rw [show (j : ℝ) - ((j : ℝ) + (d : ℝ)) = -(d : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs]; exact hle hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    have habs : |((k + d : ℕ) : ℝ) - (k : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [dist_comm, habs]; exact hle hj

private lemma dyadicGrid_dist_le {X : Type*} [PseudoMetricSpace X] (x y : X) {η : ℝ} (hη : 0 ≤ η)
    {mid : X → X → ℕ → X}
    (hmid : ∀ u v : X, ∀ n : ℕ, IsApproxMidpoint (η / 4 ^ (n + 1)) u (mid u v n) v)
    (n : ℕ) {j k : ℕ} (hj : j ≤ 2 ^ n) (hk : k ≤ 2 ^ n) :
    dist (dyadicGrid x y mid n j) (dyadicGrid x y mid n k) ≤
      |(j : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n| * (dist x y + η) := by
  set C := dist x y + η
  have hadj : ∀ m < 2 ^ n,
      dist (dyadicGrid x y mid n m) (dyadicGrid x y mid n (m + 1)) ≤ C / (2 : ℝ) ^ n := by
    intro m hm
    refine (dyadicGrid_adj_dist_le x y hmid n m hm).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    dist (dyadicGrid x y mid n j) (dyadicGrid x y mid n k)
      ≤ |(j : ℝ) - (k : ℝ)| * (C / (2 : ℝ) ^ n) := dist_le_mul_of_adj_le hadj hj hk
    _ = |(j : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n| * C := by
      rw [← sub_div, abs_div, abs_of_pos hp_pos]; ring

private noncomputable def dyadicIdx (n : ℕ) (t : ℝ) : ℕ :=
  min ⌊(2 : ℝ) ^ n * t⌋₊ (2 ^ n)

private lemma dyadicIdx_le_pow (n : ℕ) (t : ℝ) : dyadicIdx n t ≤ 2 ^ n :=
  min_le_right _ _

private lemma dyadicIdx_zero (n : ℕ) : dyadicIdx n 0 = 0 := by
  simp [dyadicIdx]

private lemma dyadicIdx_one (n : ℕ) : dyadicIdx n 1 = 2 ^ n := by
  rw [dyadicIdx, mul_one, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast, min_self]

private lemma abs_dyadicIdx_div_sub_le (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - t| ≤ 1 / (2 : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases le_or_gt ⌊(2 : ℝ) ^ n * t⌋₊ (2 ^ n) with hle | hgt
  · rw [dyadicIdx, min_eq_left hle]
    have h1 : (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * t :=
      Nat.floor_le (mul_nonneg hp_pos.le ht.1)
    have h2 : (2 : ℝ) ^ n * t < (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    have hmul : (t + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * t + 1 := by
      have hp_ne : (2 : ℝ) ^ n ≠ 0 := hp_pos.ne'
      field_simp
    have hmul' : (-(1 / (2 : ℝ) ^ n) + t) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * t - 1 := by
      have hp_ne : (2 : ℝ) ^ n ≠ 0 := hp_pos.ne'
      field_simp; ring
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hp_pos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith
  · have hge : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * t :=
      (Nat.cast_le.2 hgt.le).trans (Nat.floor_le (mul_nonneg hp_pos.le ht.1))
    have ht1 : t = 1 := by
      rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by push_cast; rfl] at hge
      exact le_antisymm ht.2 ((le_mul_iff_one_le_right hp_pos).1 hge)
    subst ht1
    rw [dyadicIdx_one, show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by push_cast; rfl,
      div_self hp_pos.ne', sub_self, abs_zero]
    positivity

private lemma tendsto_dyadicIdx_div {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (dyadicIdx n t : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_pow] at h2
  rw [Real.dist_eq]
  exact (abs_dyadicIdx_div_sub_le n ht).trans_lt h2

/-- Dyadic midpoint recursion in complete metric spaces: if $\eta \ge 0$ and every pair of points
in a complete metric space $X$ admits an $(\eta / 4^{n+1})$-approximate midpoint for all
$n \in \mathbb{N}$, then every pair $x, y \in X$ is joined on $[0, 1]$ by a
$(d(x, y) + \eta)$-Lipschitz curve. -/
theorem exists_lipschitzOnWith_of_approx_midpoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℝ} (hη : 0 ≤ η)
    (hmid : ∀ u v : X, ∀ n : ℕ, ∃ m : X, IsApproxMidpoint (η / 4 ^ (n + 1)) u m v)
    (x y : X) :
    ∃ γ : ℝ → X,
      γ 0 = x ∧ γ 1 = y ∧ LipschitzOnWith (dist x y + η).toNNReal γ (Icc 0 1) := by
  classical
  have : Nonempty X := ⟨x⟩
  choose mid hmid_spec using hmid
  set C := dist x y + η
  have hC : 0 ≤ C := add_nonneg dist_nonneg hη
  let f : ℕ → ℝ → X := fun n t ↦ dyadicGrid x y mid n (dyadicIdx n t)
  have hf_zero : ∀ n, f n 0 = x := fun n ↦ by simp only [f, dyadicIdx_zero, dyadicGrid_zero_at]
  have hf_one : ∀ n, f n 1 = y := fun n ↦ by simp only [f, dyadicIdx_one, dyadicGrid_pow_two_at]
  have hf_cauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (fun n ↦ f n t) := by
    intro t ht
    rw [cauchySeq_iff_le_tendsto_0]
    refine ⟨fun N ↦ 2 * C * (1 / 2 : ℝ) ^ N, fun _ ↦ by positivity, ?_, ?_⟩
    · intro n m N hNn hNm
      wlog hnm : n ≤ m generalizing n m
      · rw [dist_comm]; exact this m n hNm hNn (le_of_not_ge hnm)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hcompat : f n t = dyadicGrid x y mid (n + d) (2 ^ d * dyadicIdx n t) :=
        (dyadicGrid_add_pow_mul x y mid n d (dyadicIdx n t)).symm
      have hk1 : dyadicIdx (n + d) t ≤ 2 ^ (n + d) := dyadicIdx_le_pow _ _
      have hk2 : 2 ^ d * dyadicIdx n t ≤ 2 ^ (n + d) := by
        rw [pow_add, mul_comm (2 ^ n) (2 ^ d)]
        exact Nat.mul_le_mul_left _ (dyadicIdx_le_pow n t)
      change dist (f n t) (f (n + d) t) ≤ 2 * C * (1 / 2 : ℝ) ^ N
      rw [hcompat, dist_comm]
      have hd := dyadicGrid_dist_le x y hη hmid_spec (n + d) hk1 hk2
      have hfrac :
          ((2 ^ d * dyadicIdx n t : ℕ) : ℝ) / (2 : ℝ) ^ (n + d) =
            (dyadicIdx n t : ℝ) / (2 : ℝ) ^ n := by
        push_cast
        rw [pow_add, mul_comm ((2 : ℝ) ^ n) ((2 : ℝ) ^ d)]
        exact mul_div_mul_left _ _ (by positivity)
      rw [hfrac] at hd
      have habs_diff :
          |(dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d) -
              (dyadicIdx n t : ℝ) / (2 : ℝ) ^ n| ≤ 2 / (2 : ℝ) ^ n := by
        have ha := abs_dyadicIdx_div_sub_le (n + d) ht
        have hb := abs_dyadicIdx_div_sub_le n ht
        have hpow_le : 1 / (2 : ℝ) ^ (n + d) ≤ 1 / (2 : ℝ) ^ n :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n d))
        calc
          |(dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d) -
              (dyadicIdx n t : ℝ) / (2 : ℝ) ^ n|
            = |((dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d) - t) -
                ((dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - t)| := by ring_nf
          _ ≤ |(dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d) - t| +
                |(dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - t| := abs_sub _ _
          _ ≤ 1 / (2 : ℝ) ^ (n + d) + 1 / (2 : ℝ) ^ n := add_le_add ha hb
          _ ≤ 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by linarith
          _ = 2 / (2 : ℝ) ^ n := by ring
      have hpowN : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hNn
      calc
        dist (dyadicGrid x y mid (n + d) (dyadicIdx (n + d) t))
            (dyadicGrid x y mid (n + d) (2 ^ d * dyadicIdx n t))
          ≤ (2 / (2 : ℝ) ^ n) * C := hd.trans (mul_le_mul_of_nonneg_right habs_diff hC)
        _ = 2 * C * (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; ring
        _ ≤ 2 * C * (1 / 2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpowN (by positivity)
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 * C)
  let γ : ℝ → X := fun t ↦ if t ∈ Icc (0 : ℝ) 1 then limUnder atTop (fun n ↦ f n t) else x
  have hγ_tendsto : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n t) atTop (𝓝 (γ t)) := by
    intro t ht
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hf_cauchy t ht)
    simp only [γ, ht, ↓reduceIte]
    rwa [hz.limUnder_eq]
  refine ⟨γ, ?_, ?_, ?_⟩
  · have h0 := hγ_tendsto 0 (left_mem_Icc.2 zero_le_one)
    simp only [hf_zero] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · have h1 := hγ_tendsto 1 (right_mem_Icc.2 zero_le_one)
    simp only [hf_one] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal C hC, Real.dist_eq]
    have hdist_lim :
        Tendsto (fun n ↦ dist (f n s) (f n t)) atTop (𝓝 (dist (γ s) (γ t))) :=
      (hγ_tendsto s hs).dist (hγ_tendsto t ht)
    have hrhs_lim :
        Tendsto
          (fun n ↦
            |(dyadicIdx n s : ℝ) / (2 : ℝ) ^ n - (dyadicIdx n t : ℝ) / (2 : ℝ) ^ n| * C)
          atTop (𝓝 (C * |s - t|)) := by
      simpa only [mul_comm] using
        (((tendsto_dyadicIdx_div hs).sub (tendsto_dyadicIdx_div ht)).abs).mul_const C
    exact le_of_tendsto_of_tendsto hdist_lim hrhs_lim
      (Eventually.of_forall fun n ↦
        dyadicGrid_dist_le x y hη hmid_spec n (dyadicIdx_le_pow n s) (dyadicIdx_le_pow n t))

end DyadicRecursion

end Metric

/-! ### Midpoint Characterizations and the Metric Hopf–Rinow Theorem -/

namespace TauCeti

section MidpointCharacterization

private lemma eVariationOn_Icc_zero_one_le_of_lipschitzOnWith {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {C : ℝ}
    (hLip : LipschitzOnWith C.toNNReal γ (Icc 0 1)) :
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal C := by
  have hmaps : MapsTo id (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun _ ht ↦ ht
  have h := hLip.comp_eVariationOn_le hmaps
  rwa [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofNNReal_toNNReal] at h

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Menger–Aronszajn approximate-midpoint characterization of complete length spaces: a complete
metric space $X$ is a length space if and only if every pair of points $x, y \in X$ admits an
$\varepsilon$-approximate midpoint for every $\varepsilon > 0$. -/
theorem isLengthSpace_iff_exists_isApproxMidpoint :
    IsLengthSpace X ↔ ∀ x y : X, ∀ ε > 0, ∃ m : X, Metric.IsApproxMidpoint ε x m y := by
  refine ⟨fun hL x y ε hε ↦ ?_, fun hmid ↦ ?_⟩
  · have := hL
    have hr : dist x y < dist x y + 2 * ε := by linarith
    obtain ⟨f, hf0, hf1, hLip⟩ := IsLengthSpace.exists_lipschitz_path hr
    let tMid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨f tMid, Metric.isApproxMidpoint_iff.2 ⟨?_, ?_⟩⟩
    · have hd := hLip.dist_le_mul 0 tMid
      rw [hf0, Real.coe_toNNReal _ (by positivity)] at hd
      have hdt : dist (0 : I) tMid = 1 / 2 := by
        change |(0 : ℝ) - (1 / 2 : ℝ)| = 1 / 2
        norm_num
      rw [hdt] at hd
      linarith
    · have hd := hLip.dist_le_mul tMid 1
      rw [hf1, Real.coe_toNNReal _ (by positivity)] at hd
      have hdt : dist tMid (1 : I) = 1 / 2 := by
        change |(1 / 2 : ℝ) - (1 : ℝ)| = 1 / 2
        norm_num
      rw [hdt] at hd
      linarith
  · refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · obtain ⟨γ, hγ0, hγ1, hLip⟩ :=
        Metric.exists_lipschitzOnWith_of_approx_midpoint zero_le_one
          (fun u v n ↦ hmid u v (1 / 4 ^ (n + 1)) (by positivity)) x y
      refine ⟨γ, ⟨hLip.continuousOn, hγ0, hγ1⟩, ?_⟩
      exact (eVariationOn_Icc_zero_one_le_of_lipschitzOnWith hLip).trans_lt ENNReal.ofReal_lt_top
    · rw [edist_dist] at hc
      have hcr : 0 < c.toReal := ENNReal.toReal_pos (zero_le.trans_lt hc).ne' hc_top
      have hdist_lt : dist x y < c.toReal := by
        have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hc_top).2 hc
        rwa [ENNReal.toReal_ofReal dist_nonneg] at hlt
      set η := (c.toReal - dist x y) / 2 with hη_def
      have hη : 0 < η := half_pos (sub_pos.2 hdist_lt)
      obtain ⟨γ, hγ0, hγ1, hLip⟩ :=
        Metric.exists_lipschitzOnWith_of_approx_midpoint hη.le
          (fun u v n ↦ hmid u v (η / 4 ^ (n + 1)) (by positivity)) x y
      refine ⟨γ, ⟨hLip.continuousOn, hγ0, hγ1⟩, ?_⟩
      have hvar := eVariationOn_Icc_zero_one_le_of_lipschitzOnWith hLip
      have hlt_c : ENNReal.ofReal (dist x y + η) < c := by
        rw [← ENNReal.ofReal_toReal hc_top]
        refine (ENNReal.ofReal_lt_ofReal_iff hcr).2 ?_
        rw [hη_def]
        linarith
      exact hvar.trans_lt hlt_c

/-- Menger–Aronszajn midpoint characterization of complete geodesic spaces: a complete metric space
$X$ is a geodesic space if and only if every pair of points $x, y \in X$ admits an exact metric
midpoint. -/
theorem isGeodesicSpace_iff_exists_isMetricMidpoint :
    IsGeodesicSpace X ↔ ∀ x y : X, ∃ m : X, Metric.IsMetricMidpoint x m y := by
  refine ⟨fun hG x y ↦ ?_, fun hmid ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    exact ⟨γ (1 / 2), hγ.isMetricMidpoint_apply_half⟩
  · have hmid0 : ∀ u v : X, ∀ n : ℕ,
        ∃ m : X, Metric.IsApproxMidpoint ((0 : ℝ) / 4 ^ (n + 1)) u m v := by
      intro u v n
      obtain ⟨m, hm⟩ := hmid u v
      exact ⟨m, by simpa using hm⟩
    obtain ⟨γ, hγ0, hγ1, hLip⟩ :=
      Metric.exists_lipschitzOnWith_of_approx_midpoint le_rfl hmid0 x y
    refine ⟨γ, isGeodesicSegment_of_dist_le hγ0 hγ1 fun s hs t ht hst ↦ ?_⟩
    have hd := hLip.dist_le_mul s hs t ht
    rw [add_zero, Real.coe_toNNReal _ dist_nonneg, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.2 hst), neg_sub, mul_comm] at hd
    exact hd

end MidpointCharacterization

/-! ### Proper Length Spaces are Geodesic Spaces -/

section ProperLengthGeodesic

/-- Every proper length space is a geodesic space. -/
theorem IsLengthSpace.isGeodesicSpace_of_properSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    [IsLengthSpace X] : IsGeodesicSpace X := by
  rw [isGeodesicSpace_iff_exists_isMetricMidpoint]
  intro x y
  have hex : ∀ k : ℕ, ∃ m : X, Metric.IsApproxMidpoint (1 / ((k : ℝ) + 1)) x m y := fun k ↦
    (isLengthSpace_iff_exists_isApproxMidpoint.1 ‹_›) x y (1 / ((k : ℝ) + 1)) (by positivity)
  choose m hm using hex
  have hm_ball : ∀ k : ℕ, m k ∈ Metric.closedBall x (dist x y / 2 + 1) := by
    intro k
    rw [Metric.mem_closedBall, dist_comm]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith [(hm k).dist_left_le]
  obtain ⟨z, _, φ, hφ, hz⟩ :=
    (isCompact_closedBall x (dist x y / 2 + 1)).tendsto_subseq hm_ball
  have hinv_zero : Tendsto (fun j : ℕ ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)).inv_tendsto_atTop.congr
      fun _ ↦ (one_div _).symm
  have hd_left : dist x z ≤ dist x y / 2 := by
    have hlim1 : Tendsto (fun j ↦ dist x (m (φ j))) atTop (𝓝 (dist x z)) :=
      tendsto_const_nhds.dist hz
    have hlim2 : Tendsto (fun j ↦ dist x y / 2 + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (dist x y / 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
    exact le_of_tendsto_of_tendsto hlim1 hlim2
      (Eventually.of_forall fun j ↦ (hm (φ j)).dist_left_le)
  have hd_right : dist z y ≤ dist x y / 2 := by
    have hlim1 : Tendsto (fun j ↦ dist (m (φ j)) y) atTop (𝓝 (dist z y)) :=
      hz.dist tendsto_const_nhds
    have hlim2 : Tendsto (fun j ↦ dist x y / 2 + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (dist x y / 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
    exact le_of_tendsto_of_tendsto hlim1 hlim2
      (Eventually.of_forall fun j ↦ (hm (φ j)).dist_right_le)
  exact ⟨z, Metric.isMetricMidpoint_iff_dist_le.2 ⟨hd_left, hd_right⟩⟩

end ProperLengthGeodesic

/-! ### Metric Hopf–Rinow–Cohn-Vossen Theorem -/

section HopfRinow

private lemma exists_pos_isCompact_closedBall {X : Type*} [PseudoMetricSpace X]
    [LocallyCompactSpace X] (x : X) :
    ∃ r > 0, IsCompact (Metric.closedBall x r) := by
  obtain ⟨K, hK_nhds, _, hK_comp⟩ :=
    LocallyCompactSpace.local_compact_nhds x Set.univ Filter.univ_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hK_nhds
  exact ⟨r, hr_pos, hK_comp.of_isClosed_subset Metric.isClosed_closedBall hr_sub⟩

private lemma isCompact_closedBall_csSup {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsLengthSpace X] (x₀ : X) {S : Set ℝ}
    (hS_def : S = {r : ℝ | 0 < r ∧ IsCompact (Metric.closedBall x₀ r)})
    (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) :
    IsCompact (Metric.closedBall x₀ (sSup S)) := by
  set R := sSup S
  obtain ⟨r₀, hr₀S⟩ := hS_ne
  have hr₀_pos : 0 < r₀ := by rw [hS_def, Set.mem_ofPred_eq] at hr₀S; exact hr₀S.1
  have hR_pos : 0 < R := hr₀_pos.trans_le (le_csSup hS_bdd hr₀S)
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.2 fun ε hε ↦ ?_, Metric.isClosed_closedBall.isComplete⟩
  set δ := min (ε / 3) (R / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hR_pos)
  have hδ_eps : 3 * δ ≤ ε := by linarith [min_le_left (ε / 3) (R / 2)]
  have hδ_R : δ ≤ R / 2 := min_le_right _ _
  obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ (sub_lt_self R hδ_pos)
  have hs_comp : IsCompact (Metric.closedBall x₀ s) := by
    rw [hS_def, Set.mem_ofPred_eq] at hsS; exact hsS.2
  have hsub_comp : IsCompact (Metric.closedBall x₀ (R - δ)) :=
    hs_comp.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall hs_gt.le)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 hsub_comp.totallyBounded δ hδ_pos
  refine ⟨t, ht_fin, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm] at hy
  rcases le_or_gt (dist x₀ y) (R - δ) with hy_in | hy_out
  · have hy_mem : y ∈ Metric.closedBall x₀ (R - δ) := by
      rwa [Metric.mem_closedBall, dist_comm]
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht_cov hy_mem)
    exact mem_iUnion₂.2 ⟨z, hzt, Metric.ball_subset_ball (by linarith) hyz⟩
  · set L' := R + δ / 2 with hL'_def
    have hL'_pos : 0 < L' := by positivity
    have hdist_lt : dist x₀ y < L' := by rw [hL'_def]; linarith
    obtain ⟨f, hf0, hf1, hLip⟩ := IsLengthSpace.exists_lipschitz_path hdist_lt
    set tStar : ℝ := (R - δ) / L'
    have htStar_I : tStar ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hL'_pos.le, (div_le_one hL'_pos).2 (by rw [hL'_def]; linarith)⟩
    let uStar : I := ⟨tStar, htStar_I⟩
    have hd0 : dist x₀ (f uStar) ≤ R - δ := by
      have hd := hLip.dist_le_mul 0 uStar
      rw [hf0, Real.coe_toNNReal _ hL'_pos.le] at hd
      have hdu : dist (0 : I) uStar = tStar := by
        change |(0 : ℝ) - tStar| = tStar
        rw [zero_sub, abs_neg, abs_of_nonneg htStar_I.1]
      rw [hdu] at hd
      have hmul : L' * tStar = R - δ := mul_div_cancel₀ _ hL'_pos.ne'
      linarith
    have hd1 : dist (f uStar) y ≤ 3 * δ / 2 := by
      have hd := hLip.dist_le_mul uStar 1
      rw [hf1, Real.coe_toNNReal _ hL'_pos.le] at hd
      have hdu : dist uStar (1 : I) = 1 - tStar := by
        change |tStar - (1 : ℝ)| = 1 - tStar
        rw [abs_of_nonpos (sub_nonpos.2 htStar_I.2), neg_sub]
      rw [hdu] at hd
      have hmul : L' * (1 - tStar) = 3 * δ / 2 := by
        simp only [tStar, L']
        have hL'_ne : R + δ / 2 ≠ 0 := hL'_pos.ne'
        field_simp; ring
      linarith
    have hf_mem : f uStar ∈ Metric.closedBall x₀ (R - δ) := by
      rwa [Metric.mem_closedBall, dist_comm]
    obtain ⟨z, hzt, hfz⟩ := mem_iUnion₂.1 (ht_cov hf_mem)
    refine mem_iUnion₂.2 ⟨z, hzt, Metric.mem_ball.2 ?_⟩
    rw [Metric.mem_ball] at hfz
    have htri : dist y z ≤ dist y (f uStar) + dist (f uStar) z := dist_triangle _ _ _
    rw [dist_comm y (f uStar)] at htri
    linarith

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
  [IsLengthSpace X]

/-- First part of the metric Hopf–Rinow–Cohn-Vossen theorem: every complete, locally compact
length space is proper. -/
theorem IsLengthSpace.properSpace_of_locallyCompactSpace : ProperSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    set S : Set ℝ := {r : ℝ | 0 < r ∧ IsCompact (Metric.closedBall x₀ r)} with hS_def
    obtain ⟨r₀, hr₀_pos, hr₀_comp⟩ := exists_pos_isCompact_closedBall x₀
    have hr₀S : r₀ ∈ S := ⟨hr₀_pos, hr₀_comp⟩
    have hnot_bdd : ¬ BddAbove S := by
      intro hS_bdd
      set R := sSup S
      have hR_pos : 0 < R := hr₀_pos.trans_le (le_csSup hS_bdd hr₀S)
      have hR_comp : IsCompact (Metric.closedBall x₀ R) :=
        isCompact_closedBall_csSup x₀ hS_def ⟨r₀, hr₀S⟩ hS_bdd
      have hloc : ∀ w : X, ∃ ρ > 0, IsCompact (Metric.closedBall w (2 * ρ)) := by
        intro w
        obtain ⟨r, hr_pos, hr_comp⟩ := exists_pos_isCompact_closedBall w
        exact ⟨r / 2, half_pos hr_pos,
          by rwa [mul_div_cancel₀ r (two_ne_zero : (2 : ℝ) ≠ 0)]⟩
      choose ρ hρ_pos hρ_comp using hloc
      obtain ⟨F, -, hF_cov⟩ := hR_comp.elim_nhds_subcover (fun w ↦ Metric.ball w (ρ w))
        fun w _ ↦ Metric.ball_mem_nhds w (hρ_pos w)
      have hF_ne : F.Nonempty := by
        by_contra hF_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hF_emp
        have hx₀_in : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR_pos.le
        have := hF_cov hx₀_in
        simp [hF_emp] at this
      let η : ℝ := F.inf' hF_ne ρ
      have hη_pos : 0 < η := (Finset.lt_inf'_iff hF_ne).2 fun w _ ↦ hρ_pos w
      have hη_le : ∀ w ∈ F, η ≤ ρ w := fun w hw ↦ Finset.inf'_le ρ hw
      have hsub_union :
          Metric.closedBall x₀ (R + η / 3) ⊆ ⋃ w ∈ F, Metric.closedBall w (2 * ρ w) := by
        intro y hy
        rw [Metric.mem_closedBall, dist_comm] at hy
        rcases le_or_gt (dist x₀ y) R with hy_in | hy_out
        · have hy_mem : y ∈ Metric.closedBall x₀ R := by
            rwa [Metric.mem_closedBall, dist_comm]
          obtain ⟨w, hwF, hyw⟩ := mem_iUnion₂.1 (hF_cov hy_mem)
          refine mem_iUnion₂.2 ⟨w, hwF, ?_⟩
          exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hρ_pos w]) hyw)
        · set L'' := R + 2 * η / 3 with hL''_def
          have hL''_pos : 0 < L'' := by positivity
          have hdist_lt : dist x₀ y < L'' := by rw [hL''_def]; linarith
          obtain ⟨g, hg0, hg1, hLip⟩ := IsLengthSpace.exists_lipschitz_path hdist_lt
          set uStar : ℝ := R / L''
          have huStar_I : uStar ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hR_pos.le hL''_pos.le,
              (div_le_one hL''_pos).2 (by rw [hL''_def]; linarith)⟩
          let vStar : I := ⟨uStar, huStar_I⟩
          have hd0 : dist x₀ (g vStar) ≤ R := by
            have hd := hLip.dist_le_mul 0 vStar
            rw [hg0, Real.coe_toNNReal _ hL''_pos.le] at hd
            have hdv : dist (0 : I) vStar = uStar := by
              change |(0 : ℝ) - uStar| = uStar
              rw [zero_sub, abs_neg, abs_of_nonneg huStar_I.1]
            rw [hdv] at hd
            have hmul : L'' * uStar = R := mul_div_cancel₀ _ hL''_pos.ne'
            linarith
          have hd1 : dist (g vStar) y ≤ 2 * η / 3 := by
            have hd := hLip.dist_le_mul vStar 1
            rw [hg1, Real.coe_toNNReal _ hL''_pos.le] at hd
            have hdv : dist vStar (1 : I) = 1 - uStar := by
              change |uStar - (1 : ℝ)| = 1 - uStar
              rw [abs_of_nonpos (sub_nonpos.2 huStar_I.2), neg_sub]
            rw [hdv] at hd
            have hmul : L'' * (1 - uStar) = 2 * η / 3 := by
              simp only [uStar, L'']
              have hL''_ne : R + 2 * η / 3 ≠ 0 := hL''_pos.ne'
              field_simp; ring
            linarith
          have hg_mem : g vStar ∈ Metric.closedBall x₀ R := by
            rwa [Metric.mem_closedBall, dist_comm]
          obtain ⟨w, hwF, hgw⟩ := mem_iUnion₂.1 (hF_cov hg_mem)
          refine mem_iUnion₂.2 ⟨w, hwF, Metric.mem_closedBall.2 ?_⟩
          rw [Metric.mem_ball] at hgw
          have htri : dist y w ≤ dist y (g vStar) + dist (g vStar) w := dist_triangle _ _ _
          rw [dist_comm y (g vStar)] at htri
          linarith [hη_le w hwF, hρ_pos w]
      have hunion_comp : IsCompact (⋃ w ∈ F, Metric.closedBall w (2 * ρ w)) :=
        F.finite_toSet.isCompact_biUnion fun w _ ↦ hρ_comp w
      have hbig_comp : IsCompact (Metric.closedBall x₀ (R + η / 3)) :=
        hunion_comp.of_isClosed_subset Metric.isClosed_closedBall hsub_union
      have hmem_S : R + η / 3 ∈ S := ⟨by positivity, hbig_comp⟩
      have hle_R : R + η / 3 ≤ R := le_csSup hS_bdd hmem_S
      linarith
    refine ⟨fun x r ↦ ?_⟩
    obtain ⟨s, hsS, hs_gt⟩ := not_bddAbove_iff.1 hnot_bdd (r + dist x x₀)
    have hs_comp : IsCompact (Metric.closedBall x₀ s) := hsS.2
    exact hs_comp.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall' hs_gt.le)
  · refine ⟨fun x _ ↦ (hne ⟨x⟩).elim⟩

/-- Metric Hopf–Rinow–Cohn-Vossen theorem: every complete, locally compact length space is both
proper and a geodesic space. -/
theorem IsLengthSpace.hopf_rinow : ProperSpace X ∧ IsGeodesicSpace X := by
  have hp : ProperSpace X := IsLengthSpace.properSpace_of_locallyCompactSpace
  exact ⟨hp, IsLengthSpace.isGeodesicSpace_of_properSpace⟩

end HopfRinow

end TauCeti
