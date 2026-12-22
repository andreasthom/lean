/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/GeometricGroupTheory/RoughlyGeodesic.lean
Selected declarations and reduced imports.
-/
module

public import NonSofic.PaperLib.Topology.MetricSpace.QuasiIsometry

@[expose] public section

namespace Metric

private lemma exists_lt_of_zero_of_not {P : ℕ → Prop} (N : ℕ) (h0 : P 0) (hN : ¬ P N) :
    ∃ i < N, P i ∧ ¬ P (i + 1) := by
  by_contra! hall
  have hind : ∀ i ≤ N, P i := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih => exact fun hi ↦ hall i (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))
  exact hN (hind N le_rfl)

private lemma le_mul_of_inv_mul_le {L x y : ℝ} (hL : 0 < L) (h : L⁻¹ * x ≤ y) : x ≤ L * y := by
  have hmul := mul_le_mul_of_nonneg_left h hL.le
  rwa [mul_inv_cancel_left₀ hL.ne'] at hmul

section RoughGeodesicAndElementary

/-- A pseudometric space $X$ is $c$-roughly geodesic ($c \in \mathbb{R}$) if $0 \le c$ and every
$x, y \in X$ can be joined by $\gamma : \{0, \dots, N\} \to X$ with $\gamma(0) = x$,
$\gamma(N) = y$, and $|(j - i) - \mathrm{dist}(\gamma(i), \gamma(j))| \le c$ for
$0 \le i \le j \le N$. -/
def IsRoughlyGeodesicWith (c : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ c ∧ ∀ x y : X, ∃ (N : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ N = y ∧
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c

/-- Equational unfolding of `Metric.IsRoughlyGeodesicWith`. -/
theorem isRoughlyGeodesicWith_def (c : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsRoughlyGeodesicWith c X =
      (0 ≤ c ∧ ∀ x y : X, ∃ (N : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ N = y ∧
        ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) := rfl

/-- Logical characterization of `Metric.IsRoughlyGeodesicWith`. -/
@[grind =]
theorem isRoughlyGeodesicWith_iff {c : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsRoughlyGeodesicWith c X ↔
      0 ≤ c ∧ ∀ x y : X, ∃ (N : ℕ) (γ : ℕ → X), γ 0 = x ∧ γ N = y ∧
        ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c := Iff.rfl

/-- Nonnegativity $0 \le c$ of the roughness constant of a $c$-roughly geodesic space. -/
theorem IsRoughlyGeodesicWith.nonneg {c : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRoughlyGeodesicWith c X) : 0 ≤ c := h.1

/-- Monotonicity of `Metric.IsRoughlyGeodesicWith` in the additive roughness constant $c$. -/
theorem IsRoughlyGeodesicWith.mono {c c' : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRoughlyGeodesicWith c X) (hc : c ≤ c') : IsRoughlyGeodesicWith c' X :=
  ⟨h.1.trans hc, fun x y ↦
    let ⟨N, γ, h0, hN, hγ⟩ := h.2 x y
    ⟨N, γ, h0, hN, fun _ _ hij hjN ↦ (hγ hij hjN).trans hc⟩⟩

/-- Mixin class asserting that $X$ is $c$-roughly geodesic for some $c \in \mathbb{R}$. -/
class IsRoughlyGeodesic (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a rough-geodesicity constant $c \in \mathbb{R}$ for $X$. -/
  exists_isRoughlyGeodesicWith : ∃ c : ℝ, IsRoughlyGeodesicWith c X

/-- Logical characterization of `Metric.IsRoughlyGeodesic`. -/
@[grind =]
theorem isRoughlyGeodesic_iff {X : Type*} [PseudoMetricSpace X] :
    IsRoughlyGeodesic X ↔ ∃ c : ℝ, IsRoughlyGeodesicWith c X :=
  ⟨fun h ↦ h.exists_isRoughlyGeodesicWith, fun h ↦ ⟨h⟩⟩

/-- Every $c$-roughly geodesic pseudometric space is roughly geodesic. -/
theorem IsRoughlyGeodesicWith.isRoughlyGeodesic {c : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRoughlyGeodesicWith c X) : IsRoughlyGeodesic X := ⟨⟨c, h⟩⟩

end RoughGeodesicAndElementary
section MorseAndHyperbolicityInvariance

/-- Dyadic chain Gromov-product bound: in a $\delta$-hyperbolic pseudometric space $Y$, for any
basepoint $w \in Y$ and any finite chain $z_0, \dots, z_m \in Y$ of length $1 \le m \le 2^k$ whose
consecutive Gromov products satisfy $M \le (z_i \mid z_{i+1})_w$ for all $0 \le i < m$, one has
$M - k \delta \le (z_0 \mid z_m)_w$. -/
theorem IsGromovHyperbolicWith.le_gromovProduct_of_chain {δ : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) (w : Y) (z : ℕ → Y) :
    ∀ {k m : ℕ}, 1 ≤ m → m ≤ 2 ^ k → ∀ {M : ℝ},
      (∀ i : ℕ, i < m → M ≤ gromovProduct w (z i) (z (i + 1))) →
      M - (k : ℝ) * δ ≤ gromovProduct w (z 0) (z m)
  | 0, m, hm1, hmk, _, hM => by
    obtain rfl : m = 1 := by omega
    simpa using hM 0 Nat.zero_lt_one
  | k + 1, m, hm1, hmk, M, hM => by
    by_cases hle : m ≤ 2 ^ k
    · have ih := hY.le_gromovProduct_of_chain w z hm1 hle hM
      push_cast; linarith [hY.nonneg]
    · let p : ℕ := 2 ^ k
      have hp_two : 2 ^ (k + 1) = p + p := by simp only [p, Nat.pow_succ]; omega
      have hmp_le : m - p ≤ 2 ^ k := by omega
      have ih₁ := hY.le_gromovProduct_of_chain w z Nat.one_le_two_pow (le_refl (2 ^ k))
        (fun i hi ↦ hM i (hi.trans_le (Nat.le_of_not_ge hle)))
      have ih₂ := hY.le_gromovProduct_of_chain w (fun i ↦ z (p + i)) (by omega) hmp_le
        (fun i hi ↦ by simpa only [Nat.add_assoc] using hM (p + i) (by omega))
      rw [Nat.add_zero, show p + (m - p) = m by omega] at ih₂
      have hgp := hY.le_gromovProduct w (z 0) (z p) (z m)
      have hmin := le_min ih₁ ih₂
      push_cast; linarith

private lemma exists_pow_two_sandwich : ∀ {m : ℕ}, 1 ≤ m → ∃ k : ℕ, m ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * m
  | 0, hm => by omega
  | 1, _ => ⟨0, le_rfl, by omega⟩
  | m + 2, _ => by
    obtain ⟨k, hk₁, hk₂⟩ := exists_pow_two_sandwich (m := m + 1) (by omega)
    by_cases hle : m + 2 ≤ 2 ^ k
    · exact ⟨k, hle, by omega⟩
    · have heq : 2 ^ k = m + 1 := by omega
      exact ⟨k + 1, by rw [Nat.pow_succ, heq]; omega, by rw [Nat.pow_succ, heq]; omega⟩

private lemma nat_cast_sq_le_four_mul_two_pow : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k
  | 0 | 1 | 2 | 3 => by norm_num
  | k + 4 =>
    calc ((k + 4 : ℕ) : ℝ) ^ 2
      _ ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ 2 * (4 * (2 : ℝ) ^ (k + 3)) := by linarith [nat_cast_sq_le_four_mul_two_pow (k + 3)]
      _ = 4 * (2 : ℝ) ^ (k + 4) := by rw [pow_succ]; ring

/-- Discrete Morse stability of quasi-geodesics in a Gromov $\delta$-hyperbolic pseudometric space:
given $\delta \ge 0$, $c \ge 0$, $L \ge 1$, and $C \ge 0$, there exists $H \ge 0$ such that for
every discrete $c$-rough geodesic $\alpha : \{0, \dots, N\} \to Y$ and every discrete
$(L, C)$-quasi-geodesic $\beta : \{0, \dots, M\} \to Y$ with $\alpha(0) = \beta(0)$ and
$\alpha(N) = \beta(M)$, every $\alpha(t)$ ($t \le N$) lies within distance $H$ of
$\{\beta(0), \dots, \beta(M)\}$. -/
theorem IsGromovHyperbolicWith.exists_morse_bound {δ : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) {c L C : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (N M : ℕ) (α β : ℕ → Y),
      α 0 = β 0 → α N = β M →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (α i) (α j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ M →
        L⁻¹ * ((j : ℝ) - (i : ℝ)) - C ≤ dist (β i) (β j) ∧
          dist (β i) (β j) ≤ L * ((j : ℝ) - (i : ℝ)) + C) →
      ∀ t : ℕ, t ≤ N → ∃ s : ℕ, s ≤ M ∧ dist (α t) (β s) ≤ H := by
  have hδ : 0 ≤ δ := hY.nonneg
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  let A₀ : ℝ := (3 / 2) * c + (1 / 2) * (L + C) + 2 * δ
  have hA₀ : A₀ = (3 / 2) * c + (1 / 2) * (L + C) + 2 * δ := rfl
  let P : ℝ := 2 * L * (6 * A₀ + 3 * c + C + 2)
  let Q : ℝ := 12 * L * δ
  let H : ℝ := max 1 (A₀ + (4 * P + 4 * Q + 1) * δ)
  obtain ⟨hP, hQ⟩ : 0 ≤ P ∧ 0 ≤ Q := ⟨by positivity, by positivity⟩
  refine ⟨H, le_max_of_le_left zero_le_one, fun N M α β h0 hNM hα hβ t ht ↦ ?_⟩
  have hM_ne : (Finset.range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  have hN_ne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let dβ : ℕ → ℝ := fun u ↦ (Finset.range (M + 1)).inf' hM_ne (fun s ↦ dist (α u) (β s))
  have hdβ_le : ∀ u s, s ≤ M → dβ u ≤ dist (α u) (β s) := fun u s hs ↦
    Finset.inf'_le _ (Finset.mem_range.mpr (show s < M + 1 by omega))
  have hdβ_att : ∀ u, ∃ s ≤ M, dist (α u) (β s) = dβ u := fun u ↦ by
    obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_inf' hM_ne (fun s ↦ dist (α u) (β s))
    exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hseq.symm⟩
  let D : ℝ := (Finset.range (N + 1)).sup' hN_ne dβ
  have hdβ_le_D : ∀ u ≤ N, dβ u ≤ D := fun u hu ↦
    Finset.le_sup' dβ (Finset.mem_range.mpr (show u < N + 1 by omega))
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup' hN_ne dβ
  have ht₀N : t₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₀_mem)
  obtain ⟨s_t, hstM, hst_eq⟩ := hdβ_att t
  suffices hDH : D ≤ H from ⟨s_t, hstM, (hst_eq.le.trans (hdβ_le_D t ht)).trans hDH⟩
  by_cases hD1 : D ≤ max 1 A₀
  · exact hD1.trans (max_le (le_max_left _ _) (le_max_of_le_right (by nlinarith)))
  push Not at hD1
  have hD_pos : 0 < D := zero_lt_one.trans (max_lt_iff.mp hD1).1
  have hD_gt_A₀ : A₀ < D := (max_lt_iff.mp hD1).2
  have hw_le : ∀ s ≤ M, D ≤ dist (α t₀) (β s) := fun s hs ↦ ht₀_eq.trans_le (hdβ_le t₀ s hs)
  let r : ℕ := ⌈2 * D + c⌉₊
  have hr_lo : 2 * D + c ≤ (r : ℝ) := Nat.le_ceil _
  have hr_hi : (r : ℝ) < 2 * D + c + 1 := Nat.ceil_lt_add_one (by positivity)
  let t₁ : ℕ := t₀ - r; let t₂ : ℕ := min N (t₀ + r)
  have ht₁_le : t₁ ≤ t₀ := Nat.sub_le t₀ r
  have ht₀_le₂ : t₀ ≤ t₂ := le_min ht₀N (Nat.le_add_right t₀ r)
  have ht₂N : t₂ ≤ N := min_le_left N (t₀ + r)
  have hgp_α : gromovProduct (α t₀) (α t₁) (α t₂) ≤ (3 / 2) * c := by
    linarith [(abs_sub_le_iff.mp (hα ht₁_le ht₀N)).2, (abs_sub_le_iff.mp (hα ht₀_le₂ ht₂N)).2,
      (abs_sub_le_iff.mp (hα (ht₁_le.trans ht₀_le₂) ht₂N)).1,
      gromovProduct_eq (α t₀) (α t₁) (α t₂), dist_comm (α t₀) (α t₁)]
  have hs₁_ex : ∃ s₁ ≤ M, dist (α t₁) (β s₁) ≤ D ∧ D ≤ gromovProduct (α t₀) (α t₁) (β s₁) := by
    by_cases ht₁0 : t₁ = 0
    · refine ⟨0, Nat.zero_le M, by rw [ht₁0, h0, dist_self]; exact hD_pos.le, ?_⟩
      rw [ht₁0, h0, gromovProduct_self]; exact hw_le 0 (Nat.zero_le M)
    · obtain ⟨s₁, hs₁M, hs₁_eq⟩ := hdβ_att t₁
      have hs₁D := hs₁_eq.le.trans (hdβ_le_D t₁ (ht₁_le.trans ht₀N))
      have hr_t₀ : r ≤ t₀ := by simp only [t₁] at ht₁0; omega
      have hsub : (t₀ : ℝ) - (t₁ : ℝ) = (r : ℝ) := by simp only [t₁]; rw [Nat.cast_sub hr_t₀]; ring
      have hd_wt₁ : 2 * D ≤ dist (α t₀) (α t₁) := by
        linarith [(abs_sub_le_iff.mp (hα ht₁_le ht₀N)).1, dist_comm (α t₀) (α t₁)]
      exact ⟨s₁, hs₁M, hs₁D, by linarith [gromovProduct_eq (α t₀) (α t₁) (β s₁), hw_le s₁ hs₁M]⟩
  have hs₂_ex : ∃ s₂ ≤ M, dist (α t₂) (β s₂) ≤ D ∧ D ≤ gromovProduct (α t₀) (α t₂) (β s₂) := by
    by_cases ht₂eq : t₂ = N
    · refine ⟨M, le_rfl, by rw [ht₂eq, hNM, dist_self]; exact hD_pos.le, ?_⟩
      rw [ht₂eq, hNM, gromovProduct_self]; exact hw_le M le_rfl
    · obtain ⟨s₂, hs₂M, hs₂_eq⟩ := hdβ_att t₂
      have hs₂D := hs₂_eq.le.trans (hdβ_le_D t₂ ht₂N)
      have ht₂_val : t₂ = t₀ + r := by simp only [t₂] at ht₂eq ⊢; omega
      have hsub : (t₂ : ℝ) - (t₀ : ℝ) = (r : ℝ) := by rw [ht₂_val]; push_cast; ring
      have hd_wt₂ : 2 * D ≤ dist (α t₀) (α t₂) := by
        linarith [(abs_sub_le_iff.mp (hα ht₀_le₂ ht₂N)).1]
      exact ⟨s₂, hs₂M, hs₂D, by linarith [gromovProduct_eq (α t₀) (α t₂) (β s₂), hw_le s₂ hs₂M]⟩
  obtain ⟨s₁, hs₁M, hd_s₁, hgp_s₁⟩ := hs₁_ex
  obtain ⟨s₂, hs₂M, hd_s₂, hgp_s₂⟩ := hs₂_ex
  have hgp_β : gromovProduct (α t₀) (β s₁) (β s₂) ≤ (3 / 2) * c + 2 * δ := by
    have hstep1 := hY.le_gromovProduct (α t₀) (α t₁) (β s₁) (α t₂)
    have hstep2 := hY.le_gromovProduct (α t₀) (β s₁) (β s₂) (α t₂)
    rw [gromovProduct_comm (α t₀) (β s₂) (α t₂)] at hstep2
    have h_mid : gromovProduct (α t₀) (β s₁) (α t₂) ≤ (3 / 2) * c + δ := by
      rw [sub_le_iff_le_add, min_le_iff] at hstep1; rcases hstep1 with h1 | h2 <;> linarith
    rw [sub_le_iff_le_add, min_le_iff] at hstep2; rcases hstep2 with h1 | h2 <;> linarith
  let a : ℕ := min s₁ s₂; let b : ℕ := max s₁ s₂
  have hab_le : a ≤ b := min_le_max; have hbM : b ≤ M := max_le hs₁M hs₂M
  have hgp_ab : gromovProduct (α t₀) (β a) (β b) ≤ (3 / 2) * c + 2 * δ := by
    rcases le_total s₁ s₂ with hle | hle
    · simpa [a, b, min_eq_left hle, max_eq_right hle] using hgp_β
    · simpa [a, b, min_eq_right hle, max_eq_left hle, gromovProduct_comm] using hgp_β
  have hab_lt : a < b := by
    by_contra h_not_lt
    have heq : a = b := by omega
    rw [← heq, gromovProduct_self] at hgp_ab
    linarith [hw_le a (hab_le.trans hbM)]
  let m : ℕ := b - a
  have hm1 : 1 ≤ m := by omega
  have hm_bound : (m : ℝ) ≤ L * (6 * D + 3 * c + C + 2) := by
    have ht₂t₁_le : (t₂ : ℝ) - (t₁ : ℝ) ≤ 2 * (r : ℝ) := by
      have h1 : (t₂ : ℝ) ≤ (t₀ : ℝ) + (r : ℝ) := by exact_mod_cast min_le_right N (t₀ + r)
      have h2 : (t₀ : ℝ) - (r : ℝ) ≤ (t₁ : ℝ) := by
        by_cases h : r ≤ t₀
        · exact (Nat.cast_sub h).ge
        · have : (t₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (not_le.mp h).le
          linarith [(Nat.cast_nonneg t₁ : (0 : ℝ) ≤ t₁)]
      linarith
    have hd_ab : dist (β a) (β b) ≤ 6 * D + 3 * c + 2 := by
      have hd_eq : dist (β a) (β b) = dist (β s₁) (β s₂) := by
        rcases le_total s₁ s₂ with hle | hle
        · simp [a, b, min_eq_left hle, max_eq_right hle]
        · simp [a, b, min_eq_right hle, max_eq_left hle, dist_comm]
      rw [hd_eq]
      linarith [dist_triangle4 (β s₁) (α t₁) (α t₂) (β s₂), dist_comm (β s₁) (α t₁),
        (abs_sub_le_iff.mp (hα (ht₁_le.trans ht₀_le₂) ht₂N)).2]
    have hβ_lo := (hβ hab_le hbM).1
    rw [← Nat.cast_sub hab_le] at hβ_lo
    exact le_mul_of_inv_mul_le hL_pos (by linarith)
  obtain ⟨k, hmk, hk2m⟩ := exists_pow_two_sandwich hm1
  have hchain := hY.le_gromovProduct_of_chain (α t₀) (fun i ↦ β (a + i)) hm1 hmk
    (M := D - (1 / 2) * (L + C)) fun i hi ↦ by
      rw [← Nat.add_assoc]
      have hiM : a + i + 1 ≤ M := by omega
      have h := (hβ (Nat.le_succ (a + i)) hiM).2; push_cast at h
      linarith [hw_le (a + i) (by omega), hw_le (a + i + 1) hiM,
        gromovProduct_eq (α t₀) (β (a + i)) (β (a + i + 1))]
  rw [Nat.add_zero, show a + m = b by omega] at hchain
  have hD_k : D ≤ A₀ + (k : ℝ) * δ := by linarith
  have hpow_k : (2 : ℝ) ^ k ≤ P + Q * (k : ℝ) := by
    have hk_real : (2 : ℝ) ^ k ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
    have h2m : 2 * (m : ℝ) ≤ 2 * L * (6 * (A₀ + (k : ℝ) * δ) + 3 * c + C + 2) := by nlinarith
    linarith [show 2 * L * (6 * (A₀ + (k : ℝ) * δ) + 3 * c + C + 2) = P + Q * (k : ℝ) by ring]
  have hk_le : (k : ℝ) ≤ 4 * P + 4 * Q + 1 := by
    have hk_sq : (k : ℝ) ^ 2 ≤ 4 * P + 4 * Q * (k : ℝ) := by
      linarith [nat_cast_sq_le_four_mul_two_pow k]
    by_contra! hgt
    nlinarith [show 1 ≤ (k : ℝ) by linarith, show 4 * P + 1 ≤ (k : ℝ) - 4 * Q by linarith]
  exact (hD_k.trans (add_le_add_right (mul_le_mul_of_nonneg_right hk_le hδ) A₀)).trans
    (le_max_right _ _)

private lemma exists_hausdorff_morse_bound {δ : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) {c L C : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ H' : ℝ, 0 ≤ H' ∧ ∀ (N M : ℕ) (α β : ℕ → Y),
      α 0 = β 0 → α N = β M →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (α i) (α j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ M →
        L⁻¹ * ((j : ℝ) - (i : ℝ)) - C ≤ dist (β i) (β j) ∧
          dist (β i) (β j) ≤ L * ((j : ℝ) - (i : ℝ)) + C) →
      (∀ t ≤ N, ∃ s ≤ M, dist (α t) (β s) ≤ H') ∧
        (∀ s ≤ M, ∃ t ≤ N, dist (β s) (α t) ≤ H') := by
  obtain ⟨H, hH, hmorse⟩ := hY.exists_morse_bound hc hL hC
  let J : ℝ := L * (2 * H + c + C + 1); let H' : ℝ := H + L * J + C
  have hJ : 0 ≤ J := by positivity
  have hH' : 0 ≤ H' := by positivity
  refine ⟨H', hH', fun N M α β h0 hNM hα hβ ↦
    ⟨fun t ht ↦ let ⟨s, hs, hd⟩ := hmorse N M α β h0 hNM hα hβ t ht
      ⟨s, hs, hd.trans (by nlinarith)⟩,
      fun s hs ↦ ?_⟩⟩
  classical
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  by_cases hN0 : N = 0
  · refine ⟨0, Nat.zero_le N, ?_⟩
    have hlo := (hβ (Nat.zero_le M) le_rfl).1
    rw [← hNM, hN0, h0, dist_self, Nat.cast_zero, sub_zero] at hlo
    have hM_le : (M : ℝ) ≤ L * C := le_mul_of_inv_mul_le hL_pos (by linarith)
    have hs_le : (s : ℝ) ≤ J :=
      (Nat.cast_le.mpr hs).trans (hM_le.trans (by simp only [J]; nlinarith))
    have hd_β : dist (β 0) (β s) ≤ L * (s : ℝ) + C := by simpa using (hβ (Nat.zero_le s) hs).2
    rw [h0, dist_comm]; nlinarith
  · let φ : ℕ → ℕ := fun u ↦
      if u = 0 then 0 else if u = N then M else
        if hu : u ≤ N then Classical.choose (hmorse N M α β h0 hNM hα hβ u hu) else 0
    have hφM : ∀ u ≤ N, φ u ≤ M := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [φ, hu0]
      · by_cases huN : u = N
        · subst huN; simp [φ, hN0]
        · simp only [φ, hu0, huN, ↓reduceIte, hu, ↓reduceDIte]
          exact (Classical.choose_spec (hmorse N M α β h0 hNM hα hβ u hu)).1
    have hφ_dist : ∀ u ≤ N, dist (α u) (β (φ u)) ≤ H := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [φ, hu0, h0, hH]
      · by_cases huN : u = N
        · subst huN; simp [φ, hN0, hNM, hH]
        · simp only [φ, hu0, huN, ↓reduceIte, hu, ↓reduceDIte]
          exact (Classical.choose_spec (hmorse N M α β h0 hNM hα hβ u hu)).2
    by_cases hsM : s = M
    · exact ⟨N, le_rfl, by rw [hsM, ← hNM, dist_self]; exact hH'⟩
    · obtain ⟨u, huN, hlo_u, hhi_not⟩ := exists_lt_of_zero_of_not N (P := fun u ↦ φ u ≤ s)
        (by simp [φ]) (by simp only [φ, hN0, ↓reduceIte]; omega)
      have hhi_u : s < φ (u + 1) := not_le.mp hhi_not
      have hjump : ((φ (u + 1) : ℝ) - (φ u : ℝ)) ≤ J := by
        have hd_α : dist (α u) (α (u + 1)) ≤ 1 + c := by
          have h := (abs_sub_le_iff.mp (hα (Nat.le_succ u) huN)).2; push_cast at h; linarith
        have hd_β : dist (β (φ u)) (β (φ (u + 1))) ≤ 2 * H + c + 1 := by
          linarith [dist_triangle4 (β (φ u)) (α u) (α (u + 1)) (β (φ (u + 1))),
            hφ_dist u huN.le, hφ_dist (u + 1) huN, dist_comm (β (φ u)) (α u)]
        exact le_mul_of_inv_mul_le hL_pos
          (by linarith [(hβ (hlo_u.trans hhi_u.le) (hφM (u + 1) huN)).1])
      refine ⟨u, huN.le, ?_⟩
      have hs_diff : (s : ℝ) - (φ u : ℝ) ≤ J := by
        linarith [(Nat.cast_le (α := ℝ)).mpr hhi_u.le]
      have hd1 : dist (β s) (β (φ u)) ≤ L * J + C := by
        rw [dist_comm]; nlinarith [(hβ hlo_u hs).2]
      linarith [dist_triangle (β s) (β (φ u)) (α u), hφ_dist u huN.le,
        dist_comm (α u) (β (φ u))]

private lemma rough_geodesic_zero {c : ℝ} {X : Type*} [PseudoMetricSpace X] {N t : ℕ} {a : X}
    {γ : ℕ → X} (h0 : γ 0 = a) (ht : t ≤ N)
    (hγ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) :
    (t : ℝ) - c ≤ dist a (γ t) ∧ dist a (γ t) ≤ (t : ℝ) + c := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hγ (Nat.zero_le t) ht)
  rw [h0, Nat.cast_zero, sub_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma rough_triangle_slim_half {δ c : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) (hc : 0 ≤ c) {a b e : Y} {Nab Nae : ℕ}
    {γab γae : ℕ → Y} (hab0 : γab 0 = a) (habN : γab Nab = b)
    (hae0 : γae 0 = a) (haeN : γae Nae = e)
    (hγab : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c)
    (hγae : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c)
    {t : ℕ} (ht : t ≤ Nae) (ht_gp : (t : ℝ) ≤ gromovProduct a b e + c) :
    ∃ s ≤ Nab, dist (γae t) (γab s) ≤ 4 * δ + 9 * c := by
  let s : ℕ := min t Nab
  have hs_le : s ≤ Nab := min_le_right t Nab
  have hdab := rough_geodesic_zero hab0 le_rfl hγab
  have hdae := rough_geodesic_zero hae0 le_rfl hγae
  have hdau := rough_geodesic_zero hae0 ht hγae
  have hdav := rough_geodesic_zero hab0 hs_le hγab
  rw [habN] at hdab; rw [haeN] at hdae
  have hs_lo : (t : ℝ) - 2 * c ≤ (s : ℝ) := by
    rcases le_total t Nab with hle | hle
    · rw [show s = t from min_eq_left hle]; linarith
    · rw [show s = Nab from min_eq_right hle]; linarith [gromovProduct_le_dist_left a b e]
  have hs_hi : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast min_le_left t Nab
  have hgp_aue : (t : ℝ) - (3 / 2) * c ≤ gromovProduct a (γae t) e := by
    have h3 := (abs_sub_le_iff.mp (hγae ht le_rfl)).2
    rw [haeN] at h3; linarith [gromovProduct_eq a (γae t) e]
  have hgp_avb : (t : ℝ) - (7 / 2) * c ≤ gromovProduct a (γab s) b := by
    have h3 := (abs_sub_le_iff.mp (hγab hs_le le_rfl)).2
    rw [habN] at h3; linarith [gromovProduct_eq a (γab s) b]
  have hgp_ave : (t : ℝ) - (7 / 2) * c - δ ≤ gromovProduct a (γab s) e := by
    linarith [hY.le_gromovProduct a (γab s) b e,
      le_min hgp_avb (show (t : ℝ) - (7 / 2) * c ≤ gromovProduct a b e by linarith)]
  have hgp_avu : (t : ℝ) - (7 / 2) * c - 2 * δ ≤ gromovProduct a (γab s) (γae t) := by
    have h := hY.le_gromovProduct a (γab s) e (γae t); rw [gromovProduct_comm a e (γae t)] at h
    linarith [le_min hgp_ave (show (t : ℝ) - (7 / 2) * c - δ ≤ gromovProduct a (γae t) e by
      linarith [hY.nonneg])]
  exact ⟨s, hs_le, by linarith [gromovProduct_eq a (γab s) (γae t), dist_comm (γab s) (γae t)]⟩

private lemma rough_geodesic_rev {c : ℝ} {X : Type*} [PseudoMetricSpace X] {N : ℕ} {γ : ℕ → X}
    (hγ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N →
      |(j : ℝ) - (i : ℝ) - dist (γ (N - i)) (γ (N - j))| ≤ c := fun i j hij hjN ↦ by
  have hsub : ((N - i : ℕ) : ℝ) - ((N - j : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (hij.trans hjN), Nat.cast_sub hjN]; ring
  rw [dist_comm (γ (N - i)), ← hsub]
  exact hγ (Nat.sub_le_sub_left hij N) (Nat.sub_le N i)

private lemma rough_triangle_slim {δ c : ℝ} {Y : Type*} [PseudoMetricSpace Y]
    (hY : IsGromovHyperbolicWith δ Y) (hc : 0 ≤ c) {a b e : Y} {Nab Nbe Nae : ℕ}
    {γab γbe γae : ℕ → Y} (hab0 : γab 0 = a) (habN : γab Nab = b)
    (hbe0 : γbe 0 = b) (hbeN : γbe Nbe = e) (hae0 : γae 0 = a) (haeN : γae Nae = e)
    (hγab : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c)
    (hγbe : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nbe → |(j : ℝ) - (i : ℝ) - dist (γbe i) (γbe j)| ≤ c)
    (hγae : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c)
    {t : ℕ} (ht : t ≤ Nae) :
    (∃ s ≤ Nab, dist (γae t) (γab s) ≤ 4 * δ + 9 * c) ∨
      (∃ s ≤ Nbe, dist (γae t) (γbe s) ≤ 4 * δ + 9 * c) := by
  by_cases hle : (t : ℝ) ≤ gromovProduct a b e + c
  · exact Or.inl (rough_triangle_slim_half hY hc hab0 habN hae0 haeN hγab hγae ht hle)
  · right
    have hdae := (rough_geodesic_zero hae0 le_rfl hγae).1; rw [haeN] at hdae
    have ht_rev : ((Nae - t : ℕ) : ℝ) ≤ gromovProduct e b a + c := by
      rw [Nat.cast_sub ht]; linarith [gromovProduct_add_gromovProduct₁₃ a b e]
    obtain ⟨s', _, hd'⟩ := rough_triangle_slim_half hY hc (a := e) (b := b) (e := a)
      (Nab := Nbe) (Nae := Nae) (γab := fun k ↦ γbe (Nbe - k)) (γae := fun k ↦ γae (Nae - k))
      (by simp [hbeN]) (by simp [hbe0]) (by simp [haeN]) (by simp [hae0])
      (rough_geodesic_rev hγbe) (rough_geodesic_rev hγae) (Nat.sub_le Nae t) ht_rev
    exact ⟨Nbe - s', Nat.sub_le Nbe s', by simpa only [Nat.sub_sub_self ht] using hd'⟩

private lemma isGromovHyperbolicWith_of_rough_triangles_slim {c Δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] (hX : IsRoughlyGeodesicWith c X) (hΔ : 0 ≤ Δ)
    (hslim : ∀ {a b e : X} {Nab Nbe Nae : ℕ} {γab γbe γae : ℕ → X},
      γab 0 = a → γab Nab = b → γbe 0 = b → γbe Nbe = e → γae 0 = a → γae Nae = e →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nbe → |(j : ℝ) - (i : ℝ) - dist (γbe i) (γbe j)| ≤ c) →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c) →
      ∀ t ≤ Nae, (∃ s ≤ Nab, dist (γae t) (γab s) ≤ Δ) ∨
        (∃ s ≤ Nbe, dist (γae t) (γbe s) ≤ Δ)) :
    IsGromovHyperbolicWith (3 * Δ + 7 * c + 2) X := by
  have hc : 0 ≤ c := hX.1
  refine ⟨by positivity, fun w x y z ↦ ?_⟩
  let M : ℝ := min (gromovProduct w x y) (gromovProduct w y z)
  by_cases hM_small : M ≤ 3 * Δ + 7 * c + 2
  · linarith [gromovProduct_nonneg w x z]
  push Not at hM_small
  obtain ⟨Nwx, γwx, hwx0, hwxN, hγwx⟩ := hX.2 w x
  obtain ⟨Nwy, γwy, hwy0, hwyN, hγwy⟩ := hX.2 w y
  obtain ⟨Nwz, γwz, hwz0, hwzN, hγwz⟩ := hX.2 w z
  obtain ⟨Nxy, γxy, hxy0, hxyN, hγxy⟩ := hX.2 x y
  obtain ⟨Nzy, γzy, hzy0, hzyN, hγzy⟩ := hX.2 z y
  let t : ℕ := ⌊M - Δ - 3 * c - 1⌋₊
  have ht_hi : (t : ℝ) ≤ M - Δ - 3 * c - 1 := Nat.floor_le (by linarith)
  have ht_lo : M - Δ - 3 * c - 2 < (t : ℝ) := by
    linarith [Nat.lt_floor_add_one (M - Δ - 3 * c - 1)]
  have ht_Nwy : t ≤ Nwy := by
    have hM_wy : M ≤ dist w y := (min_le_left _ _).trans (gromovProduct_le_dist_right w x y)
    have hd_wy := (rough_geodesic_zero hwy0 le_rfl hγwy).2; rw [hwyN] at hd_wy
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (t : ℝ) < (Nwy : ℝ) + 1))
  have hd_wp := rough_geodesic_zero hwy0 ht_Nwy hγwy
  have hnot_opp : ∀ {a : X} {Nay : ℕ} {γay : ℕ → X},
      M ≤ gromovProduct w a y → γay 0 = a → γay Nay = y →
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nay → |(j : ℝ) - (i : ℝ) - dist (γay i) (γay j)| ≤ c) →
      ¬ ∃ s ≤ Nay, dist (γwy t) (γay s) ≤ Δ := by
    rintro a Nay γay hMay hay0 hayN hγay ⟨s, hsN, hds⟩
    have haq := (rough_geodesic_zero hay0 hsN hγay).2
    have hay := (rough_geodesic_zero hay0 le_rfl hγay).1; rw [hayN] at hay
    have hqy := (abs_sub_le_iff.mp (hγay hsN le_rfl)).2; rw [hayN] at hqy
    linarith [dist_triangle4 w (γwy t) (γay s) a, dist_triangle4 w (γwy t) (γay s) y,
      gromovProduct_eq w a y, dist_comm (γay s) a]
  have hslim₁ := hslim hwx0 hwxN hxy0 hxyN hwy0 hwyN hγwx hγxy hγwy t ht_Nwy
  obtain ⟨u, huN, hdu⟩ := hslim₁.resolve_right (hnot_opp (min_le_left _ _) hxy0 hxyN hγxy)
  have hslim₂ := hslim hwz0 hwzN hzy0 hzyN hwy0 hwyN hγwz hγzy hγwy t ht_Nwy
  obtain ⟨v, hvN, hdv⟩ := hslim₂.resolve_right
    (hnot_opp ((min_le_right _ _).trans_eq (gromovProduct_comm w y z)) hzy0 hzyN hγzy)
  have hux : dist (γwx u) x ≤ dist w x - dist w (γwx u) + 3 * c := by
    have h1 := (abs_sub_le_iff.mp (hγwx huN le_rfl)).2; rw [hwxN] at h1
    have h2 := (rough_geodesic_zero hwx0 le_rfl hγwx).1; rw [hwxN] at h2
    linarith [(rough_geodesic_zero hwx0 huN hγwx).2]
  have hvz : dist (γwz v) z ≤ dist w z - dist w (γwz v) + 3 * c := by
    have h1 := (abs_sub_le_iff.mp (hγwz hvN le_rfl)).2; rw [hwzN] at h1
    have h2 := (rough_geodesic_zero hwz0 le_rfl hγwz).1; rw [hwzN] at h2
    linarith [(rough_geodesic_zero hwz0 hvN hγwz).2]
  have hd_wu : (t : ℝ) - c - Δ ≤ dist w (γwx u) := by
    linarith [dist_triangle w (γwx u) (γwy t), dist_comm (γwx u) (γwy t)]
  have hd_wv : (t : ℝ) - c - Δ ≤ dist w (γwz v) := by
    linarith [dist_triangle w (γwz v) (γwy t), dist_comm (γwz v) (γwy t)]
  have hd_xz : dist x z ≤ dist w x + dist w z - 2 * (t : ℝ) + 4 * Δ + 8 * c := by
    linarith [dist_triangle4 x (γwx u) (γwz v) z, dist_triangle (γwx u) (γwy t) (γwz v),
      dist_comm x (γwx u), dist_comm (γwx u) (γwy t)]
  linarith [gromovProduct_eq w x z]

section
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of qualitative Gromov hyperbolicity along a quasi-isometric embedding between roughly
geodesic pseudometric spaces. -/
theorem IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic
    [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y] [IsGromovHyperbolic Y] {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) : IsGromovHyperbolic X := by
  obtain ⟨cX, hcX⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  obtain ⟨cY, hcY⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := Y)
  obtain ⟨δ, hδY⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := Y)
  have hL : 1 ≤ L := hf.one_le
  have hL_pos : 0 < L := hf.pos
  have hC : 0 ≤ C := hf.nonneg
  let C' : ℝ := L * cX + C
  obtain ⟨H', hH', hmorse⟩ := exists_hausdorff_morse_bound hδY hcY.1 hL
    (by have := hcX.1; positivity : 0 ≤ C')
  let ΔY : ℝ := 4 * δ + 9 * cY
  have hΔY : ΔY = 4 * δ + 9 * cY := rfl
  let ΔX : ℝ := L * (2 * H' + ΔY + C)
  have hΔX : 0 ≤ ΔX := by have := hδY.nonneg; have := hcY.1; positivity
  have hqg : ∀ {N : ℕ} {σ : ℕ → X},
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (σ i) (σ j)| ≤ cX) →
      ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N →
        L⁻¹ * ((j : ℝ) - (i : ℝ)) - C' ≤ dist (f (σ i)) (f (σ j)) ∧
          dist (f (σ i)) (f (σ j)) ≤ L * ((j : ℝ) - (i : ℝ)) + C' := by
    intro N σ hσ i j hij hjN
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hσ hij hjN)
    have hinv_le : L⁻¹ * cX ≤ L * cX :=
      mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hL).trans hL) hcX.1
    have hmul_lo := mul_le_mul_of_nonneg_left
      (show (j : ℝ) - (i : ℝ) - cX ≤ dist (σ i) (σ j) by linarith) (inv_nonneg.mpr hL_pos.le)
    have hmul_hi := mul_le_mul_of_nonneg_left
      (show dist (σ i) (σ j) ≤ (j : ℝ) - (i : ℝ) + cX by linarith) hL_pos.le
    exact ⟨by simp only [C']; linarith [hf.le_dist (σ i) (σ j)],
      by simp only [C']; linarith [hf.dist_le (σ i) (σ j)]⟩
  refine (isGromovHyperbolicWith_of_rough_triangles_slim hcX hΔX ?_).isGromovHyperbolic
  intro a b e Nab Nbe Nae σab σbe σae hab0 habN hbe0 hbeN hae0 haeN hσab hσbe hσae t ht
  obtain ⟨Mab, γab, hγab0, hγabM, hγab⟩ := hcY.2 (f a) (f b)
  obtain ⟨Mbe, γbe, hγbe0, hγbeM, hγbe⟩ := hcY.2 (f b) (f e)
  obtain ⟨Mae, γae, hγae0, hγaeM, hγae⟩ := hcY.2 (f a) (f e)
  obtain ⟨u, huM, hdu⟩ := (hmorse Mae Nae γae (fun i ↦ f (σae i))
    (by simp [hγae0, hae0]) (by simp [hγaeM, haeN]) hγae (hqg hσae)).2 t ht
  rcases rough_triangle_slim hδY hcY.1 hγab0 hγabM hγbe0 hγbeM hγae0 hγaeM hγab hγbe hγae huM with
    ⟨v, hvM, hdv⟩ | ⟨v, hvM, hdv⟩
  · obtain ⟨s, hsN, hds⟩ := (hmorse Mab Nab γab (fun i ↦ f (σab i))
      (by simp [hγab0, hab0]) (by simp [hγabM, habN]) hγab (hqg hσab)).1 v hvM
    exact Or.inl ⟨s, hsN, le_mul_of_inv_mul_le hL_pos (by
      linarith [dist_triangle4 (f (σae t)) (γae u) (γab v) (f (σab s)),
        hf.le_dist (σae t) (σab s)])⟩
  · obtain ⟨s, hsN, hds⟩ := (hmorse Mbe Nbe γbe (fun i ↦ f (σbe i))
      (by simp [hγbe0, hbe0]) (by simp [hγbeM, hbeN]) hγbe (hqg hσbe)).1 v hvM
    exact Or.inr ⟨s, hsN, le_mul_of_inv_mul_le hL_pos (by
      linarith [dist_triangle4 (f (σae t)) (γae u) (γbe v) (f (σbe s)),
        hf.le_dist (σae t) (σbe s)])⟩

end
end MorseAndHyperbolicityInvariance
end Metric
