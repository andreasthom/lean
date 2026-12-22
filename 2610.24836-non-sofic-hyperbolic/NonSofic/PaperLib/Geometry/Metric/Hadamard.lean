/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Geometry/Metric/Hadamard.lean
Selected declarations and reduced imports.
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Spaces of Nonpositive Curvature, Nearest-Point Projections, and the Bruhat–Tits Theorem

This module develops foundational metric geometry of $\mathrm{CAT}(0)$ and Hadamard spaces over
`Mathlib` and `TauCeti`:

- Geodesic convexity of subsets (`Metric.IsGeodesicallyConvex`), set-theoretic closure properties,
  circumradii (`Metric.circumradius`), circumcenters (`Metric.IsCircumcenter`), $1$-Lipschitz
  continuity of the circumradius functional, and nontrivial positive and negative separation
  witnesses on $\mathbb{R}$.
- Equivalence of the Bruhat–Tits midpoint condition and the full segment comparison inequality on
  geodesic spaces (`TauCeti.isCATZeroSpace_iff_dist_sq_le`), joint convexity of distance between
  constant-speed minimizing geodesic segments (`TauCeti.IsGeodesicSegment.dist_le_add`,
  `TauCeti.IsGeodesicSegment.convexOn_dist`), geodesic uniqueness
  (`TauCeti.IsGeodesicSegment.eqOn`), geodesic convexity of closed balls
  (`Metric.isGeodesicallyConvex_closedBall`), the jointly continuous canonical geodesic bicombing
  (`TauCeti.catZeroGeodesic`, `TauCeti.continuous_catZeroGeodesic`), and contractibility of
  nonempty $\mathrm{CAT}(0)$ metric spaces (`TauCeti.IsCATZeroSpace.contractibleSpace`).
- Existence, uniqueness, obtuse-angle quadratic inequality, sharp two-point quadratic contraction,
  and $1$-Lipschitz continuity of the Chebyshev nearest-point projection onto nonempty complete
  geodesically convex subsets (`Metric.existsUnique_catZeroProj`, `Metric.catZeroProj`,
  `Metric.dist_catZeroProj_sq_add_dist_sq_le`, `Metric.dist_catZeroProj_sq_add_sub_sq_le`,
  `Metric.lipschitzWith_one_catZeroProj`).
- The Bruhat–Tits circumcenter theorem (`Metric.existsUnique_isCircumcenter`, `Metric.circumcenter`,
  `Metric.circumradius_circumcenter_sq_add_dist_sq_le`) and fixed-point theorem for isometric group
  actions with bounded orbits on complete $\mathrm{CAT}(0)$ metric spaces
  (`TauCeti.IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit`).

## Main declarations

- `Metric.IsGeodesicallyConvex`, `Metric.circumradius`, `Metric.IsCircumcenter`: geodesic convexity,
  circumradius, and circumcenters in pseudometric spaces.
- `TauCeti.isCATZeroSpace_iff_dist_sq_le`, `TauCeti.IsGeodesicSegment.dist_le_add`,
  `TauCeti.IsGeodesicSegment.convexOn_dist`, `TauCeti.IsGeodesicSegment.eqOn`: segment
  characterization, distance convexity, and uniqueness of geodesics.
- `TauCeti.catZeroGeodesic`, `TauCeti.continuous_catZeroGeodesic`,
  `Metric.isGeodesicallyConvex_closedBall`, `TauCeti.IsCATZeroSpace.contractibleSpace`: canonical
  geodesic bicombing, closed-ball convexity, and contractibility.
- `Metric.existsUnique_catZeroProj`, `Metric.catZeroProj`,
  `Metric.dist_catZeroProj_sq_add_dist_sq_le`, `Metric.dist_catZeroProj_sq_add_sub_sq_le`,
  `Metric.lipschitzWith_one_catZeroProj`: nearest-point projection onto complete convex sets.
- `Metric.existsUnique_isCircumcenter`, `Metric.circumcenter`,
  `Metric.circumradius_circumcenter_sq_add_dist_sq_le`,
  `TauCeti.IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit`: Bruhat–Tits circumcenter and
  fixed-point theorems.
-/

public section

open Filter Set
open scoped Topology

/-! ### Private analytic and metric helpers -/

/-- Passing to the limit $t \downarrow 0$ in a linear inequality $a + (1 - t) b \le c$ valid on
$(0, 1)$ when $b \ge 0$. -/
private lemma add_le_of_forall_Ioo_add_one_sub_mul_le {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ c) : a + b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hbpos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := a + b - c
  have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul : t * b ≤ δ / 2 := by
    calc t * b ≤ (δ / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
      _ = δ / 2 := by field_simp
  linarith [h t ⟨ht0, ht1⟩]

/-- A sequence $u : \mathbb{N} \to X$ satisfying $d(u_j, u_k)^2 \le 2(f_j^2 - R^2) + 2(f_k^2 - R^2)$
along values $R \le f_n < R + (n + 1)^{-1}$ with $R \ge 0$ is Cauchy. -/
private lemma cauchySeq_of_dist_sq_le {X : Type*} [PseudoMetricSpace X] {u : ℕ → X}
    {f : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf_ge : ∀ n, R ≤ f n)
    (hf_lt : ∀ n, f n < R + 1 / (n + 1 : ℝ))
    (hdist : ∀ j k, dist (u j) (u k) ^ 2 ≤ 2 * (f j ^ 2 - R ^ 2) + 2 * (f k ^ 2 - R ^ 2)) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (2 * R + 1) / ε ^ 2)
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hbound (n : ℕ) (hn : N ≤ n) : f n ^ 2 - R ^ 2 < ε ^ 2 / 4 := by
    set δ : ℝ := 1 / (n + 1 : ℝ)
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have hδ_pos : 0 < δ := by positivity
    have hinv_le : δ ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hinv_one : δ ≤ 1 := div_le_one_of_le₀ (by linarith) hn1.le
    have hfn_nonneg : 0 ≤ f n := hR.trans (hf_ge n)
    have hsq : f n ^ 2 - R ^ 2 < δ * (2 * R + 1) := by
      have h1 : f n < R + δ := hf_lt n
      have hsq1 : f n ^ 2 < (R + δ) ^ 2 := by nlinarith
      have hsq2 : δ * (2 * R + δ) ≤ δ * (2 * R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      linarith
    have hN' : (1 / (N + 1 : ℝ)) * (2 * R + 1) < ε ^ 2 / 4 := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [div_lt_iff₀ hε2] at hN
      rw [one_div_mul_eq_div, div_lt_div_iff₀ hN1 (by norm_num)]
      linarith
    calc f n ^ 2 - R ^ 2 < δ * (2 * R + 1) := hsq
      _ ≤ (1 / (N + 1 : ℝ)) * (2 * R + 1) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ < ε ^ 2 / 4 := hN'
  have hj_sq := hbound j hj
  have hk_sq := hbound k hk
  have hd_sq : dist (u j) (u k) ^ 2 < ε ^ 2 := by linarith [hdist j k]
  nlinarith [dist_nonneg (x := u j) (y := u k)]

/-- A sequence $f : \mathbb{N} \to \mathbb{R}$ sandwiched by $R \le f_n < R + (n + 1)^{-1}$ tends
to $R$. -/
private lemma tendsto_of_le_of_lt_add_inv_succ {f : ℕ → ℝ} {R : ℝ}
    (hf_ge : ∀ n, R ≤ f n) (hf_lt : ∀ n, f n < R + 1 / (n + 1 : ℝ)) :
    Tendsto f atTop (𝓝 R) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hf_ge
    fun n ↦ (hf_lt n).le
  simpa only [add_zero] using
    (tendsto_const_nhds (x := R)).add tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Geodesic convexity, circumradius, and circumcenters -/

namespace Metric

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $C \subseteq X$ of a pseudometric space is geodesically convex if every
constant-speed minimizing geodesic segment $\gamma : [0, 1] \to X$ with endpoints in $C$ satisfies
$\gamma(t) \in C$ for all $t \in [0, 1]$. -/
def IsGeodesicallyConvex (C : Set X) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C

/-- Definitional equality for `Metric.IsGeodesicallyConvex`. -/
theorem isGeodesicallyConvex_def (C : Set X) :
    IsGeodesicallyConvex C =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C) :=
  (rfl)

/-- Characterization of geodesic convexity of $C \subseteq X$ along constant-speed minimizing
geodesic segments. -/
@[grind =]
theorem isGeodesicallyConvex_iff {C : Set X} :
    IsGeodesicallyConvex C ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C :=
  Iff.rfl

/-- The empty subset of a pseudometric space is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_empty : IsGeodesicallyConvex (∅ : Set X) := by
  intro _ _ _ _ hx
  exact hx.elim

/-- The whole space `Set.univ` is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_univ : IsGeodesicallyConvex (univ : Set X) := by
  intro _ _ _ _ _ _ _ _
  exact mem_univ _

/-- The intersection of two geodesically convex sets is geodesically convex. -/
theorem IsGeodesicallyConvex.inter {C₁ C₂ : Set X} (h₁ : IsGeodesicallyConvex C₁)
    (h₂ : IsGeodesicallyConvex C₂) : IsGeodesicallyConvex (C₁ ∩ C₂) :=
  fun _ _ _ hγ hx hy t ht ↦ ⟨h₁ hγ hx.1 hy.1 t ht, h₂ hγ hx.2 hy.2 t ht⟩

/-- An arbitrary indexed intersection of geodesically convex sets is geodesically convex. -/
theorem isGeodesicallyConvex_iInter {ι : Sort*} {C : ι → Set X}
    (hC : ∀ i, IsGeodesicallyConvex (C i)) : IsGeodesicallyConvex (⋂ i, C i) :=
  fun _ _ _ hγ hx hy t ht ↦ mem_iInter.2 fun i ↦
    hC i hγ (mem_iInter.1 hx i) (mem_iInter.1 hy i) t ht

/-- The circumradius $r_A(x) = \sup \{ d(x, a) \mid a \in A \}$ of a subset $A \subseteq X$ about a
point $x \in X$. -/
noncomputable def circumradius (A : Set X) (x : X) : ℝ :=
  sSup (dist x '' A)

/-- Definitional equality for `Metric.circumradius`. -/
theorem circumradius_def (A : Set X) (x : X) : circumradius A x = sSup (dist x '' A) := (rfl)

/-- The circumradius of the empty set is $0$. -/
@[simp, grind =]
theorem circumradius_empty (x : X) : circumradius (∅ : Set X) x = 0 := by simp [circumradius]

/-- The circumradius of a singleton $\{a\}$ about $x$ equals $d(x, a)$. -/
@[simp, grind =]
theorem circumradius_singleton (a x : X) : circumradius ({a} : Set X) x = dist x a := by
  simp [circumradius]

private lemma bddAbove_image_dist {A : Set X} (hbdd : Bornology.IsBounded A) (x : X) :
    BddAbove (dist x '' A) := by
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall x
  refine ⟨r, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact mem_closedBall'.1 (hr ha)

/-- Every point $a$ of a bounded subset $A \subseteq X$ lies at distance at most
`circumradius A x` from $x$. -/
theorem dist_le_circumradius {A : Set X} (hbdd : Bornology.IsBounded A) {a : X} (ha : a ∈ A)
    (x : X) : dist x a ≤ circumradius A x :=
  le_csSup (bddAbove_image_dist hbdd x) (mem_image_of_mem _ ha)

/-- For a nonempty subset $A \subseteq X$, an upper bound on $d(x, a)$ for all $a \in A$ bounds
`circumradius A x` above. -/
theorem circumradius_le {A : Set X} (hA : A.Nonempty) {x : X} {r : ℝ}
    (hr : ∀ a ∈ A, dist x a ≤ r) : circumradius A x ≤ r := by
  refine csSup_le (hA.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hr a ha

/-- For a nonempty bounded subset $A \subseteq X$, `circumradius A x ≤ r` holds if and only if
$d(x, a) \le r$ for every $a \in A$. -/
theorem circumradius_le_iff {A : Set X} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) {x : X}
    {r : ℝ} : circumradius A x ≤ r ↔ ∀ a ∈ A, dist x a ≤ r :=
  ⟨fun hr _ ha ↦ (dist_le_circumradius hbdd ha x).trans hr, circumradius_le hA⟩

/-- The circumradius of any subset $A \subseteq X$ about $x$ is nonnegative. -/
theorem circumradius_nonneg (A : Set X) (x : X) : 0 ≤ circumradius A x :=
  Real.sSup_nonneg <| by
    rintro _ ⟨_, _, rfl⟩
    exact dist_nonneg

/-- For a nonempty bounded subset $A \subseteq X$, the circumradius functional
$x \mapsto r_A(x)$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_circumradius {A : Set X} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) : LipschitzWith 1 (circumradius A) :=
  LipschitzWith.of_le_add fun x y ↦
    circumradius_le hA fun a ha ↦ by
      have htri := dist_triangle x y a
      have hle := dist_le_circumradius hbdd ha y
      linarith

/-- A point $c \in X$ is a circumcenter of $A \subseteq X$ if $r_A(c) \le r_A(x)$ for every
$x \in X$. -/
def IsCircumcenter (A : Set X) (c : X) : Prop :=
  ∀ x : X, circumradius A c ≤ circumradius A x

/-- Definitional equality for `Metric.IsCircumcenter`. -/
theorem isCircumcenter_def (A : Set X) (c : X) :
    IsCircumcenter A c = (∀ x : X, circumradius A c ≤ circumradius A x) := (rfl)

/-- Characterization of circumcenters of $A \subseteq X$ as global minimizers of
`circumradius A`. -/
@[simp, grind =]
theorem isCircumcenter_iff {A : Set X} {c : X} :
    IsCircumcenter A c ↔ ∀ x : X, circumradius A c ≤ circumradius A x :=
  Iff.rfl

end PseudoMetricSpace

/-! ### Non-vacuity and non-tautology separation witnesses on $\mathbb{R}$ -/

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ is geodesically convex. -/
theorem isGeodesicallyConvex_Icc_zero_one : IsGeodesicallyConvex (Icc (0 : ℝ) 1) := by
  intro γ x y hγ hx hy t ht
  rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
  exact ⟨by nlinarith [hx.1, hy.1, ht.1, ht.2], by nlinarith [hx.2, hy.2, ht.1, ht.2]⟩

/-- The two-point subset $\{0, 2\} \subseteq \mathbb{R}$ is not geodesically convex. -/
theorem not_isGeodesicallyConvex_pair_zero_two : ¬ IsGeodesicallyConvex ({0, 2} : Set ℝ) := by
  intro h
  have hmem := h (TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 2) (Or.inl rfl) (Or.inr rfl)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [AffineMap.lineMap_apply_ring'] at hmem
  norm_num at hmem

/-- The midpoint $1 / 2 \in \mathbb{R}$ is a circumcenter of $[0, 1] \subseteq \mathbb{R}$. -/
theorem isCircumcenter_half_Icc_zero_one : IsCircumcenter (Icc (0 : ℝ) 1) (1 / 2 : ℝ) := by
  intro x
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have hle : circumradius (Icc (0 : ℝ) 1) (1 / 2 : ℝ) ≤ 1 / 2 := by
    refine circumradius_le hne fun a ha ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h0 : dist x (0 : ℝ) ≤ circumradius (Icc (0 : ℝ) 1) x :=
    dist_le_circumradius (isBounded_Icc (0 : ℝ) 1) (left_mem_Icc.2 zero_le_one) x
  have h1 : dist x (1 : ℝ) ≤ circumradius (Icc (0 : ℝ) 1) x :=
    dist_le_circumradius (isBounded_Icc (0 : ℝ) 1) (right_mem_Icc.2 zero_le_one) x
  have htri : (1 : ℝ) ≤ dist x 0 + dist x 1 := by
    simpa [Real.dist_eq] using dist_triangle_left (0 : ℝ) 1 x
  linarith

/-- The endpoint $0 \in \mathbb{R}$ is not a circumcenter of $[0, 1] \subseteq \mathbb{R}$. -/
theorem not_isCircumcenter_zero_Icc_zero_one : ¬ IsCircumcenter (Icc (0 : ℝ) 1) (0 : ℝ) := by
  intro h
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have hhalf : circumradius (Icc (0 : ℝ) 1) (1 / 2 : ℝ) ≤ 1 / 2 := by
    refine circumradius_le hne fun a ha ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h1 : dist (0 : ℝ) 1 ≤ circumradius (Icc (0 : ℝ) 1) 0 :=
    dist_le_circumradius (isBounded_Icc (0 : ℝ) 1) (right_mem_Icc.2 zero_le_one) 0
  have h01 : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
  linarith [h (1 / 2)]

end Metric

/-! ### Reshetnyak's quadruple inequality, distance convexity, and geodesic bicombings -/

namespace TauCeti

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A geodesic pseudometric space is $\mathrm{CAT}(0)$ if and only if every constant-speed
minimizing geodesic segment satisfies the quadratic comparison inequality
$d(z, \gamma(t))^2 \le (1 - t)\, d(z, x)^2 + t\, d(z, y)^2 - t(1 - t)\, d(x, y)^2$. -/
theorem isCATZeroSpace_iff_dist_sq_le [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, IsGeodesicSegment γ x y → ∀ z : X,
        ∀ t ∈ Icc (0 : ℝ) 1,
          dist z (γ t) ^ 2 ≤
            (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  refine ⟨fun _ _ _ _ hγ z _ ht ↦ hγ.dist_sq_le z ht, fun hseg ↦
    { toIsGeodesicSpace := ‹_›
      dist_sq_le_of_dist_eq_half := ?_ }⟩
  intro x y m hx hy z
  obtain ⟨γ₁, hγ₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, hγ₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ : IsGeodesicSegment γ x y := by
    refine isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_
    · dsimp only [γ]
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [h0, ite_true, mul_zero, hγ₁.source]
    · dsimp only [γ]
      have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      simp only [h1, ite_false]
      norm_num [hγ₂.target]
    · by_cases ht_half : t ≤ 1 / 2
      · have hs_half : s ≤ 1 / 2 := hst.trans ht_half
        dsimp only [γ]
        simp only [hs_half, ht_half, ite_true]
        rw [
          hγ₁.dist_eq (2 * s) ⟨by linarith [hs.1], by linarith⟩
            (2 * t) ⟨by linarith [ht.1], by linarith⟩, hx,
          abs_of_nonpos (by linarith)]
        ring_nf
        exact le_rfl
      · push Not at ht_half
        by_cases hs_half : s ≤ 1 / 2
        · dsimp only [γ]
          have hnt : ¬ (t ≤ 1 / 2) := not_le.2 ht_half
          simp only [hs_half, hnt, ite_true, ite_false]
          have h1 : dist (γ₁ (2 * s)) m = (1 - 2 * s) * (dist x y / 2) := by
            simpa only [hx] using
              hγ₁.dist_apply_target (t := 2 * s) ⟨by linarith [hs.1], by linarith⟩
          have h2 : dist m (γ₂ (2 * t - 1)) = (2 * t - 1) * (dist x y / 2) := by
            simpa only [hy] using hγ₂.dist_source_apply (t := 2 * t - 1)
              ⟨by linarith, by linarith [ht.2]⟩
          calc dist (γ₁ (2 * s)) (γ₂ (2 * t - 1))
              ≤ dist (γ₁ (2 * s)) m + dist m (γ₂ (2 * t - 1)) := dist_triangle _ _ _
            _ = (t - s) * dist x y := by
                rw [h1, h2]
                ring
        · dsimp only [γ]
          have hnt : ¬ (t ≤ 1 / 2) := not_le.2 ht_half
          simp only [hs_half, hnt, ite_false]
          push Not at hs_half
          rw [hγ₂.dist_eq (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
            (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩, hy,
            abs_of_nonpos (by linarith)]
          ring_nf
          exact le_rfl
  have hmid : γ (1 / 2) = m := by
    dsimp only [γ]
    simp only [le_rfl, ite_true]
    norm_num [hγ₁.target]
  have hcmp := hseg hγ z (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmid] at hcmp
  linarith

/-- For two constant-speed minimizing geodesic segments $\gamma, \eta$ in a $\mathrm{CAT}(0)$
pseudometric space sharing initial point $x_0$, $d(\gamma(t), \eta(t)) \le t\, d(x_1, y_1)$ for
all $t \in [0, 1]$. -/
theorem IsGeodesicSegment.dist_le_mul_of_source_eq [IsCATZeroSpace X] {γ η : ℝ → X}
    {x₀ x₁ y₁ : X} (hγ : IsGeodesicSegment γ x₀ x₁) (hη : IsGeodesicSegment η x₀ y₁) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (γ t) (η t) ≤ t * dist x₁ y₁ := by
  have h1 := hγ.dist_sq_le y₁ ht
  have h2 := hη.dist_sq_le (γ t) ht
  have hsrc : dist (γ t) x₀ = t * dist x₀ x₁ := by
    rw [dist_comm, hγ.dist_source_apply ht]
  rw [hsrc, dist_comm (γ t) y₁] at h2
  rw [dist_comm y₁ x₀, dist_comm y₁ x₁] at h1
  have hsq : dist (γ t) (η t) ^ 2 ≤ (t * dist x₁ y₁) ^ 2 := by
    have ht_mul := mul_le_mul_of_nonneg_left h1 ht.1
    nlinarith
  have hrhs_nonneg : 0 ≤ t * dist x₁ y₁ := mul_nonneg ht.1 dist_nonneg
  nlinarith [dist_nonneg (x := γ t) (y := η t)]

/-- Along any two constant-speed minimizing geodesic segments $\gamma, \sigma : [0, 1] \to X$ in a
$\mathrm{CAT}(0)$ pseudometric space,
$d(\gamma(t), \sigma(t)) \le (1 - t)\, d(\gamma(0), \sigma(0)) + t\, d(\gamma(1), \sigma(1))$ for
all $t \in [0, 1]$. -/
theorem IsGeodesicSegment.dist_le_add [IsCATZeroSpace X] {γ σ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
    (hγ : IsGeodesicSegment γ x₀ x₁) (hσ : IsGeodesicSegment σ y₀ y₁) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) (σ t) ≤ (1 - t) * dist x₀ y₀ + t * dist x₁ y₁ := by
  obtain ⟨η, hη⟩ := IsGeodesicSpace.exists_isGeodesicSegment x₀ y₁
  have h1 : dist (γ t) (η t) ≤ t * dist x₁ y₁ := hγ.dist_le_mul_of_source_eq hη ht
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h2 : dist (η t) (σ t) ≤ (1 - t) * dist x₀ y₀ := by
    simpa only [sub_sub_cancel] using hη.reverse.dist_le_mul_of_source_eq hσ.reverse ht'
  linarith [dist_triangle (γ t) (η t) (σ t)]

/-- For any two constant-speed minimizing geodesic segments $\gamma, \sigma : [0, 1] \to X$ in a
$\mathrm{CAT}(0)$ pseudometric space, $t \mapsto d(\gamma(t), \sigma(t))$ is convex on $[0, 1]$. -/
theorem IsGeodesicSegment.convexOn_dist [IsCATZeroSpace X] {γ σ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
    (hγ : IsGeodesicSegment γ x₀ x₁) (hσ : IsGeodesicSegment σ y₀ y₁) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ dist (γ t) (σ t)) := by
  refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have ha_eq : a = 1 - b := by linarith
  have hline : a * u + b * v = AffineMap.lineMap u v b := by
    rw [AffineMap.lineMap_apply_ring', ha_eq]
    ring
  simp only [smul_eq_mul]
  rw [hline, ha_eq]
  exact (hγ.comp_lineMap hu hv).dist_le_add (hσ.comp_lineMap hu hv) hb1

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

/-- In a $\mathrm{CAT}(0)$ metric space, constant-speed minimizing geodesic segments with the same
endpoints coincide on $[0, 1]$. -/
theorem IsGeodesicSegment.eqOn {γ σ : ℝ → X} {x y : X} (hγ : IsGeodesicSegment γ x y)
    (hσ : IsGeodesicSegment σ x y) : EqOn γ σ (Icc 0 1) := by
  intro t ht
  have h := hγ.dist_le_add hσ ht
  simp only [dist_self, mul_zero, add_zero] at h
  exact dist_le_zero.1 h

/-- The canonical geodesic bicombing $[x, y](t)$ in a $\mathrm{CAT}(0)$ metric space, clamped to
$[0, 1]$ via `Set.projIcc` outside the unit interval. -/
noncomputable def catZeroGeodesic (x y : X) (t : ℝ) : X :=
  (IsGeodesicSpace.exists_isGeodesicSegment x y).choose (projIcc (0 : ℝ) 1 zero_le_one t)

/-- Definitional equality for `TauCeti.catZeroGeodesic`. -/
theorem catZeroGeodesic_def (x y : X) (t : ℝ) :
    catZeroGeodesic x y t =
      (IsGeodesicSpace.exists_isGeodesicSegment x y).choose (projIcc (0 : ℝ) 1 zero_le_one t) :=
  (rfl)

/-- For every pair $x, y \in X$, `catZeroGeodesic x y` is a constant-speed minimizing geodesic
segment from $x$ to $y$. -/
theorem isGeodesicSegment_catZeroGeodesic (x y : X) :
    IsGeodesicSegment (catZeroGeodesic x y) x y := by
  refine (IsGeodesicSpace.exists_isGeodesicSegment x y).choose_spec.congr fun t ht ↦ ?_
  simp only [catZeroGeodesic, projIcc_of_mem zero_le_one ht]

/-- Every constant-speed minimizing geodesic segment from $x$ to $y$ equals
`catZeroGeodesic x y` on $[0, 1]$. -/
theorem IsGeodesicSegment.eq_catZeroGeodesic {γ : ℝ → X} {x y : X}
    (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = catZeroGeodesic x y t :=
  hγ.eqOn (isGeodesicSegment_catZeroGeodesic x y) ht

/-- The canonical geodesic bicombing `[x, y]` starts at `x` at `t = 0`. -/
@[simp, grind =]
theorem catZeroGeodesic_zero (x y : X) : catZeroGeodesic x y 0 = x :=
  (isGeodesicSegment_catZeroGeodesic x y).source

/-- The canonical geodesic bicombing `[x, y]` ends at `y` at `t = 1`. -/
@[simp, grind =]
theorem catZeroGeodesic_one (x y : X) : catZeroGeodesic x y 1 = y :=
  (isGeodesicSegment_catZeroGeodesic x y).target

/-- The canonical geodesic bicombing `[x, x]` is constant with value `x`. -/
@[simp, grind =]
theorem catZeroGeodesic_self (x : X) (t : ℝ) : catZeroGeodesic x x t = x := by
  have hu : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    (projIcc (0 : ℝ) 1 zero_le_one t).property
  exact (IsGeodesicSpace.exists_isGeodesicSegment x x).choose_spec.eqOn
    (isGeodesicSegment_const x) hu

/-- Joint continuity of the clamped geodesic bicombing $(x, y, t) \mapsto [x, y](t)$ on
$X \times X \times \mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_catZeroGeodesic :
    Continuous (fun p : X × X × ℝ ↦ catZeroGeodesic p.1 p.2.1 p.2.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x, y, t⟩ ε hε
  set M := dist x y + 1
  have hM : 0 < M := by positivity
  set δ := min 1 (ε / (4 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x', y', s⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hxx', hyy', hts⟩ := hdist
  dsimp only at hxx' hyy' hts ⊢
  set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  set v : ℝ := (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).property
  have hv : v ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one s).property
  have huv : |u - v| ≤ |s - t| := by
    simp only [u, v, coe_projIcc]
    rw [max_comm 0 (min 1 t), max_comm 0 (min 1 s), min_comm 1 t, min_comm 1 s]
    refine (abs_max_sub_max_le_abs (min t 1) (min s 1) 0).trans ?_
    cases le_total t 1 <;> cases le_total s 1 <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;>
      linarith [abs_nonneg (s - t), le_abs_self (s - t), neg_le_abs (s - t)]
  have hcat (a b : X) (r : ℝ) :
      catZeroGeodesic a b r = catZeroGeodesic a b (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) := by
    simp only [catZeroGeodesic,
      projIcc_of_mem zero_le_one (projIcc (0 : ℝ) 1 zero_le_one r).property]
  rw [hcat x' y' s, hcat x y t, dist_comm]
  have h1 : dist (catZeroGeodesic x y u) (catZeroGeodesic x' y' u) ≤
      (1 - u) * dist x x' + u * dist y y' :=
    (isGeodesicSegment_catZeroGeodesic x y).dist_le_add
      (isGeodesicSegment_catZeroGeodesic x' y') hu
  have h2 : dist (catZeroGeodesic x' y' u) (catZeroGeodesic x' y' v) =
      |u - v| * dist x' y' :=
    (isGeodesicSegment_catZeroGeodesic x' y').dist_eq u hu v hv
  have hxx'_lt : dist x x' < δ := by rwa [dist_comm] at hxx'
  have hyy'_lt : dist y y' < δ := by rwa [dist_comm] at hyy'
  have hst_lt : |s - t| < δ := by rwa [Real.dist_eq] at hts
  have hx'y' : dist x' y' ≤ dist x y + 2 * δ := by
    have ht1 := dist_triangle4 x' x y y'
    rw [dist_comm x' x] at ht1
    linarith
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ ε / 4 := by
    calc δ * M ≤ (ε / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε / 4 := by field_simp
  have h1_le : (1 - u) * dist x x' + u * dist y y' ≤ δ := by
    have ha := mul_le_mul_of_nonneg_left hxx'_lt.le (sub_nonneg.2 hu.2)
    have hb := mul_le_mul_of_nonneg_left hyy'_lt.le hu.1
    linarith
  have h2_le : |u - v| * dist x' y' ≤ δ * (dist x y + 2) := by
    calc |u - v| * dist x' y' ≤ δ * (dist x y + 2 * δ) :=
          mul_le_mul (huv.trans hst_lt.le) hx'y' dist_nonneg hδ.le
      _ ≤ δ * (dist x y + 2) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have htri := dist_triangle (catZeroGeodesic x y u) (catZeroGeodesic x' y' u)
    (catZeroGeodesic x' y' v)
  have hM_bound : δ + δ * (dist x y + 2) ≤ 3 * (δ * M) := by
    nlinarith [dist_nonneg (x := x) (y := y), hδ.le]
  linarith

/-- Joint continuity of the geodesic bicombing on $(X \times X) \times [0, 1]$. -/
theorem continuous_catZeroGeodesic_unitInterval :
    Continuous (fun p : (X × X) × unitInterval ↦ catZeroGeodesic p.1.1 p.1.2 (p.2 : ℝ)) :=
  continuous_catZeroGeodesic.comp <|
    continuous_fst.fst.prodMk <|
      continuous_fst.snd.prodMk (continuous_subtypeVal.comp continuous_snd)

/-- Every nonempty $\mathrm{CAT}(0)$ metric space is contractible via radial geodesic contraction
to any basepoint. -/
theorem IsCATZeroSpace.contractibleSpace [Nonempty X] : ContractibleSpace X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨{
    toFun := fun p : unitInterval × X ↦ catZeroGeodesic p.2 x₀ (p.1 : ℝ)
    continuous_toFun := continuous_catZeroGeodesic.comp <|
      continuous_snd.prodMk <| continuous_const.prodMk <|
        continuous_subtypeVal.comp continuous_fst
    map_zero_left := fun x ↦ by simp
    map_one_left := fun x ↦ by simp }⟩⟩

end MetricSpace

end TauCeti
