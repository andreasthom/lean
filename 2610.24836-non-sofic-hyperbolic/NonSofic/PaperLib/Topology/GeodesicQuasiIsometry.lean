/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/Topology/GeodesicQuasiIsometry.lean
Also https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/GeometricGroupTheory/MilnorSchwarz.lean#L54-L81
Selected declarations and reduced imports.
-/
module
public import NonSofic.PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import NonSofic.PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import TauCeti.Topology.MetricSpace.Length

@[expose] public section

open scoped Pointwise

namespace Group

section WordMetricRoughGeodesic

variable {G : Type*} [Group G]

/-- For any generating subset $A \subseteq G$ ($\langle A \rangle = G$), the word-metric space
`Group.WithWordDist A` is $0$-roughly geodesic. -/
theorem isRoughlyGeodesicWith_zero_withWordDist {A : Set G} [Fact (Subgroup.closure A = ⊤)] :
    Metric.IsRoughlyGeodesicWith 0 (WithWordDist A) := by
  refine Metric.isRoughlyGeodesicWith_iff.mpr ⟨le_rfl, fun x y ↦ ?_⟩
  obtain ⟨γ, h0, hN, hγ⟩ := exists_isometric_geodesic_withWordDist x y
  refine ⟨wordLength A (x.toGroup⁻¹ * y.toGroup), γ, h0, hN, fun i j hij hjN ↦ ?_⟩
  rw [hγ i (hij.trans hjN) j hjN, abs_sub_comm (i : ℝ) (j : ℝ),
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)), sub_self, abs_zero]

/-- For any generating subset $A \subseteq G$, `Group.WithWordDist A` is roughly geodesic. -/
instance instIsRoughlyGeodesicWithWordDist {A : Set G} [Fact (Subgroup.closure A = ⊤)] :
    Metric.IsRoughlyGeodesic (WithWordDist A) :=
  isRoughlyGeodesicWith_zero_withWordDist.isRoughlyGeodesic

end WordMetricRoughGeodesic

end Group

open Set
namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- Every geodesic pseudometric space is $1$-roughly geodesic by slicing a geodesic segment at
uniform steps $i / \max(1, \lceil d(x, y) \rceil)$ (including when $d(x, y) = 0$). -/
theorem IsGeodesicSpace.isRoughlyGeodesicWith_one [IsGeodesicSpace X] :
    Metric.IsRoughlyGeodesicWith 1 X := by
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  let d : ℝ := dist x y; let N : ℕ := max 1 ⌈d⌉₊
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈d⌉₊)
  have hd_le_N : d ≤ N := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
  have hN_le : (N : ℝ) ≤ d + 1 := by
    by_cases h : ⌈d⌉₊ = 0
    · rw [show N = 1 by simp [N, h]]; push_cast; linarith [dist_nonneg (x := x) (y := y)]
    · rw [show N = ⌈d⌉₊ from max_eq_right (Nat.pos_of_ne_zero h)]
      exact (Nat.ceil_lt_add_one dist_nonneg).le
  refine ⟨N, fun i ↦ γ ((i : ℝ) / N), by simp [hγ.source],
    by dsimp only; rw [div_self hN_pos.ne', hγ.target], fun i j hij hjN ↦ ?_⟩
  have hi : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hij.trans hjN)⟩
  have hj : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
  have hij_nn : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hij_le : (j : ℝ) - i ≤ N := by
    linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hdist : dist (γ ((i : ℝ) / N)) (γ ((j : ℝ) / N)) = ((j : ℝ) - i) / N * d := by
    rw [hγ.dist_eq _ hi _ hj, ← sub_div, abs_div, abs_sub_comm, abs_of_nonneg hij_nn,
      abs_of_pos hN_pos]
  rw [hdist, show (j : ℝ) - i - ((j : ℝ) - i) / N * d = (((j : ℝ) - i) / N) * (N - d) by
      field_simp [hN_pos.ne'],
    abs_of_nonneg (mul_nonneg (div_nonneg hij_nn hN_pos.le) (sub_nonneg.mpr hd_le_N))]
  nlinarith [(div_le_one hN_pos).mpr hij_le, div_nonneg hij_nn hN_pos.le]

/-- Low-priority instance upgrading every geodesic pseudometric space to `Metric.IsRoughlyGeodesic`.
-/
instance (priority := low) IsGeodesicSpace.toIsRoughlyGeodesic [IsGeodesicSpace X] :
    Metric.IsRoughlyGeodesic X := IsGeodesicSpace.isRoughlyGeodesicWith_one.isRoughlyGeodesic

end TauCeti

namespace Group

variable {G : Type*} [Group G]

/-- Explicit isometric equivalence between `(G, hS.wordMetricSpace)` and `Group.WithWordDist S`. -/
noncomputable def IsFiniteSymmGenSet.wordMetricEquivWithWordDist {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
    G ≃ᵢ WithWordDist S :=
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  { toFun := WithWordDist.ofGroup, invFun := WithWordDist.toGroup,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_withWordDist, wordDist_def, WithWordDist.toGroup_ofGroup,
        WithWordDist.toGroup_ofGroup]
      change (wordLength S (x⁻¹ * y) : ℝ) = (cayleyWordDist S x y : ℝ)
      rw [cayleyWordDist_def, cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self] }

/-- For any `Group.IsFiniteSymmGenSet S`, `(G, hS.wordMetricSpace)` is $0$-roughly geodesic. -/
theorem IsFiniteSymmGenSet.isRoughlyGeodesicWith_zero {S : Set G} (hS : IsFiniteSymmGenSet S) :
    @Metric.IsRoughlyGeodesicWith 0 G hS.wordMetricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  refine ⟨le_rfl, fun x y ↦ ?_⟩
  obtain ⟨N, γ, h0, hN, hγ⟩ := (isRoughlyGeodesicWith_zero_withWordDist (A := S)).2
    (.ofGroup x) (.ofGroup y)
  refine ⟨N, fun i ↦ (γ i).toGroup, congrArg WithWordDist.toGroup h0,
    congrArg WithWordDist.toGroup hN, fun i j hij hjN ↦ ?_⟩
  have hdist : dist (γ i).toGroup (γ j).toGroup = dist (γ i) (γ j) :=
    (hS.wordMetricEquivWithWordDist.dist_eq (γ i).toGroup (γ j).toGroup).symm
  simpa only [hdist] using hγ hij hjN

/-- For any `Group.IsFiniteSymmGenSet S`, `(G, hS.wordMetricSpace)` is roughly geodesic. -/
theorem IsFiniteSymmGenSet.isRoughlyGeodesic {S : Set G} (hS : IsFiniteSymmGenSet S) :
    @Metric.IsRoughlyGeodesic G hS.wordMetricSpace.toPseudoMetricSpace :=
  @Metric.IsRoughlyGeodesicWith.isRoughlyGeodesic 0 G hS.wordMetricSpace.toPseudoMetricSpace
    hS.isRoughlyGeodesicWith_zero

end Group
