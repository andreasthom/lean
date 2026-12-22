module
public import NonSofic.Comparison
public import NonSofic.PaperLib.Topology.GeodesicQuasiIsometry

@[expose] public noncomputable section
namespace NonSofic
open Set
open scoped Pointwise

variable {H Y : Type} [Group H] [MetricSpace Y]

/-- The orbit estimate in the Švarc–Milnor argument. With an R-dense
orbit take every element moving its base point at most 2R + 1.
Each step towards the target shortens the remaining distance by at least 1. -/
theorem orbit_embedding [Nonempty Y] [ProperSpace Y] (hcat : CATon (Set.univ : Set Y))
    (ρ : H →* (Y ≃ᵢ Y)) (h : Geometric ρ) :
    ∃ (S : Set H) (hS : Group.IsFiniteSymmGenSet S) (D : ℝ) (o : Y),
      @Metric.IsQuasiIsometricEmbedding H Y hS.wordMetricSpace.toPseudoMetricSpace _
        D 1 (fun g => ρ g o) := by
  classical
  let o : Y := Classical.arbitrary Y
  obtain ⟨K,hK,hcov⟩ := h.2
  obtain ⟨R,hR,hRK⟩ := hK.isBounded.subset_closedBall_lt 0 o
  have dense (x : Y) : ∃ a : H, dist x (ρ a o) ≤ R := by
    obtain ⟨a,y,hy,rfl⟩ := hcov x
    exact ⟨a,by rw [(ρ a).dist_eq]; exact Metric.mem_closedBall.mp (hRK hy)⟩
  let D := 2*R+1
  have hD : 1 ≤ D := by dsimp [D]; linarith
  let L (g : H) := dist o (ρ g o)
  let S := {g : H | L g ≤ D}
  have translate (a b : H) : dist (ρ a o) (ρ b o) = L (a⁻¹*b) := by
    unfold L
    rw [← (ρ a).dist_eq o (ρ (a⁻¹*b) o), ← IsometryEquiv.mul_apply, ← map_mul,
      mul_inv_cancel_left]
  have finite : S.Finite := by
    apply (h.1 _ (isCompact_closedBall o D)).subset
    intro g hg
    exact ⟨o,Metric.mem_closedBall.mpr (by rw [dist_self]; linarith),
      Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hg)⟩
  have unit : (1 : H) ∈ S := by
    change dist o (ρ 1 o) ≤ D
    simpa using (show 0 ≤ D by linarith)
  have symm : S⁻¹ = S := by
    ext g
    change L g⁻¹ ≤ D ↔ L g ≤ D
    have e : L g⁻¹ = L g := by simpa [L,dist_comm] using (translate g 1).symm
    rw [e]
  have steps (n : ℕ) (g : H) (hg : L g ≤ n + D) : g ∈ S^(n+1) := by
    induction n generalizing g with
    | zero =>
      rw [zero_add,pow_one]
      exact (show L g ≤ D by simpa using hg)
    | succ n ih =>
      rw [pow_succ']
      by_cases hg' : L g ≤ D
      · exact Set.mem_mul.mpr ⟨g,hg',1,Set.one_mem_pow unit,mul_one g⟩
      have far : R+1 ≤ dist o (ρ g o) := by change R+1 ≤ L g; dsimp [D] at hg'; linarith
      obtain ⟨z,_,hz,hz'⟩ := hcat.1 o trivial (ρ g o) trivial (R+1) (by linarith) far
      obtain ⟨a,ha⟩ := dense z
      have haS : a ∈ S := by
        change dist o (ρ a o) ≤ 2*R+1
        linarith [dist_triangle o z (ρ a o)]
      refine Set.mem_mul.mpr ⟨a,haS,a⁻¹*g,ih _ ?_,mul_inv_cancel_left _ _⟩
      rw [← translate]
      rw [Nat.cast_succ] at hg
      unfold L at hg
      linarith [dist_triangle (ρ a o) z (ρ g o),dist_comm z (ρ a o)]
  have repr (g : H) : g ∈ S^(⌊L g⌋₊+1) :=
    steps _ g (by linarith [Nat.lt_floor_add_one (L g)])
  have hS : Group.IsFiniteSymmGenSet S := by
    refine Group.isFiniteSymmGenSet_iff.mpr ⟨finite,unit,symm,top_unique ?_⟩
    have inside (n : ℕ) : S^n ⊆ (Subgroup.closure S : Set H) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        intro x hx
        obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
        exact (Subgroup.closure S).mul_mem (ih ha) (Subgroup.subset_closure hb)
    exact fun g _ => inside _ (repr g)
  have upper (n : ℕ) (g : H) (hg : g ∈ S^n) : L g ≤ D*n := by
    induction n generalizing g with
    | zero =>
      simp at hg
      simp [hg,L]
    | succ n ih =>
      rw [pow_succ] at hg
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hg
      have htri := dist_triangle o (ρ a o) (ρ (a*b) o)
      rw [translate,inv_mul_cancel_left] at htri
      change L (a*b) ≤ L a + L b at htri
      rw [Nat.cast_succ]
      linarith [ih a ha,show L b ≤ D from hb]
  refine ⟨S,hS,D,o,?_⟩
  let wordMetric : MetricSpace H := hS.wordMetricSpace
  refine Metric.isQuasiIsometricEmbedding_iff.mpr ⟨hD,zero_le_one,?_⟩
  intro a b
  rw [hS.wordMetricSpace_dist,Group.cayleyWordDist_def,translate]
  let g := a⁻¹*b
  have le : Group.cayleyWordLength S g ≤ ⌊L g⌋₊ + 1 :=
    Group.cayleyWordLength_le_of_mem (by rw [Group.cayleyBall_def]; exact repr g)
  have le' : (Group.cayleyWordLength S g : ℝ) ≤ L g + 1 := by
    have hh : (Group.cayleyWordLength S g : ℝ) ≤ ((⌊L g⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr le
    rw [Nat.cast_add,Nat.cast_one] at hh
    exact hh.trans (add_le_add_left (Nat.floor_le (show 0 ≤ L g from dist_nonneg)) 1)
  constructor
  · have hh := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (Group.cayleyWordLength S g))
      (inv_le_one_of_one_le₀ hD)
    exact sub_le_iff_le_add.mpr (hh.trans le')
  · apply le_trans (upper (Group.cayleyWordLength S g) g ?_) (le_add_of_nonneg_right zero_le_one)
    rw [← Group.cayleyBall_def]
    exact hS.mem_cayleyBall_cayleyWordLength g

theorem orbit_hyperbolic [Nonempty Y] [ProperSpace Y] (hcat : CATon (Set.univ : Set Y))
    (ρ : H →* (Y ≃ᵢ Y)) (h : Geometric ρ) : Hyperbolic H := by
  have := midpoint_comparison hcat
  have : Metric.IsGromovHyperbolic Y := Metric.IsCATNegOneSpace.isGromovHyperbolic
  obtain ⟨S,hS,D,o,hf⟩ := orbit_embedding hcat ρ h
  let wordMetric : MetricSpace H := hS.wordMetricSpace
  have : Metric.IsRoughlyGeodesic H := hS.isRoughlyGeodesic
  have hh : Metric.IsGromovHyperbolic H :=
    Metric.IsQuasiIsometricEmbedding.isGromovHyperbolic_of_isRoughlyGeodesic hf
  obtain ⟨δ,hδ⟩ := (Metric.isGromovHyperbolic_iff H).mp hh
  obtain ⟨hp,hfour⟩ := Metric.isGromovHyperbolicWith_iff_four_point.mp hδ
  refine ⟨S,hS.finite,hS.one_mem,hS.inv_eq_self,hS.closure_eq_top,δ,hp,?_⟩
  intro x y z w
  have de (a b : H) : dist a b = ((sInf {n : ℕ | a⁻¹ * b ∈ S ^ n} : ℕ) : ℝ) := by
    rw [hS.wordMetricSpace_dist,Group.cayleyWordDist_def,Group.cayleyWordLength_def]
    simp only [Group.cayleyBall_def]
  simpa only [de] using hfour x y z w

end NonSofic
