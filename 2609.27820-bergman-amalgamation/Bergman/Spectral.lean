module

public import Bergman.Weights
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral

/-! Compact averaging for the point-separation part of Peter–Weyl. -/
@[expose] public noncomputable section
namespace Bergman.HilbertAction
open MeasureTheory Module InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Action (G : Type u) [Group G] [TopologicalSpace G] (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  act : G → E →ₗᵢ[ℂ] E
  one : ∀ v, act 1 v = v
  mul : ∀ x y v, act (x*y) v = act x (act y v)
  cont : ∀ v, Continuous (fun x => act x v)

variable (ρ : Action G E)

lemma translate_inner (x : G) (v w : E) :
    ⟪ρ.act x v, w⟫_ℂ = ⟪v, ρ.act x⁻¹ w⟫_ℂ := by
  conv_rhs => rw [← (ρ.act x).inner_map_map, ← ρ.mul, mul_inv_cancel, ρ.one]

lemma rank_compact (v : E) : IsCompactOperator (rankOne ℂ v v) := by
  have hc : IsCompactOperator (id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  exact (hc.comp_clm (innerSL ℂ v)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ v)

variable [CompleteSpace E] [IsTopologicalGroup G] [CompactSpace G]

set_option maxHeartbeats 1000000 in
lemma averaging (v : E) (hv : v ≠ 0) :
    ∃ T : E →L[ℂ] E, IsCompactOperator T ∧ T.toLinearMap.IsSymmetric ∧ T v ≠ 0 ∧
      ∀ (x : G) (w : E), T (ρ.act x w) = ρ.act x (T w) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let F (g : G) := rankOne ℂ (ρ.act g v) (ρ.act g v)
  have hc : Continuous F :=
    ((StrongDual.smulRightL ℂ E E).continuous.comp
      ((innerSL ℂ).continuous.comp (ρ.cont v))).clm_apply (ρ.cont v)
  have hi : Integrable F μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' (w : E) : Integrable (fun g => F g w) μ :=
    (hc.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T := ∫ g, F g ∂μ
  have app (w : E) : T w = ∫ g, F g w ∂μ := ContinuousLinearMap.integral_apply hi w
  refine ⟨T,?_,?_,?_,?_⟩
  · let S := (compactOperator (RingHom.id ℂ) E E).restrictScalars ℝ
    have hS : IsClosed (S : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
    let : CompleteSpace S := hS.completeSpace_coe
    let f (g) : S := ⟨F g,rank_compact _⟩
    have hfc : Continuous f := by apply Continuous.subtype_mk; exact hc
    have hfi : Integrable f μ :=
      hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : T = S.subtypeL (∫ g, f g ∂μ) := by
      change (∫ g, S.subtypeL (f g) ∂μ) = _
      exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := E →L[ℂ] E)
        (E := ↥S) S.subtypeL hfi
    rw [he]
    exact (∫ g, f g ∂μ).property
  · intro w z
    change ⟪T w,z⟫_ℂ = ⟪w,T z⟫_ℂ
    rw [app, app, ← inner_conj_symm, ← integral_inner (hi' w), ← integral_conj,
      ← integral_inner (hi' z)]
    apply integral_congr_ae
    filter_upwards with g
    rw [inner_conj_symm]
    exact isSymmetric_rankOne_self _ _ _
  · intro hz
    have hf : Continuous (fun g => ‖⟪ρ.act g v, v⟫_ℂ‖^2) :=
      ((ρ.cont v).inner continuous_const).norm.pow 2
    have hpos : 0 < ∫ g, ‖⟪ρ.act g v, v⟫_ℂ‖^2 ∂μ :=
      integral_pos_of_integrable_nonneg_ne_zero hf
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun _ => sq_nonneg _) (x := 1) (by simp [ρ.one,hv])
    have he (g) : ⟪v,F g v⟫_ℂ = ((‖⟪ρ.act g v, v⟫_ℂ‖^2 : ℝ) : ℂ) := by
      unfold F
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm v (ρ.act g v),
        Complex.mul_conj, Complex.sq_norm]
    have h0 : ⟪v,T v⟫_ℂ = 0 := by rw [hz,inner_zero_right]
    rw [app, ← integral_inner (hi' v)] at h0
    simp_rw [he] at h0
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
    exact hpos.ne' h0
  · intro x w
    have he (g) : F (x*g) (ρ.act x w) = ρ.act x (F g w) := by
      simp only [F, rankOne_apply, ρ.mul, LinearIsometry.inner_map_map, map_smul]
    rw [app, app, ← integral_mul_left_eq_self (fun g => F g (ρ.act x w)) x]
    simp_rw [he]
    exact (ρ.act x).toContinuousLinearMap.integral_comp_comm (hi' w)

lemma separates {x y : G} {w : E} (h : ρ.act x w ≠ ρ.act y w) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
      (∀ g v, v ∈ V → ρ.act g v ∈ V) ∧ ∃ v ∈ V, ρ.act x v ≠ ρ.act y v := by
  let v := ρ.act x w - ρ.act y w
  obtain ⟨T,hc,hs,hn,ht⟩ := averaging ρ v (sub_ne_zero.mpr h)
  let V (a : ℂ) := Module.End.eigenspace T.toLinearMap a
  have stable (a : ℂ) (g : G) (b : E) (hb : b ∈ V a) : ρ.act g b ∈ V a := by
    have ha : T b = a • b := Module.End.mem_eigenspace_iff.mp hb
    apply Module.End.mem_eigenspace_iff.mpr
    change T (ρ.act g b) = _
    rw [ht, ha, map_smul]
  by_contra! hbad
  apply hn
  have hmem : T v ∈ (iSup V)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro a
    rw [Submodule.mem_orthogonal']
    intro b hb
    have ha : T b = a • b := Module.End.mem_eigenspace_iff.mp hb
    rw [hs.apply_clm,ha,inner_smul_right]
    by_cases h0 : a = 0
    · simp [h0]
    have hxy := hbad (V a) (ContinuousLinearMap.finite_dimensional_eigenspace hc a h0) (stable a)
    have he : ρ.act x⁻¹ b = ρ.act y⁻¹ b := by
      apply (ρ.act y).injective
      rw [← hxy _ (stable a x⁻¹ b hb), ← ρ.mul, ← ρ.mul, mul_inv_cancel, mul_inv_cancel,
        ρ.one]
    simp only [v, inner_sub_left, translate_inner ρ, he, sub_self, mul_zero]
  have hb : (iSup V)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
  rw [hb] at hmem
  exact hmem

end Bergman.HilbertAction
