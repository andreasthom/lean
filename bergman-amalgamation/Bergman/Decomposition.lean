module

public import Bergman.Bounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Spectrum

/-! Integer weights of a continuous unitary circle action. The Fourier
coefficient of each orbit is a weight vector. Fourier uniqueness applied
to a scalar matrix coefficient shows that these spaces span. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix MeasureTheory Module
open scoped Matrix InnerProductSpace ComplexConjugate

def CircleSplits : Prop :=
  ∀ {d : ℕ} (π : Circle →ₜ* U d), ∃ (v : U d) (a : Fin d → ℤ),
    ∀ z, (v * π z * v⁻¹).val = diagonal (fun i => (z : ℂ)^a i)

namespace CircleFourier

abbrev S := AddCircle (1 : ℝ)
abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {d : ℕ} (π : Circle →ₜ* U d)

def act (x : S) : E d →ₗ[ℂ] E d := (π x.toCircle).val.toEuclideanLin

lemma act_add (x y : S) (v : E d) :
    act π (x+y) v = act π x (act π y v) := by
  simp only [act, AddCircle.toCircle_add, map_mul, Matrix.UnitaryGroup.mul_val,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply]

lemma act_zero (v : E d) : act π 0 v = v := by
  simp [act, Matrix.toEuclideanLin, Matrix.toLpLin_one]

lemma act_inner (x : S) (v w : E d) :
    ⟪act π x v, act π x w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have h : (π x.toCircle).valᴴ * (π x.toCircle).val = 1 := (π x.toCircle).property.1
  unfold act
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, h,
    Matrix.toLpLin_one, LinearMap.id_apply]

def orbit (v : E d) : C(S, E d) where
  toFun x := act π x v
  continuous_toFun := by
    have hc : Continuous (fun x : S => (π x.toCircle).val) :=
      continuous_subtypeVal.comp ((map_continuous π).comp AddCircle.continuous_toCircle)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
      (hc.matrix_mulVec (continuous_const (y := v.ofLp)))

def V (n : ℤ) : Submodule ℂ (E d) :=
  ⨅ x : S, Module.End.eigenspace (act π x) (AddCircle.fourier n x)

lemma mem_V {v : E d} {n : ℤ} :
    v ∈ V π n ↔ ∀ x : S, act π x v = AddCircle.fourier n x • v := by
  simp only [V, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

lemma coeff_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E d →L[ℂ] F) (f : C(S, E d)) (n : ℤ) :
    L (AddCircle.fourierCoeff f n) = AddCircle.fourierCoeff (fun x => L (f x)) n := by
  have hc : Continuous (fun x : S => AddCircle.fourier (-n) x • f x) :=
    (AddCircle.fourier (-n)).continuous.smul f.continuous
  unfold AddCircle.fourierCoeff
  rw [← L.integral_comp_comm (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [map_smul]

lemma coeff_mem (n : ℤ) (v : E d) :
    AddCircle.fourierCoeff (orbit π v) n ∈ V π n := by
  rw [mem_V]
  intro y
  let L := (act π y).toContinuousLinearMap
  change L _ = _
  rw [coeff_map, AddCircle.fourierCoeff, AddCircle.fourierCoeff]
  let g (x : S) := AddCircle.fourier (-n) x • orbit π v x
  change _ = _ • ∫ x, g x ∂AddCircle.haarAddCircle
  rw [← integral_add_left_eq_self g y, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  change AddCircle.fourier (-n) x • act π y (act π x v) =
    AddCircle.fourier n y • AddCircle.fourier (-n) (y+x) • act π (y+x) v
  rw [← act_add, smul_smul]
  simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
    neg_smul, AddCircle.toCircle_neg, Circle.coe_inv]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

lemma spans : iSup (V π) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro v hv
  let L := innerSL ℂ v
  let f : C(S, ℂ) := ⟨fun x => L (orbit π v x), L.continuous.comp (orbit π v).continuous⟩
  have hz : AddCircle.fourierCoeff f = 0 := by
    funext n
    change AddCircle.fourierCoeff (fun x => L (orbit π v x)) n = 0
    rw [← coeff_map]
    exact (Submodule.mem_orthogonal' _ _).mp hv _ (le_iSup (V π) n (coeff_mem π n v))
  have hs : Summable (AddCircle.fourierCoeff f) := hz.symm ▸ summable_zero
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hs 0
  rw [hz] at h
  have h0 : HasSum (fun _ : ℤ => (0 : ℂ)) (f 0) := by simpa using h
  have he : ⟪v, act π 0 v⟫_ℂ = 0 := h0.unique hasSum_zero
  rw [act_zero, inner_self_eq_zero] at he
  exact he


lemma separate {n m : ℤ} (hne : n ≠ m) :
    ∃ x : S, AddCircle.fourier n x ≠ AddCircle.fourier m x := by
  by_contra! h
  have he : (AddCircle.fourier n : C(S, ℂ)) = AddCircle.fourier m :=
    ContinuousMap.ext h
  apply hne
  apply (AddCircle.orthonormal_fourier (T := 1)).linearIndependent.injective
  unfold AddCircle.fourierLp
  rw [he]

lemma ortho {n m : ℤ} (hne : n ≠ m) : V π n ⟂ V π m := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro v hv w hw
  obtain ⟨x,hx⟩ := separate hne
  have h := act_inner π x v w
  rw [(mem_V π).mp hv, (mem_V π).mp hw, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← one_mul ⟪v,w⟫_ℂ] at h
  by_contra hn
  have he := mul_right_cancel₀ hn (show
      (conj (AddCircle.fourier n x) * AddCircle.fourier m x) * ⟪v,w⟫_ℂ =
      1 * ⟪v,w⟫_ℂ by simpa only [one_mul] using h)
  simp only [AddCircle.fourier_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv] at he
  exact hx ((inv_mul_eq_one₀ (Circle.coe_ne_zero _)).mp he)

lemma adapted :
    ∃ (b : OrthonormalBasis (Fin d) ℂ (E d)) (a : Fin d → ℤ),
      ∀ i, b i ∈ V π (a i) := by
  classical
  have hc : IsCompactElement (⊤ : Submodule ℂ (E d)) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (V π) (spans π).ge
  let W : s → Submodule ℂ (E d) := fun i => V π i.val
  have ht : iSup W = ⊤ := by
    rw [eq_top_iff, iSup_subtype]
    exact hs
  have ho : OrthogonalFamily ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun _ _ h => ortho π (Subtype.val_injective.ne h)
  have hi := ho.isInternal_iff.mpr (Submodule.orthogonal_eq_bot_iff.mpr ht)
  have hd : finrank ℂ (E d) = d := finrank_euclideanSpace_fin
  exact ⟨hi.subordinateOrthonormalBasis hd ho,
    fun i => (hi.subordinateOrthonormalBasisIndex hd i ho).val,
    fun i => hi.subordinateOrthonormalBasis_subordinate hd i ho⟩

end CircleFourier

open CircleFourier in
theorem circle_splits : CircleSplits := by
  intro d π
  obtain ⟨b,a,ha⟩ := adapted π
  let e := EuclideanSpace.basisFun (Fin d) ℂ
  let u : U d := ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b⟩
  have entry (i j : Fin d) : u.val i j = b j i := by
    change e.toBasis.toMatrix b i j = _
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  refine ⟨u⁻¹,a,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective z
  rw [AddCircle.homeomorphCircle_apply]
  have h : (π x.toCircle).val * u.val =
      u.val * diagonal (fun i => (x.toCircle : ℂ)^a i) := by
    ext i j
    have hj := (mem_V π).mp (ha j) x
    have hi := congrArg (fun v : E d => v i) hj
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [entry]
    simp only [act, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, AddCircle.fourier_apply,
      AddCircle.toCircle_zsmul, Circle.coe_zpow] at hi
    rw [hi, mul_comm]
  rw [inv_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.inv_val, mul_assoc, h, ← mul_assoc, u.property.1, one_mul]

end Bergman
