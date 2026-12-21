module

public import Bergman.Amalgamation
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FinCases

/-! A unit eigenvector determines a special unitary change of basis.
In dimension three a real special orthogonal matrix has a fixed axis. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Module
open scoped Matrix InnerProductSpace

abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

namespace Axes
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev SU (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := ↥(specialUnitaryGroup (Fin n) 𝕜)

instance topologicalSU : IsTopologicalGroup (SU 𝕜 n) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.star

lemma adj (a : SU 𝕜 n) : a.valᴴ = adjugate a.val := by
  have ha := mem_specialUnitaryGroup_iff.mp a.property
  calc
    _ = a.valᴴ * (a.val * adjugate a.val) := by rw [mul_adjugate, ha.2, one_smul, mul_one]
    _ = _ := by rw [← mul_assoc, show a.valᴴ * a.val = 1 from ha.1.1, one_mul]

lemma align (a : SU 𝕜 (n+1)) (c : 𝕜) (v : EuclideanSpace 𝕜 (Fin (n+1)))
    (hv : v ≠ 0) (he : a.val.toEuclideanLin v = c • v) :
    ∃ h : SU 𝕜 (n+1), ∀ i, (h⁻¹ * a * h).val i 0 = c * (1 : Matrix (Fin (n+1)) (Fin (n+1)) 𝕜) i 0 := by
  classical
  let w := (‖v‖⁻¹ : 𝕜) • v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hew : a.val.toEuclideanLin w = c • w := by
    unfold w
    rw [map_smul, he, smul_comm]
  let f : Fin (n+1) → EuclideanSpace 𝕜 (Fin (n+1)) := fun _ => w
  have hf : Orthonormal 𝕜 (({0} : Set (Fin (n+1))).domRestrict f) := by
    exact ⟨fun _ => hw, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = w := hb 0 (Set.mem_singleton _)
  let e := EuclideanSpace.basisFun (Fin (n+1)) 𝕜
  let P := e.toBasis.toMatrix b
  have hP : P ∈ unitaryGroup _ 𝕜 := e.toMatrix_orthonormalBasis_mem_unitary b
  have hdet := Matrix.det_of_mem_unitary hP
  let t (i : Fin (n+1)) := if i = 0 then star P.det else 1
  have ht : diagonal t ∈ unitaryGroup _ 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [t,h]
    exact hdet.1
  have hU : P * diagonal t ∈ specialUnitaryGroup _ 𝕜 := by
    rw [mem_specialUnitaryGroup_iff, det_mul, det_diagonal]
    exact ⟨(unitaryGroup _ 𝕜).mul_mem hP ht, by simpa [t] using hdet.2⟩
  let h : SU 𝕜 (n+1) := ⟨_,hU⟩
  have col0 : h.val.col 0 = t 0 • w.ofLp := by
    funext i
    change (P * diagonal t) i 0 = t 0 * w i
    rw [mul_diagonal, mul_comm, show P i 0 = w i by
      rw [show P = e.toBasis.toMatrix b by rfl, Basis.toMatrix_apply, hb0,
        OrthonormalBasis.coe_toBasis_repr_apply]
      exact EuclideanSpace.basisFun_repr _ _ _ _]
  have hwv : a.val *ᵥ w.ofLp = c • w.ofLp := congrArg WithLp.ofLp hew
  have hcol : a.val *ᵥ h.val.col 0 = c • h.val.col 0 := by
    rw [col0, mulVec_smul, hwv, smul_comm]
  have hleft : (h⁻¹).val * h.val = 1 := h.property.1.1
  refine ⟨h,fun i => ?_⟩
  change ((h⁻¹).val * a.val * h.val) i 0 = _
  have hx : ((h⁻¹).val * a.val) *ᵥ h.val.col 0 = c • (1 : Matrix (Fin (n+1)) (Fin (n+1)) 𝕜).col 0 := by
    rw [← mulVec_mulVec, hcol, mulVec_smul, ← mulVec_single_one,
      mulVec_mulVec, hleft, mulVec_single_one]
  exact congrFun hx i


lemma unitCircle (c : ℂ) (hc : Complex.normSq c = 1) : ∃ z : Circle, (z : ℂ) = c := by
  refine ⟨⟨c, ?_⟩, rfl⟩
  change c ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right]
  rw [Complex.normSq_eq_norm_sq] at hc
  nlinarith [norm_nonneg c]

def phase (z : Circle) : Mat 2 := !![(z : ℂ), 0; 0, star (z : ℂ)]

lemma phase_ok (z : Circle) : phase z ∈ specialUnitaryGroup _ ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [Complex.star_def] at h
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phase, Matrix.mul_apply, Fin.sum_univ_succ, h, mul_comm ((starRingEnd ℂ) (z : ℂ)) (z : ℂ)]
  · simp [phase, det_fin_two, h]

def intoSU : Circle →ₜ* SU2 where
  toFun z := ⟨phase z,phase_ok z⟩
  map_one' := by
    apply Subtype.ext
    change phase 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phase]
  map_mul' z w := by
    apply Subtype.ext
    change phase (z*w) = phase z * phase w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phase, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [phase] <;> fun_prop

lemma phase_form (a : SU2) (ha : a.val 1 0 = 0) : ∃ z : Circle, a = intoSU z := by
  have he := adj a
  rw [adjugate_fin_two] at he
  have h01 : a.val 0 1 = 0 := by
    simpa [ha] using (congrArg (fun M => M 0 1) he).symm
  have h11 : a.val 1 1 = star (a.val 0 0) := by
    simpa using (congrArg (fun M => M 0 0) he).symm
  have hd := (mem_specialUnitaryGroup_iff.mp a.property).2
  rw [det_fin_two, ha, mul_zero, sub_zero, h11, Complex.star_def, Complex.mul_conj] at hd
  obtain ⟨z,hz⟩ := unitCircle (a.val 0 0) (by exact_mod_cast hd)
  refine ⟨z, Subtype.ext ?_⟩
  change a.val = phase z
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase, hz, ha, h01, h11]

def rotation (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re]

lemma rotation_ok (z : Circle) : rotation z ∈ specialOrthogonalGroup _ ℝ := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith
  · simp [rotation, det_fin_three, h]

def intoSO : Circle →ₜ* SO3 where
  toFun z := ⟨rotation z,rotation_ok z⟩
  map_one' := by
    apply Subtype.ext
    change rotation 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  map_mul' z w := by
    apply Subtype.ext
    change rotation (z*w) = rotation z * rotation w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation, Matrix.mul_apply, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im] <;> ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rotation] <;> fun_prop

lemma rotation_form (a : SO3) (h0 : a.val 0 0 = 1) (h1 : a.val 1 0 = 0)
    (h2 : a.val 2 0 = 0) : ∃ z : Circle, a = intoSO z := by
  have he := adj a
  rw [adjugate_fin_three] at he
  have h01 : a.val 0 1 = 0 := by simpa [h1,h2] using congrArg (fun M => M 1 0) he
  have h02 : a.val 0 2 = 0 := by simpa [h1,h2] using congrArg (fun M => M 2 0) he
  have h22 : a.val 2 2 = a.val 1 1 := by simpa [h0,h1] using congrArg (fun M => M 2 2) he
  have h12 : a.val 1 2 = -a.val 2 1 := by simpa [h0,h2] using congrArg (fun M => M 2 1) he
  have hd := (mem_specialOrthogonalGroup_iff.mp a.property).2
  simp [det_fin_three,h0,h1,h2,h12,h22] at hd
  let c : ℂ := ⟨a.val 1 1, a.val 2 1⟩
  obtain ⟨z,hz⟩ := unitCircle c (by simpa [c, Complex.normSq_apply] using hd)
  refine ⟨z, Subtype.ext ?_⟩
  change a.val = rotation z
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation,hz,c,h0,h1,h2,h01,h02,h22,h12]

lemma fixed_axis (a : SO3) : ∃ v : EuclideanSpace ℝ (Fin 3),
    v ≠ 0 ∧ a.val.toEuclideanLin v = (1 : ℝ) • v := by
  have h := mem_specialOrthogonalGroup_iff.mp a.property
  have ht : a.val * a.valᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp h.1
  have eq : a.val - 1 = a.val * (1 - a.val)ᵀ := by
    rw [transpose_sub, transpose_one, Matrix.mul_sub, mul_one, ht]
  have det : (a.val - 1).det = 0 := by
    have e := congrArg Matrix.det eq
    rw [det_mul, h.2, one_mul, det_transpose, ← neg_sub a.val, det_neg,
      Fintype.card_fin] at e
    norm_num at e
    linarith
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
  refine ⟨WithLp.toLp 2 v, fun h => hv (congrArg WithLp.ofLp h), ?_⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, he, one_smul]

end Axes

open Axes in
def suTorus : Torus SU2 where
  t := intoSU
  inj := by
    intro z w h
    exact Circle.ext (congrArg (fun a : SU2 => a.val 0 0) h)
  covers a := by
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue a.val.toEuclideanLin
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    obtain ⟨h,hh⟩ := align (n := 1) a c v hv.2 hv.apply_eq_smul
    obtain ⟨z,hz⟩ := phase_form (h⁻¹ * a * h) (by simpa using hh 1)
    exact ⟨h,z,by rw [← hz]; group⟩

open Axes in
def soTorus : Torus SO3 where
  t := intoSO
  inj := by
    intro z w h
    apply Circle.ext
    exact Complex.ext (congrArg (fun a : SO3 => a.val 1 1) h)
      (congrArg (fun a : SO3 => a.val 2 1) h)
  covers a := by
    obtain ⟨v,hv,he⟩ := fixed_axis a
    obtain ⟨h,hh⟩ := align (n := 2) a 1 v hv he
    obtain ⟨z,hz⟩ := rotation_form (h⁻¹ * a * h) (by simpa using hh 0)
      (by simpa using hh 1) (by simpa using hh 2)
    exact ⟨h,z,by rw [← hz]; group⟩

end Bergman
