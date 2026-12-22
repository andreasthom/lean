module
public import Bergman.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy

/-! §2.3. Pull back the Fubini–Study form in the horizontal frame chart. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix Polynomial Filter Topology InnerProductSpace Laplacian
open scoped Matrix ComplexOrder InnerProductSpace
variable {m : ℕ}

namespace FS

lemma radial_laplacian (g b : ℝ → ℝ)
    (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (b t) t) (hb : DifferentiableAt ℝ b 0) :
    Δ (fun z : ℂ => g (‖z‖^2)) 0 = 4 * b 0 := by
  let r := fun z : ℂ => ‖z‖^2
  have hr (z : ℂ) : HasFDerivAt r (2 • innerSL ℝ z) z := by
    have h : HasFDerivAt id (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
    simpa [r] using h.norm_sq
  have h : fderiv ℝ (fun z => g (r z)) =ᶠ[𝓝 0] (b ∘ r) • (2 • ⇑(innerSL ℝ (E := ℂ))) := by
    have h0 : Tendsto r (𝓝 0) (𝓝 0) := by simpa [r] using (hr 0).continuousAt.tendsto
    filter_upwards [h0.eventually hg] with z hz
    exact (hz.comp_hasFDerivAt z (hr z)).fderiv
  have hh : DifferentiableAt ℝ (b ∘ r) 0 :=
    (show DifferentiableAt ℝ b (r 0) by simpa [r] using hb).comp 0 (hr 0).differentiableAt
  have hd := hh.hasFDerivAt.smul ((innerSL ℝ (E := ℂ)).hasFDerivAt.const_smul (2 : ℕ))
  have he := (hd.congr_of_eventuallyEq h).fderiv
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  rw [he]
  have hi (x : ℂ) : innerSL ℝ x x = ‖x‖^2 := (innerSL_apply_apply ℝ x x).trans (real_inner_self_eq_norm_sq x)
  simp [Function.comp_def, r, hi]
  ring

def D (A : Mat m) := (1 + (X : ℂ[X]) • A.map C).det

lemma eval_D (A : Mat m) (t : ℂ) : eval t (D A) = (1 + t • A).det := by
  change (evalRingHom t) _ = _
  rw [D, RingHom.map_det, map_add, map_one]
  congr 2
  ext i j
  simp [RingHom.mapMatrix_apply]
  exact mul_comm _ _

lemma D_zero (A : Mat m) : eval 0 (D A) = 1 := by simp [eval_D]

lemma D_deriv (A : Mat m) : eval 0 (derivative (D A)) = A.trace := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp [D, coeff_det_one_add_X_smul_one]

def val (p : ℂ[X]) (t : ℝ) := (eval (t : ℂ) p).re

lemma val_diff (p : ℂ[X]) (t : ℝ) : HasDerivAt (val p) (val (derivative p) t) t :=
  (p.hasDerivAt (t : ℂ)).real_of_complex

lemma log_D (A : Mat m) :
    Δ (fun z : ℂ => Real.log (val (D A) (‖z‖^2))) 0 = 4 * A.trace.re := by
  let p := D A
  have h : val p 0 = 1 := by simp [val, p, D_zero]
  let b := fun t => val (derivative p) t / val p t
  have hb : DifferentiableAt ℝ b 0 := (val_diff _ _).differentiableAt.div
    (val_diff _ _).differentiableAt (by rw [h]; norm_num)
  have he : ∀ᶠ t in 𝓝 0, HasDerivAt (fun x => Real.log (val p x)) (b t) t := by
    filter_upwards [(val_diff p 0).continuousAt.eventually_ne (by rw [h]; norm_num : val p 0 ≠ 0)]
      with t ht
    exact (val_diff p t).log ht
  have hb0 : b 0 = A.trace.re := by simp [b, val, p, D_zero, D_deriv]
  exact (radial_laplacian _ _ he hb).trans (by rw [hb0])

def gram (W : Frame m) := rows W * (rows W)ᴴ

def P (V W : Frame m) (z : ℂ) := pluckerVector (shift V W z)

lemma rows_shift (V W : Frame m) (z : ℂ) :
    rows (shift V W z) = rows V + z • rows W := by
  ext i j
  cases j <;> rfl

lemma polarized {V W : Frame m} (hv : Normalized V) (hw : rows W * (rows V)ᴴ = 0)
    (w z : ℂ) : ⟪P V W w, P V W z⟫_ℂ = eval (z * star w) (D (gram W)) := by
  have hw' : rows V * (rows W)ᴴ = 0 := by
    simpa using congrArg Matrix.conjTranspose hw
  rw [P, P, ← plucker_inner, plucker, rows_shift, rows_shift, eval_D, gram,
    conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, normalized_rows V hv, hw, hw',
    smul_zero, zero_add, add_zero, smul_smul]

lemma laplacian_P {V W : Frame m} (hv : Normalized V) (hw : rows W * (rows V)ᴴ = 0) :
    Δ (fun z => Real.log (‖P V W z‖^2)) 0 = 4 * (gram W).trace.re := by
  have h (z : ℂ) : ‖P V W z‖^2 = val (D (gram W)) (‖z‖^2) := by
    have e := polarized hv hw z z
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
    simpa only [val, Complex.ofReal_re] using congrArg Complex.re e
  simp_rw [h]
  exact log_D _

lemma deriv_P {V W : Frame m} (hv : Normalized V) (hw : rows W * (rows V)ᴴ = 0) (w : ℂ) :
    ⟪P V W w, deriv (P V W) 0⟫_ℂ = star w * (gram W).trace := by
  have h : DifferentiableAt ℂ (P V W) 0 :=
    differentiableAt_euclidean.mpr fun i => (minor_analytic V W i).differentiableAt
  have h₁ : HasDerivAt (fun z => ⟪P V W w, P V W z⟫_ℂ) ⟪P V W w, deriv (P V W) 0⟫_ℂ 0 := by
    exact (innerSL ℂ (P V W w)).hasFDerivAt.comp_hasDerivAt _ h.hasDerivAt
  have h₂ := ((D (gram W)).hasDerivAt ((0 : ℂ) * star w)).comp 0
    ((hasDerivAt_id' (0 : ℂ)).mul_const (star w))
  simp only [Function.comp_def, zero_mul, one_mul, D_deriv] at h₂
  simp_rw [polarized hv hw] at h₁
  exact h₁.unique (by simpa only [mul_comm] using h₂)

lemma deriv_norm {V W : Frame m} (hv : Normalized V) (hw : rows W * (rows V)ᴴ = 0) :
    ‖deriv (P V W) 0‖^2 = (gram W).trace.re := by
  have h : DifferentiableAt ℂ (P V W) 0 :=
    differentiableAt_euclidean.mpr fun i => (minor_analytic V W i).differentiableAt
  let v := deriv (P V W) 0
  have hh (w : ℂ) : ⟪v, P V W w⟫_ℂ = w * star (gram W).trace := by
    rw [← inner_conj_symm, show v = deriv (P V W) 0 from rfl, deriv_P hv hw, ← Complex.star_def,
      star_mul', star_star]
  have h₁ : HasDerivAt (fun z => ⟪v, P V W z⟫_ℂ) ⟪v,v⟫_ℂ 0 :=
    (innerSL ℂ v).hasFDerivAt.comp_hasDerivAt _ h.hasDerivAt
  simp_rw [hh] at h₁
  have he := h₁.unique ((hasDerivAt_id' (0 : ℂ)).mul_const (star (gram W).trace))
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at he
  simpa only [v, Complex.ofReal_re, one_mul, Complex.star_def, Complex.conj_re] using congrArg Complex.re he

/-- With TauCeti's convention the real Laplacian is 4π times the
Fubini–Study form on the derivative of the Plücker curve. -/
theorem pullback {V W : Frame m} (hv : Normalized V)
    (hw : rows W * (rows V)ᴴ = 0) :
    Δ (fun z => Real.log (‖P V W z‖^2)) 0 =
      4 * Real.pi * (TauCeti.fubiniStudyHermitian ℂ (P V W 0)
        (deriv (P V W) 0) (deriv (P V W) 0)).re := by
  have h0 : ‖P V W 0‖^2 = 1 := by
    rw [P, shift_zero, ← plucker_diag, plucker, normalized_rows V hv, det_one, Complex.one_re]
  have h4 : ‖P V W 0‖^4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h0, one_pow]
  rw [laplacian_P hv hw, TauCeti.fubiniStudyHermitian_apply, deriv_P hv hw 0,
    star_zero, zero_mul, mul_zero, sub_zero, h0, h4, mul_one, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, deriv_norm hv hw]
  simp only [Complex.ofReal_one, one_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero]

theorem fubiniStudy (m : ℕ) : FubiniStudy m := by
  intro V W hv hw hn
  change 0 < Δ (fun z => Real.log (‖P V W z‖^2)) 0
  rw [pullback hv hw]
  apply mul_pos (by positivity)
  have h0 : P V W 0 ≠ 0 := by
    have h : ‖P V W 0‖^2 = 1 := by
      rw [P, shift_zero, ← plucker_diag, plucker, normalized_rows V hv, det_one, Complex.one_re]
    intro he
    simp [he] at h
  apply (TauCeti.re_fubiniStudyHermitian_apply_self_pos_iff (𝕜 := ℂ) h0).mpr
  intro h
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  have hz : deriv (P V W) 0 = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    conv_lhs => lhs; rw [← hr]
    rw [inner_smul_left, deriv_P hv hw, star_zero, zero_mul, mul_zero]
  have hp := posSemidef_self_mul_conjTranspose (rows W)
  have he := deriv_norm hv hw
  rw [hz,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  have ht : (gram W).trace = 0 :=
    Complex.ext he.symm (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  exact hn (self_mul_conjTranspose_eq_zero.mp (hp.trace_eq_zero_iff.mp ht))

end FS
end Bergman
