module

public import Bergman.Frames
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Strict Cauchy–Schwarz for the Plücker kernel, by orthogonal projection
of one normalized frame onto the row space of the other. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Polynomial
open scoped Matrix ComplexOrder

variable {m : ℕ}

lemma strict_product {I : Type} [Fintype I] (f : I → ℝ)
    (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) (j : I) (hj : f j < 1) :
    (∏ i, f i) < 1 := by
  classical
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (h₀ j)
    (Finset.prod_le_one₀ (fun i _ => h₀ i) (fun i _ => h₁ i))) hj


lemma psd_contraction (M : Mat m) (hm : M.PosSemidef) (hc : (1-M).PosSemidef)
    (hd : M.det = 1) : M = 1 := by
  let V := hm.1.eigenvectorUnitary
  let μ := hm.1.eigenvalues
  have he : star V.val * M * V.val = diagonal (fun i => (μ i : ℂ)) :=
    by
      have h := hm.1.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
      exact h
  have hp := hc.conjTranspose_mul_mul_same V.val
  rw [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      V.property.1, he, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff] at hp
  have hle (i) : μ i ≤ 1 := by
    have := (Complex.nonneg_iff.mp (hp i)).1
    simpa using this
  have hprod : ∏ i, μ i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, Complex.ofReal_one, ← hd, hm.1.det_eq_prod_eigenvalues]
    rfl
  have hone (i) : μ i = 1 := by
    apply (hle i).eq_or_lt.resolve_right
    intro hi
    exact (strict_product μ (fun j => hm.eigenvalues_nonneg j) hle i hi).ne hprod
  have hh : star V.val * M * V.val = 1 := by simp [he, hone]
  calc
    M = V.val * (star V.val * M * V.val) * star V.val := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, V.property.2, Matrix.one_mul,
        Matrix.mul_assoc, V.property.2, Matrix.mul_one]
    _ = 1 := by rw [hh, Matrix.mul_one, V.property.2]

def rows (V : Frame m) := Matrix.fromCols V.A V.B

lemma rows_mul (V W : Frame m) : rows V * (rows W)ᴴ = V.A * W.Aᴴ + V.B * W.Bᴴ := by
  rw [rows, rows, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma plucker (V W : Frame m) : frameKernel 1 V W = (rows V * (rows W)ᴴ).det := by
  have h : factors 1 = {-1} := by
    simpa [factors, sub_eq_add_neg] using Polynomial.roots_X_sub_C (-1 : ℂ)
  rw [rows_mul]
  simp [frameKernel, pencil, h, add_comm]

lemma normalized_rows (V : Frame m) (h : Normalized V) : rows V * (rows V)ᴴ = 1 :=
  (rows_mul _ _).trans h

/-- Equality in the determinant bound forces all residual rows to vanish. -/
lemma rows_eq (V W : Frame m) (hv : Normalized V) (hw : Normalized W)
    (h : ‖frameKernel 1 V W‖^2 = 1) :
    ∃ M : Mat m, M.det ≠ 0 ∧ rows V = M * rows W := by
  let M := rows V * (rows W)ᴴ
  let D := rows V - M * rows W
  have he : D * (rows W)ᴴ = 0 := by
    unfold D
    rw [Matrix.sub_mul, Matrix.mul_assoc, normalized_rows W hw, Matrix.mul_one]
    exact sub_self _
  have proj : D * Dᴴ = 1 - M * Mᴴ := by
    have hm : rows W * (rows V)ᴴ = Mᴴ := by simp [M]
    calc
      _ = D * (rows V)ᴴ - D * (rows W)ᴴ * Mᴴ := by
        conv_lhs => rhs; unfold D
        rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = _ := by
        rw [he, Matrix.zero_mul, sub_zero]
        unfold D
        rw [Matrix.sub_mul, normalized_rows V hv, Matrix.mul_assoc, hm]
  rw [plucker, Complex.sq_norm] at h
  have hd : (M * Mᴴ).det = 1 := by
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj]
    exact_mod_cast (show Complex.normSq M.det = 1 from h)
  have heq := psd_contraction _ (posSemidef_self_mul_conjTranspose M)
    (proj ▸ posSemidef_self_mul_conjTranspose D) hd
  rw [heq, sub_self, self_mul_conjTranspose_eq_zero] at proj
  refine ⟨M, ?_, sub_eq_zero.mp proj⟩
  intro hzero
  rw [det_mul, hzero, zero_mul] at hd
  exact zero_ne_one hd

/-- Two full frames for the same plane differ by invertible row operations. -/
def SamePlane (V W : Frame m) : Prop :=
  ∃ E F : Mat m, E.det ≠ 0 ∧ F.det ≠ 0 ∧ E * rows V = F * rows W

lemma diagonal_scale (V : Frame m) (E : Mat m) (h : Normalized (changeFrame E V)) :
    Complex.normSq E.det * (frameKernel 1 V V).re = 1 := by
  have hd : frameKernel 1 (changeFrame E V) (changeFrame E V) = 1 := by
    rw [plucker, normalized_rows _ h, det_one]
  rw [change_formula, pow_one, Complex.star_def, Complex.mul_conj] at hd
  simpa only [Complex.re_ofReal_mul, Complex.one_re] using congrArg Complex.re hd

theorem plucker_equality (V W : Frame m) (hv : FullFrame V) (hw : FullFrame W)
    (eq : ‖frameKernel 1 V W‖^2 =
      (frameKernel 1 V V).re * (frameKernel 1 W W).re) : SamePlane V W := by
  obtain ⟨E,he,hE⟩ := hv
  obtain ⟨F,hf,hF⟩ := hw
  have e : ‖frameKernel 1 (changeFrame E V) (changeFrame F W)‖^2 = 1 := by
    rw [change_formula, pow_one, norm_mul, mul_pow, eq, Complex.sq_norm, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, mul_mul_mul_comm,
      diagonal_scale V E hE, diagonal_scale W F hF, mul_one]
  obtain ⟨M,hm,h⟩ := rows_eq _ _ hE hF e
  refine ⟨E,M*F,he,by rw [det_mul]; exact mul_ne_zero hm hf,?_⟩
  simpa only [rows, changeFrame, Matrix.mul_fromCols, Matrix.mul_assoc] using h

end Bergman
