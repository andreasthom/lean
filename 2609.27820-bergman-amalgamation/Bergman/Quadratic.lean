module

public import Bergman.FrameBounds

/-! Quadratic separation along the complex lines of a Grassmannian chart.
At an orthonormal frame V the horizontal directions W satisfy WV* = 0. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix
open scoped Matrix ComplexOrder

variable {m : ℕ}

def shift (V W : Frame m) (t : ℂ) : Frame m := ⟨V.A + t • W.A, V.B + t • W.B⟩

lemma rows_shift (V W : Frame m) (t : ℂ) :
    rows (shift V W t) = rows V + t • rows W := by
  ext i j
  cases j <;> rfl

/-- One positive eigenvalue suffices for a lower bound uniform along a line. -/
lemma det_growth (X : Mat m) (hp : X.PosSemidef) (hx : X ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → 1 + r*c ≤ (1 + (r : ℂ) • X).det.re := by
  classical
  let a := hp.1.eigenvalues
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hx (hp.1.eigenvalues_eq_zero_iff.mp (funext h))
  obtain ⟨i,hi⟩ := hn
  refine ⟨a i,lt_of_le_of_ne (hp.eigenvalues_nonneg i) (Ne.symm hi),fun r hr => ?_⟩
  let e := Unitary.conjStarAlgAut ℂ (Mat m) hp.1.eigenvectorUnitary
  have spec : X = e (diagonal (fun j => (a j : ℂ))) := hp.1.spectral_theorem
  have inv (Y : Mat m) : (e Y).det = Y.det := by
    have hu := Matrix.det_of_mem_unitary hp.1.eigenvectorUnitary.property
    unfold e
    rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, star_eq_conjTranspose,
      det_conjTranspose, mul_right_comm, hu.2, one_mul]
  have eval : (1 + (r : ℂ) • X).det = ↑(∏ j, (1 + r * a j)) := by
    rw [spec, ← map_smul e, ← map_one e, ← map_add, inv, ← diagonal_one,
      ← diagonal_smul, diagonal_add, det_diagonal, Complex.ofReal_prod]
    simp
  rw [eval, Complex.ofReal_re]
  have h (j : Fin m) : 1 ≤ 1 + r * a j := le_add_of_nonneg_right
    (mul_nonneg hr (hp.eigenvalues_nonneg j))
  simpa only [Finset.prod_singleton] using
    Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun j => 1 + r * a j)
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
      (fun j _ => zero_le_one.trans (h j)) (fun j _ _ => h j)

def QuadraticSeparation (K : Frame m → Frame m → ℂ) : Prop :=
  ∀ V W, Normalized V → rows W * (rows V)ᴴ = 0 → rows W ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℂ, (1 + ‖t‖^2 * c) * ‖K V (shift V W t)‖^2 ≤
      (K V V).re * (K (shift V W t) (shift V W t)).re

theorem plucker_quadratic : QuadraticSeparation (frameKernel (m := m) 1) := by
  intro V W hv hw hn
  obtain ⟨c,hc,h⟩ := det_growth _ (posSemidef_self_mul_conjTranspose (rows W))
    (mt self_mul_conjTranspose_eq_zero.mp hn)
  have hw' : rows V * (rows W)ᴴ = 0 := by simpa using congrArg Matrix.conjTranspose hw
  have hv' := normalized_rows V hv
  refine ⟨c,hc,fun t => ?_⟩
  have he : rows (shift V W t) * (rows (shift V W t))ᴴ =
      1 + ((‖t‖^2 : ℝ) : ℂ) • (rows W * (rows W)ᴴ) := by
    rw [rows_shift, conjTranspose_add, conjTranspose_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hw,
      hw', hv', smul_zero, zero_add, add_zero, smul_smul, Complex.star_def,
      mul_comm ((starRingEnd ℂ) t) t, Complex.mul_conj, Complex.sq_norm]
  have he' : rows V * (rows (shift V W t))ᴴ = 1 := by
    rw [rows_shift, conjTranspose_add, conjTranspose_smul, Matrix.mul_add, Matrix.mul_smul,
      hv', hw', smul_zero, add_zero]
  rw [plucker, plucker, plucker, he, he', hv', det_one, Complex.one_re,
    norm_one, one_pow, mul_one, one_mul]
  exact h _ (sq_nonneg _)

end Bergman
