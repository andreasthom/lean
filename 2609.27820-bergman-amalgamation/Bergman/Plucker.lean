module

public import Bergman.Frames
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Coordinate notation for the Plücker embedding. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix Polynomial
open scoped Matrix ComplexOrder
variable {m : ℕ}

lemma rows_mul (V W : Frame m) : rows V * (rows W)ᴴ = V.A * W.Aᴴ + V.B * W.Bᴴ := by
  rw [rows, rows, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma plucker (V W : Frame m) : frameKernel 1 V W = (rows V * (rows W)ᴴ).det := by
  have h : factors 1 = {-1} := by
    simpa [factors, sub_eq_add_neg] using Polynomial.roots_X_sub_C (-1 : ℂ)
  rw [rows_mul]
  simp [frameKernel, pencil, h, add_comm]

lemma normalized_rows (V : Frame m) (h : Normalized V) : rows V * (rows V)ᴴ = 1 :=
  (rows_mul _ _).trans h

end Bergman
