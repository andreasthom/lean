module
public import Bergman.FrameBounds

/-! §2.2. Maximal minors, Cauchy–Binet, and Hermitian symmetry. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix Polynomial
open scoped Matrix ComplexOrder
variable {m : ℕ}

namespace Plucker
open Wedge


def wedgeMap {a b : ℕ} (k : ℕ) (A : Matrix (Fin a) (Fin b) ℂ) :
    Matrix (Idx a k) (Idx b k) ℂ :=
  LinearMap.toMatrix ((Pi.basisFun ℂ (Fin b)).exteriorPower k)
    ((Pi.basisFun ℂ (Fin a)).exteriorPower k) (exteriorPower.map k A.mulVecLin)

lemma coord {a b : ℕ} (k : ℕ) (A : Matrix (Fin a) (Fin b) ℂ) (s : Idx a k) (t : Idx b k) :
    wedgeMap k A s t = (A.submatrix (row s) (row t)).det := by
  rw [wedgeMap, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply,
    exteriorPower.basis_coord, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose (A.submatrix _ _)]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply, Wedge.row]

lemma cauchy_binet (A B : Matrix (Fin m) (Fin (m+m)) ℂ) :
    (A * Bᴴ).det = ∑ t : Minor m, (A.submatrix id (row t)).det *
      star (B.submatrix id (row t)).det := by
  let s : Idx m m := Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono id (strictMono_id))
  have he : ⇑(row s) = id := by simp [Wedge.row, s]
  have h : wedgeMap m (A * Bᴴ) = wedgeMap m A * wedgeMap m Bᴴ := by
    unfold wedgeMap
    rw [Matrix.mulVecLin_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _
      ((Pi.basisFun ℂ (Fin (m+m))).exteriorPower m)]
  have hh := congrArg (fun M => M s s) h
  simp only [Matrix.mul_apply, coord, he, submatrix_id_id] at hh
  rw [hh]
  simp only [← det_conjTranspose, conjTranspose_submatrix]

def col (r : ℂ) (i : Fin (m+m)) := Sum.elim (fun _ => -r) (fun _ => (1 : ℂ))
  (finSumFinEquiv.symm i : Fin m ⊕ Fin m)

def factor (r : ℂ) (V W : Frame m) := (V.B * W.Bᴴ - r • (V.A * W.Aᴴ)).det

lemma factor_minors (r : ℂ) (V W : Frame m) :
    factor r V W = ∑ t : Minor m,
      ((∏ j, col r (row t j)) * minor V t) * star (minor W t) := by
  let A := Matrix.of fun i j => col r j * wide V i j
  have ha : A = (wide (⟨(-r) • V.A,V.B⟩ : Frame m)) := by
    ext i j
    simp only [A, wide, col, of_apply, submatrix_apply, rows]
    cases finSumFinEquiv.symm j <;> simp
  have h : A * (wide W)ᴴ = V.B * W.Bᴴ - r • (V.A * W.Aᴴ) := by
    rw [ha, wide, wide, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id,
      rows_mul, Matrix.smul_mul, neg_smul, add_comm, sub_eq_add_neg]
  rw [factor, ← h, cauchy_binet]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun z => z * star (minor W t))
    (det_mul_row (fun j => col r (row t j)) ((wide V).submatrix id (row t)))

end Plucker

lemma factors_conj (k : ℕ) : (factors k).map (starRingEnd ℂ) = factors k := by
  have h := (IsAlgClosed.splits (X ^ k + C (1 : ℂ))).roots_map (starRingEnd ℂ)
  simpa [factors] using h.symm

lemma frame_hermitian (k : ℕ) (hk : k ≠ 0) (V W : Frame m) :
    star (frameKernel k V W) = frameKernel k W V := by
  simp only [frameKernel, pencil, ite_eq_right hk]
  change (starRingEnd ℂ) _ = _
  rw [map_multiset_prod, Multiset.map_map]
  conv_rhs => rw [← factors_conj k, Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, starRingEnd_apply, ← det_conjTranspose,
    conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]

end Bergman
