module

public import Bergman.Bounds
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The total exterior representation, in the ordered wedge basis. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Polynomial
open scoped Matrix

structure Exterior (m : ℕ) where
  d : ℕ
  E : Mat m →* Mat d
  adj : ∀ a, E aᴴ = (E a)ᴴ
  trace : ∀ a, (E a).trace = (1 + a).det

namespace Wedge
variable {m : ℕ}

abbrev Idx (m k : ℕ) := ↥(Set.powersetCard (Fin m) k)

def compound (k : ℕ) (A : Mat m) : Matrix (Idx m k) (Idx m k) ℂ :=
  let b := (Pi.basisFun ℂ (Fin m)).exteriorPower k
  LinearMap.toMatrix b b (exteriorPower.map k (A.mulVecLin))

lemma compound_one (k : ℕ) : compound k (1 : Mat m) = 1 := by
  simp only [compound, Matrix.mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]

lemma compound_mul (k : ℕ) (A B : Mat m) :
    compound k (A * B) = compound k A * compound k B := by
  unfold compound
  rw [Matrix.mulVecLin_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _
    ((Pi.basisFun ℂ (Fin m)).exteriorPower k)]

abbrev row {k : ℕ} (s : Idx m k) := Set.powersetCard.ofFinEmbEquiv.symm s

lemma entry (k : ℕ) (A : Mat m) (s t : Idx m k) :
    compound k A s t = (A.submatrix (row s) (row t)).det := by
  rw [compound, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply,
    exteriorPower.basis_coord, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose (A.submatrix _ _)]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply, row]

lemma compound_adj (k : ℕ) (A : Mat m) :
    compound k Aᴴ = (compound k A)ᴴ := by
  ext s t
  rw [entry, conjTranspose_apply, entry, ← det_conjTranspose, conjTranspose_submatrix]

def generating (A : Mat m) : ℂ[X] := (1 + (X : ℂ[X]) • A.map C).det

lemma trace_compound (k : ℕ) (A : Mat m) :
    (compound k A).trace = (generating A).coeff k := by
  rw [generating, coeff_det_one_add_X_smul_eq_sum_minors, Matrix.trace]
  have h (s : Finset (Fin m)) :
      s ∈ Finset.univ.powersetCard k ↔ s ∈ Set.powersetCard (Fin m) k := by
    simp [Set.powersetCard]
  rw [Finset.sum_subtype _ h]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.diag_apply, entry]
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  exact det_submatrix_equiv_self e (A.submatrix (Subtype.val : s.val → Fin m) Subtype.val)

lemma trace_sum (A : Mat m) :
    ∑ k : Fin (m+1), (compound k.val A).trace = (1 + A).det := by
  have supp : (generating A).support ⊆ Finset.range (m+1) := by
    intro k hk
    by_contra hn
    have hempty : Finset.univ.powersetCard k = (∅ : Finset (Finset (Fin m))) := by
      rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
      rw [Finset.mem_range] at hn
      omega
    apply (Polynomial.mem_support_iff.mp hk)
    rw [generating, coeff_det_one_add_X_smul_eq_sum_minors, hempty, Finset.sum_empty]
  have value : (generating A).eval 1 = (1 + A).det := by
    change (evalRingHom (1 : ℂ)) _ = _
    rw [generating, RingHom.map_det, map_add, map_one]
    congr 2
    ext i j
    simp
  simp_rw [trace_compound]
  rw [Fin.sum_univ_eq_sum_range (generating A).coeff, ← value, eval_eq_sum, Polynomial.sum]
  simp only [one_pow, mul_one]
  exact (Finset.sum_subset supp fun i _ hi => notMem_support_iff.mp hi).symm

abbrev AllIdx (m : ℕ) := Σ k : Fin (m+1), Idx m k.val
abbrev size (m : ℕ) := Fintype.card (AllIdx m)

def blocks (A : Mat m) : Matrix (AllIdx m) (AllIdx m) ℂ :=
  Matrix.blockDiagonal' (fun k : Fin (m+1) => compound k.val A)

def total (m : ℕ) : Mat m →* Mat (size m) where
  toFun A := reindex (Fintype.equivFin (AllIdx m)) (Fintype.equivFin (AllIdx m)) (blocks A)
  map_one' := by
    simp only [blocks, compound_one, reindex_apply]
    rw [show (fun k : Fin (m+1) => (1 : Matrix (Idx m k.val) (Idx m k.val) ℂ)) = 1
      by rfl, blockDiagonal'_one, submatrix_one_equiv]
  map_mul' A B := by
    simp only [blocks, compound_mul, reindex_apply, blockDiagonal'_mul, submatrix_mul_equiv]

end Wedge

open Wedge in
def totalExterior (m : ℕ) : Exterior m where
  d := size m
  E := total m
  adj A := by
    simp only [total, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, conjTranspose_submatrix,
      Wedge.blocks, blockDiagonal'_conjTranspose, compound_adj]
  trace A := by
    calc
      _ = (Wedge.blocks A).trace := (Fintype.equivFin (AllIdx m)).symm.sum_comp
        (fun i => Wedge.blocks A i i)
      _ = _ := (Matrix.trace_blockDiagonal' _).trans (trace_sum A)

end Bergman
