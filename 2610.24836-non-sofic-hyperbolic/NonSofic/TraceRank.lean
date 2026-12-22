/-
The trace form of Alon–Hall–Knauer–Pinchasi–Yuster, Theorem 6, p. 9
of the authors' preprint, applied to the Gram matrix. This is the
library lemma from OpenAI, MatrixRank.lean, adapted to modules. Apache-2.0.
-/
module
public import NonSofic.Blocks
@[expose] public section
namespace OAI.Release075
/-- The trace-rank inequality used on a Gram matrix in the finite quotient. -/
theorem trace_sq_le_rank_mul_trace_sq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  classical
  have htrace : (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal]
    simp [pow_two]
  rw [hA.trace_eq_sum_eigenvalues, htrace, hA.rank_eq_card_non_zero_eigs]
  let T : Finset ι := Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)
  have hcard : Fintype.card {i // hA.eigenvalues i ≠ 0} = T.card := by
    simp [T, Fintype.card_subtype]
  have hsum : (∑ i ∈ T, hA.eigenvalues i) = ∑ i, hA.eigenvalues i :=
    Finset.sum_filter_ne_zero _
  have hsum2 : (∑ i ∈ T, hA.eigenvalues i ^ 2) = ∑ i, hA.eigenvalues i ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have : hA.eigenvalues i = 0 := by simpa [T] using hi
    simp [this]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) hA.eigenvalues
  simpa [hsum, hsum2, hcard] using hcs

end OAI.Release075
