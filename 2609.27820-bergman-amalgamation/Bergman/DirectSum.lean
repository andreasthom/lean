module

public import Bergman.Bounds

/-! Block sums of continuous unitary representations, with the dimension
reindexed by a standard finite set. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix
open scoped Matrix

variable {A : Type*} [Group A] [TopologicalSpace A]
  {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

abbrev Slots {I : Type} (d : I → ℕ) := Σ i, Fin (d i)
abbrev total {I : Type} [Fintype I] (d : I → ℕ) := Fintype.card (Slots d)

def blocks (ρ : ∀ i, A →ₜ* U (d i)) (x : A) :=
  Matrix.blockDiagonal' (fun i => (ρ i x).val)

def directSum (ρ : ∀ i, A →ₜ* U (d i)) : A →ₜ* U (total d) where
  toFun x := ⟨reindex (Fintype.equivFin (Slots d)) (Fintype.equivFin (Slots d)) (blocks ρ x), by
    have hu (i : I) : (ρ i x).val * (ρ i x).valᴴ = 1 := (ρ i x).property.2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix,
      submatrix_mul_equiv, blocks, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    simp_rw [hu]
    rw [show (fun i => (1 : Mat (d i))) = 1 by rfl, blockDiagonal'_one, submatrix_one_equiv]⟩
  map_one' := by
    apply Subtype.ext
    dsimp only [reindex_apply, blocks]
    simp_rw [map_one, Matrix.UnitaryGroup.one_val]
    rw [show (fun i => (1 : Mat (d i))) = 1 by rfl, blockDiagonal'_one, submatrix_one_equiv]
  map_mul' x y := by
    apply Subtype.ext
    dsimp only [reindex_apply, blocks, Matrix.UnitaryGroup.mul_val]
    simp_rw [map_mul, Matrix.UnitaryGroup.mul_val, blockDiagonal'_mul, submatrix_mul_equiv]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun x i => (ρ i x).val) :=
      continuous_pi fun i => continuous_subtypeVal.comp (map_continuous (ρ i))
    exact hc.matrix_blockDiagonal'.matrix_reindex _ _

lemma directSum_trace (ρ : ∀ i, A →ₜ* U (d i)) (x : A) :
    tr (directSum ρ x) = ∑ i, tr (ρ i x) := by
  calc
    _ = (blocks ρ x).trace :=
      (Fintype.equivFin (Slots d)).symm.sum_comp (fun j => blocks ρ x j j)
    _ = _ := Matrix.trace_blockDiagonal' _

lemma directSum_detect (ρ : ∀ i, A →ₜ* U (d i)) {x y : A}
    (h : directSum ρ x = directSum ρ y) (i : I) : ρ i x = ρ i y := by
  let e := Fintype.equivFin (Slots d)
  have he : blocks ρ x = blocks ρ y :=
    (Matrix.reindex e e).injective (congrArg Subtype.val h)
  exact Subtype.ext (congrFun (Matrix.blockDiagonal'_injective he) i)

lemma directSum_diag (ρ : ∀ i, A →ₜ* U (d i)) (x : A)
    (w : ∀ i, Fin (d i) → ℂ) (h : ∀ i, (ρ i x).val = diagonal (w i)) :
    (directSum ρ x).val = diagonal (fun j =>
      let a := (Fintype.equivFin (Slots d)).symm j
      w a.1 a.2) := by
  let e := Fintype.equivFin (Slots d)
  change reindex e e (blocks ρ x) = _
  unfold blocks
  simp_rw [h, blockDiagonal'_diagonal, reindex_apply, submatrix_diagonal_equiv]
  rfl

/-- Natural multiplicities give a genuine continuous unitary representation. -/
theorem sum_characters (ρ : ∀ i, A →ₜ* U (d i)) (c : I → ℕ) :
    ∃ D : ℕ, ∃ π : A →ₜ* U D, ∀ x, tr (π x) = ∑ i, (c i : ℂ) * tr (ρ i x) := by
  let fam : ∀ a : Slots c, A →ₜ* U (d a.1) := fun a => ρ a.1
  refine ⟨_, directSum (d := fun a : Slots c => d a.1) fam, fun x => ?_⟩
  rw [directSum_trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _ : Fin (c i), tr (ρ i x)) = _
  simp [nsmul_eq_mul]

end Bergman
