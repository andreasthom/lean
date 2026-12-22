module
public import NonSofic.Rank
public import NonSofic.Parameters
@[expose] public noncomputable section
namespace NonSofic
open OAI.Release075

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
abbrev ArrayPerm (n : ℕ) := U → U → Sym n
variable {n : ℕ}

def fixCount (σ : Sym n) := (Finset.univ.filter fun a => σ a = a).card
def errors (σ τ : Sym n) := Finset.univ.filter fun a => σ a ≠ τ a
def dH (σ τ : Sym n) : ℝ := ((errors σ τ).card : ℝ) / n
@[simp] theorem fixed_identity : fixCount (1 : Sym n) = n := by simp [fixCount]

variable {R : Type} [Ring R]
def pm (σ : Sym n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => if σ b = a then 1 else 0

theorem pm_mul (σ τ : Sym n) : pm (R := R) σ * pm τ = pm (σ*τ) := by
  ext a b
  simp [pm, Matrix.mul_apply, mul_ite, Equiv.Perm.mul_apply]
  split <;> simp_all

theorem pm_inv (σ : Sym n) : (pm (R := R) σ).transpose = pm σ⁻¹ := by
  ext i j
  have he : σ⁻¹ j = i ↔ σ i = j := by rw [Equiv.Perm.inv_eq_iff_eq,eq_comm]
  simp only [Matrix.transpose_apply,pm,Matrix.of_apply,he]

theorem pm_trace (σ : Sym n) : (pm (R := R) σ).trace = (fixCount σ : R) := by
  simp [Matrix.trace, Matrix.diag, pm, fixCount, Finset.sum_boole]

variable {m : ℕ}

def modelMatrix (A : Fin m → Fin m → Sym n) : Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  flattenMatrix (Matrix.of fun u v => pm (A u v))

theorem modelMatrix_map (A : Fin m → Fin m → Sym n) :
    (modelMatrix (R := ℤ) A).map (Int.cast : ℤ → R) = modelMatrix (R := R) A := by
  ext ⟨u,i⟩ ⟨v,j⟩
  by_cases h : A u v j = i <;> simp [modelMatrix,pm,h]

theorem modelMatrix_row_sq (A : Fin m → Fin m → Sym n) (i : Fin m × Fin n) :
    ∑ j, ((modelMatrix (R := ℤ) A i j : ℤ) : ℝ)^2 = (m : ℝ) := by
  rw [Fintype.sum_prod_type]
  have entry (v : Fin m) (j : Fin n) :
      ((modelMatrix (R := ℤ) A i (v,j) : ℤ) : ℝ)^2 =
      if j = (A i.1 v)⁻¹ i.2 then 1 else 0 := by
    have he : j = (A i.1 v)⁻¹ i.2 ↔ A i.1 v j = i.2 := by
      rw [eq_comm,Equiv.Perm.inv_eq_iff_eq, eq_comm]
    simp only [he,modelMatrix,pm,flattenMatrix_apply,Matrix.of_apply]
    split <;> norm_num
  simp [entry]

def gramBlocks (A : Fin m → Fin m → Sym n) : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R) :=
  Matrix.of fun a b => ∑ c, pm (A a c * (A b c)⁻¹)

theorem gram (A : Fin m → Fin m → Sym n) :
    modelMatrix (R := R) A * (modelMatrix A).transpose = flattenMatrix (gramBlocks A) := by
  unfold modelMatrix
  rw [flattenMatrix_transpose, ← flattenMatrix_mul]
  apply congrArg flattenMatrix
  ext a b : 1
  simp only [gramBlocks,Matrix.mul_apply,Matrix.of_apply,pm_inv,pm_mul]

theorem modelMatrix_gram_trace (A : Fin m → Fin m → Sym n) :
    (modelMatrix (R := R) A * (modelMatrix A).transpose).trace = (m : R)^2 * n := by
  rw [gram, flattenMatrix_trace]
  simp only [gramBlocks,Matrix.of_apply,Matrix.trace_sum,pm_trace,mul_inv_cancel,fixed_identity]
  simp [pow_two, mul_assoc]

theorem modelMatrix_gram_sq_trace (A : Fin m → Fin m → Sym n) :
    ((modelMatrix (R := R) A * (modelMatrix A).transpose) *
    (modelMatrix A * (modelMatrix A).transpose)).trace =
    ∑ a, ∑ b, ∑ c, ∑ d, (fixCount (A a c * (A b c)⁻¹ * A b d * (A a d)⁻¹) : R) := by
  rw [gram, ← flattenMatrix_mul,flattenMatrix_trace]
  simp only [gramBlocks,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum,
    Matrix.trace_sum,pm_mul,pm_trace,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
end NonSofic
