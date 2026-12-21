module

public import Bergman.Amalgamation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Partial isometries for the character argument. The inverse square
root on the positive spectrum is set equal to zero on the kernel. -/
@[expose] public noncomputable section
namespace Bergman.Rigidity
open Matrix Module
open scoped Matrix ComplexOrder

variable {d : ℕ}

lemma diagonal_commute (x : Fin d → ℝ) (f : ℝ → ℂ) (M : Mat d)
    (h : M * diagonal (fun i => (x i : ℂ)) = diagonal (fun i => (x i : ℂ)) * M) :
    M * diagonal (fun i => f (x i)) = diagonal (fun i => f (x i)) * M := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hm : M i j = 0
  · simp [hm]
  have he := congrArg (fun N => N i j) h
  simp only [mul_diagonal, diagonal_mul] at he
  rw [mul_comm (x i : ℂ)] at he
  rw [Complex.ofReal_injective (mul_left_cancel₀ hm he), mul_comm]

lemma inverse_root {X : Mat d} (hx : X.PosSemidef) (hne : X ≠ 0) :
    ∃ H : Mat d, H ≠ 0 ∧ Hᴴ = H ∧ H * X * H * H = H ∧
      ∀ M : Mat d, M * X = X * M → M * H = H * M := by
  let e := Unitary.conjStarAlgAut ℂ (Mat d) hx.1.eigenvectorUnitary
  let x := hx.1.eigenvalues
  let f (t : ℝ) : ℂ := ((Real.sqrt t : ℂ))⁻¹
  let D := diagonal (fun i => (x i : ℂ))
  let R := diagonal (fun i => f (x i))
  have hs : X = e D := hx.1.spectral_theorem
  have hr : R ≠ 0 := by
    intro h
    apply hne
    apply hx.1.eigenvalues_eq_zero_iff.mp
    funext i
    have hz : f (x i) = 0 := by simpa [R] using congrArg (fun M => M i i) h
    have ht : Real.sqrt (x i) = 0 := by simpa [f] using hz
    exact (Real.sqrt_eq_zero (hx.eigenvalues_nonneg i)).mp ht
  have hstar : star R = R := by
    rw [star_eq_conjTranspose, show R = diagonal (fun i => f (x i)) by rfl,
      diagonal_conjTranspose]
    congr 1
    funext i
    simp [f]
  have hmul : R * D * R * R = R := by
    simp only [R, D, diagonal_mul_diagonal]
    congr 1
    funext i
    have ht : (x i : ℂ) = (Real.sqrt (x i) : ℂ)^2 := by
      exact_mod_cast (Real.sq_sqrt (hx.eigenvalues_nonneg i)).symm
    change f (x i) * (x i : ℂ) * f (x i) * f (x i) = f (x i)
    unfold f
    rw [ht]
    by_cases h : (Real.sqrt (x i) : ℂ) = 0
    · simp [h]
    field_simp
  refine ⟨e R, by simpa using hr, ?_, ?_, ?_⟩
  · rw [← star_eq_conjTranspose, ← map_star, hstar]
  · rw [hs, ← map_mul, ← map_mul, ← map_mul, hmul]
  · intro M hm
    obtain ⟨N,rfl⟩ := e.surjective M
    change e N * X = X * e N at hm
    change e N * e R = e R * e N
    rw [hs, ← map_mul e, ← map_mul e] at hm
    rw [← map_mul e, ← map_mul e]
    exact congrArg e (diagonal_commute x f N (e.injective hm))

def Partial (A : Mat d) : Prop := A * Aᴴ * A = A

lemma extend_partial {A B : Mat d} (ha : Partial A) (hb : Partial B)
    (hl : Aᴴ * B = 0) (hr : B * Aᴴ = 0) : Partial (A+B) := by
  have hl' : Bᴴ * A = 0 := by simpa using congrArg Matrix.conjTranspose hl
  have hr' : A * Bᴴ = 0 := by simpa using congrArg Matrix.conjTranspose hr
  unfold Partial at *
  have ab : A * Aᴴ * B = 0 := by rw [Matrix.mul_assoc, hl, Matrix.mul_zero]
  have ba : B * Bᴴ * A = 0 := by rw [Matrix.mul_assoc, hl', Matrix.mul_zero]
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hr, hr', ab, ba,
    ha, hb, zero_add, add_zero]

lemma smaller_kernel {A B : Mat d} (ha : Partial A) (hb : B ≠ 0)
    (hl : Aᴴ * B = 0) (hr : B * Aᴴ = 0) :
    LinearMap.ker (A+B).mulVecLin < LinearMap.ker A.mulVecLin := by
  have h : A * Aᴴ * (A+B) = A := by
    rw [Matrix.mul_add, show A * Aᴴ * A = A from ha, Matrix.mul_assoc, hl, mul_zero, add_zero]
  constructor
  · intro v hv
    change (A+B) *ᵥ v = 0 at hv
    change A *ᵥ v = 0
    conv_lhs => rw [← h, ← mulVec_mulVec, hv, mulVec_zero]
  · intro hle
    let Q := 1 - Aᴴ * A
    have hq : A * Q = 0 := by
      rw [show Q = 1 - Aᴴ * A by rfl, Matrix.mul_sub, mul_one, ← mul_assoc, ha, sub_self]
    have hz : (A+B) * Q = 0 := by
      apply Matrix.mulVec_injective
      funext v
      rw [zero_mulVec, ← mulVec_mulVec]
      apply hle
      change A *ᵥ Q *ᵥ v = 0
      rw [mulVec_mulVec, hq, zero_mulVec]
    rw [Matrix.add_mul, hq, zero_add] at hz
    unfold Q at hz
    rw [Matrix.mul_sub, mul_one, ← mul_assoc, hr, zero_mul, sub_zero] at hz
    exact hb hz

end Bergman.Rigidity
