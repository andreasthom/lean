module

public import Bergman.Bounds
public import Mathlib.Tactic.LinearCombination

/-! §§3–4. Construct the determinant twist as a continuous homomorphism,
detect its kernel, and compute its restriction to a weighted circle. -/
@[expose] public noncomputable section
namespace Bergman

variable {m s d : ℕ}

def absWeights (c : Fin s → ℤ) (j : Fin s) := (c j).natAbs
def degree (c : Fin s → ℤ) := ∑ j, absWeights c j
def dimension (m s n : ℕ) := 4 ^ (n * m * s)

/-- Laurent character on the entire unitary group. The exponent 2 is
absorbed into the power of the polynomial character. -/
def H (c : Fin s → ℤ) (n : ℕ) (u : U m) : ℂ :=
  u.val.det⁻¹ ^ (degree c * n) * Q (absWeights c) u ^ (2 * n)

theorem H_one (c : Fin s → ℤ) (n : ℕ) :
    H c n (1 : U m) = (dimension m s n : ℂ) := by
  simp only [H, Q_one, Matrix.UnitaryGroup.one_val, Matrix.det_one, inv_one,
    one_pow, one_mul, dimension, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma det_star (u : U m) : star u.val.det = u.val.det⁻¹ :=
  eq_inv_of_mul_eq_one_left (Matrix.det_of_mem_unitary u.property).1

/-- Tensor a representation with the character det^(-e). -/
def twist (e : ℕ) (ρ : U m →ₜ* U d) : U m →ₜ* U d where
  toFun u := ⟨u.val.det⁻¹ ^ e • (ρ u).val, by
    have hu := Matrix.det_of_mem_unitary u.property
    apply Unitary.smul_mem_of_mem _ (ρ u).property
    rw [← det_star u]
    exact (unitary ℂ).pow_mem (Unitary.star_mem hu) _⟩
  map_one' := by
    apply Subtype.ext
    change (1 : U m).val.det⁻¹ ^ e • (ρ 1).val = (1 : U d).val
    simp
  map_mul' u v := by
    apply Subtype.ext
    change (u * v).val.det⁻¹ ^ e • (ρ (u * v)).val =
      (u.val.det⁻¹ ^ e • (ρ u).val) * (v.val.det⁻¹ ^ e • (ρ v).val)
    rw [map_mul, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.det_mul,
      mul_inv, mul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp_rw [← det_star]
    exact ((continuous_subtypeVal.matrix_det.star).pow e).smul
      (continuous_subtypeVal.comp (map_continuous ρ))

set_option maxHeartbeats 800000 in
/-- The character identity alone forces the dimension and faithfulness,
without any positivity or representation-theoretic hypotheses. -/
theorem faithful_of_trace (c : Fin s → ℤ) (hc : ∃ j, c j = 1) {n : ℕ} (hn : 0 < n)
    (ρ : U m →ₜ* U d) (hρ : ∀ u, tr (ρ u) = H c n u) :
    d = dimension m s n ∧ Function.Injective ρ := by
  constructor
  · have h := hρ 1
    rw [map_one, H_one] at h
    simpa [tr] using h
  · rw [injective_iff_map_eq_one]
    intro u hu
    have h : H c n u = H c n (1 : U m) := by
      rw [← hρ, ← hρ, hu, map_one]
    have he := congrArg norm h
    have hd : ‖u.val.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary u.property)
    simp only [H, norm_mul, norm_pow, norm_inv, hd, inv_one, one_pow, one_mul, Q_one,
      Matrix.UnitaryGroup.one_val, Matrix.det_one] at he
    have he' : ‖Q (absWeights c) u‖ = ((2 : ℝ)^m)^s := by
      apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (show 2*n ≠ 0 by omega)).mp
      simpa using he
    obtain ⟨j, hj⟩ := hc
    simpa [absWeights, hj] using (Q_bound (absWeights c) u).2 he' j

/-- Kernel-checked realization step for Proposition 3.1, starting from
a polynomial representation at the single exponent 2n. -/
theorem realize_H (c : Fin s → ℤ) (hc : ∃ j, c j = 1) {n : ℕ} (hn : 0 < n)
    (ρ : U m →ₜ* U d) (hρ : ∀ u, tr (ρ u) = Q (absWeights c) u ^ (2 * n)) :
    ∃ Φ : U m →ₜ* U (dimension m s n), Function.Injective Φ ∧
      ∀ u, tr (Φ u) = H c n u := by
  have ht (u : U m) : tr (twist (degree c * n) ρ u) = H c n u := by
    change (u.val.det⁻¹ ^ (degree c * n) • (ρ u).val).trace = _
    rw [Matrix.trace_smul, smul_eq_mul]
    exact congrArg (u.val.det⁻¹ ^ (degree c * n) * ·) (hρ u)
  obtain ⟨hd, hi⟩ := faithful_of_trace c hc hn _ ht
  subst d
  exact ⟨_, hi, ht⟩

/-- One Laurent factor, including negative and zero weights. -/
def pairFactor (z : ℂ) (a : ℤ) := (1 + z ^ a) * (1 + z ^ (-a))

lemma clear_one (z : ℂ) (hz : z ≠ 0) (a : ℤ) :
    z⁻¹ ^ a.natAbs * (1 + z ^ a.natAbs)^2 = pairFactor z a := by
  have h (k : ℕ) : z⁻¹ ^ k * (1 + z ^ k)^2 = (1 + z ^ k) * (1 + (z ^ k)⁻¹) := by
    rw [inv_pow]
    have he := inv_mul_cancel₀ (pow_ne_zero k hz)
    linear_combination (1 + z ^ k) * he
  rw [h, ← zpow_natCast, Int.natCast_natAbs, pairFactor]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, zpow_neg]
  · rw [abs_of_nonpos ha, zpow_neg, inv_inv, mul_comm]

def common (a : Fin m → ℤ) (b : Fin s → ℤ) (n : ℕ) (z : Circle) : ℂ :=
  (∏ i, ∏ j, pairFactor z (a i * b j)) ^ n

theorem common_swap (a : Fin m → ℤ) (b : Fin s → ℤ) (n : ℕ) (z : Circle) :
    common a b n z = common b a n z := by
  unfold common
  rw [Finset.prod_comm]
  simp_rw [mul_comm (a _) (b _)]

theorem restrict_H (a : Fin m → ℤ) (b : Fin s → ℤ) (n : ℕ) (z : Circle)
    (u : U m) (hu : u.val = Matrix.diagonal fun i => (z : ℂ) ^ a i) :
    H b n u = common a b n z := by
  let x (i : Fin m) := (z : ℂ) ^ a i
  have hQ : Q (absWeights b) u = ∏ i, ∏ j, (1 + x i ^ absWeights b j) := by
    unfold Q
    rw [Finset.prod_comm (f := fun i j => 1 + x i ^ absWeights b j)]
    apply Finset.prod_congr rfl
    intro j _
    rw [hu, Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_add,
      Matrix.det_diagonal]
    rfl
  have hD : u.val.det⁻¹ ^ degree b = ∏ i, ∏ j, (x i)⁻¹ ^ absWeights b j := by
    simp only [hu, Matrix.det_diagonal, degree, Finset.prod_pow_eq_pow_sum, Finset.prod_pow,
      Finset.prod_inv_distrib, x]
  rw [H, pow_mul, pow_mul, ← mul_pow, hD, hQ, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply congrArg (· ^ n)
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [absWeights, clear_one _ (zpow_ne_zero _ z.coe_ne_zero)]
  simp only [pairFactor, ← mul_neg, ← zpow_mul]

end Bergman
