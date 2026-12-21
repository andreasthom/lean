module

public import Bergman.Bounds
public import BanachProbability.Schatten.Complex
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp

/-! Schatten Hölder for the alternating word in the graph chart. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix BanachProbability
open scoped Matrix ComplexOrder

def Schatten : Prop :=
  ∀ {d : ℕ} (a b : Mat d) (k : ℕ), 0 < k →
    ‖((a * bᴴ)^k).trace‖^2 ≤ ((a * aᴴ)^k).trace.re * ((b * bᴴ)^k).trace.re

namespace SchattenProof
variable {d : ℕ}

abbrev N (p : ℝ) (a : Mat d) := complexSchattenNorm (ENNReal.ofReal p) a

lemma moment (a : Mat d) {k : ℕ} (hk : 0 < k) :
    (N (2 * k) a ^ 2)^k = ((a * aᴴ)^k).trace.re := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : ENNReal.ofReal (2 * k) / 2 = ENNReal.ofReal k := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos two_pos]
    congr 1
    ring
  have h := Matrix.posSemidef_self_mul_conjTranspose a
  have hs := complexSchattenNorm_rpow_of_isHermitian h.isHermitian hp
  simp only [Real.rpow_natCast, abs_of_nonneg (h.eigenvalues_nonneg _)] at hs
  unfold N
  rw [← complexSchattenNorm_mul_conjTranspose_self (ENNReal.ofReal_pos.mpr
    (show (0 : ℝ) < 2 * k by positivity)).ne', he, hs]
  conv_rhs =>
    rw [h.isHermitian.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp [Complex.re_sum, ← Complex.ofReal_pow]

set_option maxHeartbeats 800000 in
lemma tail_bound (a b : Mat d) {p : ℝ} (hp : 0 < p) (j : ℕ) :
    N (p / (2 * j + 1)) (bᴴ * (a * bᴴ)^j) ≤ N p b * (N p a * N p b)^j := by
  induction j with
  | zero => simp [N, complexSchattenNorm_conjTranspose]
  | succ j ih =>
    have pair : N (p/2) (a * bᴴ) ≤ N p a * N p b := by
      simpa only [N, complexSchattenNorm_conjTranspose] using
        complexSchattenNorm_mul_le (p := p/2) hp hp (by field_simp; ring) a bᴴ
    rw [pow_succ, ← mul_assoc, pow_succ (N p a * N p b), ← mul_assoc (N p b)]
    refine le_trans (complexSchattenNorm_mul_le (q := p / (2 * j + 1)) (r := p/2)
      (by positivity) (by positivity) ?_ (bᴴ * (a * bᴴ)^j) (a * bᴴ)) ?_
    · push_cast
      field_simp
      ring
    · have h₁ : 0 ≤ N (p/2) (a * bᴴ) := complexSchattenNorm_nonneg _ _
      have h₂ : 0 ≤ N (p / (2 * j + 1)) (bᴴ * (a * bᴴ)^j) := complexSchattenNorm_nonneg _ _
      exact mul_le_mul ih pair h₁ (h₂.trans ih)

lemma word (a b : Mat d) (j : ℕ) :
    ‖((a * bᴴ)^(j+1)).trace‖ ≤ (N (2 * ↑(j+1 : ℕ)) a * N (2 * ↑(j+1 : ℕ)) b)^(j+1) := by
  let p : ℝ := 2 * ↑(j+1 : ℕ)
  have hp : 0 < p := by unfold p; positivity
  have hc : Real.HolderConjugate p (p/(2*j+1)) := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · unfold p
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) j)]
    · rw [inv_div]
      field_simp
      unfold p
      push_cast
      ring
  rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
  exact (BanachProbability.norm_trace_mul_le hc a _).trans
    (mul_le_mul_of_nonneg_left (tail_bound a b hp j) (complexSchattenNorm_nonneg _ _))

end SchattenProof

open SchattenProof in
theorem schatten_holder : Schatten := by
  intro d a b k hk
  cases k with
  | zero => contradiction
  | succ j =>
    refine (pow_le_pow_left₀ (norm_nonneg _) (word a b j) 2).trans_eq ?_
    rw [← moment a hk, ← moment b hk, ← mul_pow, ← mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm]

end Bergman
