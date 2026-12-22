/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module
public import ShortestWords.Definitions
public import TauCeti.GroupTheory.FreeGroup.Reduce
public import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum

/-! # The two commutator words of §3 -/

@[expose] public section
noncomputable section

open FreeGroup Subgroup
open scoped commutatorElement

namespace ShortestWords

def pair : ℕ → F × F
  | 0 => (of 0, of 1)
  | n+1 => let (a,b) := pair n
           (⁅b⁻¹,a⁆, ⁅a,b⁆)

def A (n : ℕ) := (pair n).1
def B (n : ℕ) := (pair n).2

theorem A_next (n : ℕ) : A (n+1) = ⁅(B n)⁻¹, A n⁆ := rfl
theorem B_next (n : ℕ) : B (n+1) = ⁅A n, B n⁆ := rfl

theorem conj_next (n : ℕ) : B n * A (n+1) * (B n)⁻¹ = B (n+1) := by
  rw [A_next, B_next, commutatorElement_def, commutatorElement_def]
  group

theorem double_comm {G : Type*} [Group G] (a b : G) :
    ⁅⁅a⁻¹,b⁆,a⁆ = ⁅a⁻¹,b⁆ * ⁅a,b⁆ := by
  simp only [commutatorElement_def]
  group

theorem triple_comm {G : Type*} [Group G] (a b : G) :
    ⁅⁅a⁻¹,b⁆,⁅a,b⁆⁆ = ⁅⁅⁅a⁻¹,b⁆,a⁆,⁅a,b⁆⁆ ∧
    ⁅⁅a⁻¹,b⁆,⁅b,a⁆⁆ = ⁅⁅⁅a⁻¹,b⁆,a⁆,⁅b,a⁆⁆ := by
  rw [double_comm, ← commutatorElement_inv]
  constructor <;> simp only [commutatorElement_def] <;> group

theorem nested (n : ℕ) : B (n+2) = ⁅⁅A (n+1), B n⁆, B (n+1)⁆ :=
  (triple_comm (B n) (A n)).2

/-- Left and right cancellation are independent while the middle word survives. -/
theorem left_cancel {x y z : F}
    (h : cancelLength x y + cancelLength y z < norm y) :
    cancelLength (x*y) z = cancelLength y z := by
  have := norm_mul_mul_of_cancelLength_add_lt h
  have := norm_mul_add_two_mul_cancelLength x y
  have := norm_mul_add_two_mul_cancelLength (x*y) z
  omega

theorem right_cancel {x y z : F}
    (h : cancelLength x y + cancelLength y z < norm y) :
    cancelLength x (y*z) = cancelLength x y := by
  have h₁ := norm_mul_mul_of_cancelLength_add_lt h
  rw [mul_assoc] at h₁
  have := norm_mul_add_two_mul_cancelLength y z
  have := norm_mul_add_two_mul_cancelLength x (y*z)
  omega

/-- The eight products of Lemma 3.1, with the three reversed inverse pairs
represented once each. -/
structure Clean (a b : F) : Prop where
  eq : norm a = norm b
  pos : 0 < norm b
  aa : cancelLength a a = 0
  bb : cancelLength b b = 0
  ab : cancelLength a⁻¹ b = 0
  ba : cancelLength a b⁻¹ = 0
  rev : cancelLength b a = 0

theorem Clean.step {a b : F} (h : Clean a b) :
    Clean ⁅b⁻¹,a⁆ ⁅a,b⁆ ∧
    norm ⁅a,b⁆ = norm (a*b) + 2 * norm b ∧
    norm (b⁻¹ * (a*b)) + norm a = norm ⁅b⁻¹,a⁆ := by
  have hp := h.pos
  have he := h.eq
  have hab : cancelLength b⁻¹ a = 0 := by
    simpa using (cancelLength_inv_inv a⁻¹ b).trans h.ab
  have hba : cancelLength b a⁻¹ = 0 := by
    simpa using (cancelLength_inv_inv a b⁻¹).trans h.ba
  have hi : cancelLength a⁻¹ b⁻¹ = 0 := by rw [cancelLength_inv_inv, h.rev]
  have hc : cancelLength a b < norm b := by
    have hc := norm_mul_add_two_mul_cancelLength a b
    have hn : norm (a*b) ≠ 0 := by
      intro hz
      have hz' : b*a = 1 := mul_eq_one_comm.mp (norm_eq_zero.mp hz)
      have := norm_mul_add_two_mul_cancelLength b a
      rw [hz', FreeGroup.norm_one, h.rev] at this
      omega
    omega
  have hl : cancelLength b⁻¹ (a*b) = 0 := by
    rw [right_cancel (by omega : cancelLength b⁻¹ a + cancelLength a b < norm a), hab]
  have hr : cancelLength (a*b) a⁻¹ = 0 := by
    rw [left_cancel (by omega : cancelLength a b + cancelLength b a⁻¹ < norm b), hba]
  have hm := norm_mul_add_two_mul_cancelLength a b
  have hq : 0 < norm (a*b) := by omega
  let d := a*b*a⁻¹
  have hd : norm d = norm (a*b) + norm a := by
    simpa [hr, norm_inv_eq] using norm_mul_add_two_mul_cancelLength (a*b) a⁻¹
  have dl : ∀ x : F, cancelLength x a = 0 → cancelLength x d = 0 := by
    intro x hx
    have hx' : cancelLength x (a*b) = 0 := by
      rw [right_cancel (by omega : cancelLength x a + cancelLength a b < norm a), hx]
    exact (right_cancel (by omega : cancelLength x (a*b) + cancelLength (a*b) a⁻¹ < norm (a*b))).trans hx'
  have dr : ∀ x : F, cancelLength a⁻¹ x = 0 → cancelLength d x = 0 := by
    intro x hx
    exact (left_cancel (by rw [norm_inv_eq]; omega :
      cancelLength (a*b) a⁻¹ + cancelLength a⁻¹ x < norm a⁻¹)).trans hx
  have ld := dl _ hab
  have rd := dr _ hi
  have l := norm_mul_add_two_mul_cancelLength b⁻¹ d
  have r := norm_mul_add_two_mul_cancelLength d b⁻¹
  have k := norm_mul_add_two_mul_cancelLength b⁻¹ (a*b)
  rw [norm_inv_eq] at l r k
  rw [show ⁅b⁻¹,a⁆ = b⁻¹*d by dsimp [d]; rw [commutatorElement_def]; group,
      show ⁅a,b⁆ = d*b⁻¹ from rfl]
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
  · rw [left_cancel (x := b⁻¹) (y := d), right_cancel (y := b⁻¹), rd]
    · rw [norm_inv_eq]; omega
    · have h' : cancelLength d (b⁻¹*d) = 0 := by
        rw [right_cancel (y := b⁻¹), rd]; rw [norm_inv_eq]; omega
      omega
  · rw [right_cancel (y := d), left_cancel (y := b⁻¹), ld]
    · rw [norm_inv_eq]; omega
    · have h' : cancelLength (d*b⁻¹) d = 0 := by
        rw [left_cancel (y := b⁻¹), ld]; rw [norm_inv_eq]; omega
      omega
  · rw [mul_inv_rev, inv_inv]
    have h' := dr b h.ab
    have h'' : cancelLength d⁻¹ b = 0 := by simpa using (cancelLength_inv_inv b⁻¹ d).trans ld
    have h₀ : cancelLength b d = 0 := dl _ h.rev
    rw [left_cancel (y := b), right_cancel (y := d), h₀]
    · omega
    · rw [right_cancel (y := d) (by omega)]; omega
  · rw [mul_inv_rev, inv_inv]
    have h' := dr b h.ab
    have h'' : cancelLength b d⁻¹ = 0 := by simpa using (cancelLength_inv_inv d b⁻¹).trans rd
    rw [left_cancel (y := d), right_cancel (y := b), h']
    · omega
    · rw [right_cancel (y := b) (by omega)]; omega
  · have hb : cancelLength b⁻¹ b⁻¹ = 0 := by rw [cancelLength_inv_inv,h.bb]
    rw [left_cancel (y := b⁻¹), right_cancel (y := b⁻¹), hb]
    · rw [norm_inv_eq]; omega
    · rw [right_cancel (y := b⁻¹) (by rw [norm_inv_eq]; omega), norm_inv_eq]; omega

theorem clean (n : ℕ) : Clean (A n) (B n) := by
  induction n with
  | zero =>
    change Clean (of 0) (of 1)
    constructor <;> simp [cancelLength_eq_commonPrefixLength, toWord_inv, toWord_of, invRev, norm_of]
  | succ n ih => exact ih.step.1

theorem length_lower (n : ℕ) : 2^n ≤ norm (B n) := by
  induction n with
  | zero => exact (clean 0).pos
  | succ n ih =>
    rw [pow_succ, B_next, (clean n).step.2.1]
    omega

theorem b_ne (n : ℕ) : B n ≠ 1 := fun h =>
  (clean n).pos.ne' (norm_eq_zero.mpr h)

theorem a_ne (n : ℕ) : A n ≠ 1 := fun h =>
  (clean n).pos.ne' ((clean n).eq.symm.trans (norm_eq_zero.mpr h))

/-- Lemma 3.3. The copy of a⁻¹ a at the middle disappears. -/
theorem length_step (n : ℕ) :
    norm (B (n+2)) ≤ 3 * norm (B (n+1)) + 2 * norm (B n) := by
  have h : A (n+1)*B (n+1) =
      (B n)⁻¹ * (A n * B n) * B n * (A n)⁻¹ * (B n)⁻¹ := by
    rw [A_next, B_next, commutatorElement_def, commutatorElement_def]
    group
  rw [B_next (n+1), (clean (n+1)).step.2.1, h]
  have eq := (clean n).step.2.2
  rw [← A_next, (clean (n+1)).eq] at eq
  generalize (B n)⁻¹ * (A n * B n) = d at *
  have := norm_mul_le d (B n)
  have := norm_mul_le (d * B n) (A n)⁻¹
  have := norm_mul_le (d * B n * (A n)⁻¹) (B n)⁻¹
  simp only [norm_inv_eq] at *
  omega

end ShortestWords
