module

public import PalindromicWidth.ClassCovering

/-! # The rank-dependent input to Theorem 8 -/

@[expose] public section
namespace PalindromicWidth
universe u

/-- The lower bound on class sizes needed for the rank estimate.
The intended rank is n − 1 on Aₙ and algebraic rank for Lie type.
This is a hypothesis on a supplied function, including any sporadic cases. -/
def _root_.Group.ClassSizeRankBound (rank : ∀ (G : Type u) [Group G], ℕ) : Prop :=
  ∃ d : ℕ, ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    ∀ x : G, x ≠ 1 → Nat.card G ≤ classSize x ^ (d * rank G)

/-- Arithmetic for the Lie type case. The two numerical hypotheses are
Proposition 3.1 of doi:10.1007/s00493-025-00155-1. -/
theorem class_bound_of_field_estimates {G : Type*} [Group G] (x : G) (q r : ℕ)
    (hG : Nat.card G ≤ q ^ (8 * r ^ 2)) (hx : q ^ r ≤ classSize x) :
    Nat.card G ≤ classSize x ^ (8 * r) := by
  refine hG.trans ?_
  rw [show 8 * r ^ 2 = r * (8 * r) by rw [sq, Nat.mul_left_comm],
    pow_mul]
  exact Nat.pow_le_pow_left hx _

/-- Conjugation on a generating class of size s embeds a centerless
group in the permutations of that class. -/
theorem order_le_class_factorial {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hc : Subgroup.center G = ⊥) {x : G} (hx : x ≠ 1) :
    Nat.card G ≤ (classSize x).factorial := by
  let S := Group.conjugatesOfSet {x}
  let f (g : G) (z : S) : S := ⟨g * z.val * g⁻¹, Group.conj_mem_conjugatesOfSet z.property⟩
  let ρ (g : G) : Equiv.Perm S :=
    ⟨f g, f g⁻¹, fun z => Subtype.ext (by simp [f, mul_assoc]),
      fun z => Subtype.ext (by simp [f, mul_assoc])⟩
  have hi : Function.Injective ρ := by
    intro g h e
    have hm : h⁻¹ * g ∈ Subgroup.centralizer S := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      have hh : g * z * g⁻¹ = h * z * h⁻¹ :=
        congrArg Subtype.val (congrArg (fun σ : Equiv.Perm S => σ ⟨z, hz⟩) e)
      calc
        z * (h⁻¹ * g) = h⁻¹ * (h * z * h⁻¹) * g := by group
        _ = h⁻¹ * (g * z * g⁻¹) * g := by rw [hh]
        _ = h⁻¹ * g * z := by group
    rw [← Subgroup.centralizer_closure, class_generates hx, Subgroup.coe_top,
      Subgroup.centralizer_univ, hc, Subgroup.mem_bot, inv_mul_eq_one] at hm
    exact hm.symm
  simpa only [Nat.card_perm, S, classSize] using Nat.card_le_card_of_injective ρ hi

/-- With the paper's rank n − 1 the alternating family admits d = 2.
In fact n!/2 ≤ s! forces n ≤ s. -/
theorem alternating_class_bound {n : ℕ} (hn : 5 ≤ n)
    (x : alternatingGroup (Fin n)) (hx : x ≠ 1) :
    Nat.card (alternatingGroup (Fin n)) ≤ classSize x ^ (2 * (n - 1)) := by
  have : Nontrivial (Fin n) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  have hc : Subgroup.center (alternatingGroup (Fin n)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simpa using (show 4 ≤ n by omega))
  have hs := order_le_class_factorial hc hx
  have hf : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have hns : n ≤ classSize x := by
    by_contra! h
    have ht := hs.trans (Nat.factorial_le (show classSize x ≤ n - 1 by omega))
    have step : n.factorial = n * (n - 1).factorial := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n - 1)
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2 < n by omega) (Nat.factorial_pos (n - 1))
    omega
  calc
    Nat.card (alternatingGroup (Fin n)) ≤ n.factorial := by omega
    _ ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ classSize x ^ n := Nat.pow_le_pow_left hns _
    _ ≤ classSize x ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by omega) (by omega)

end PalindromicWidth
