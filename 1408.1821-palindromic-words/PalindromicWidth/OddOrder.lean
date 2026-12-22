module

public import PalindromicWidth.Involutions

/-! # The odd order theorem in the first part of Theorem 7 -/

@[expose] public section
namespace PalindromicWidth

open Subgroup
universe u

/-- Odd order implies solvability, as in Feit–Thompson (1963), p. 775.
Yawara Ishida proved this in Lean as
[OddOrder.feitThompson](https://github.com/yawara/odd-order/blob/ba8ec35982ceecbd31ca987cbe0cee30477f4883/OddOrder/FeitThompson.lean#L583-L586).
This project checks the signature and takes the theorem as a hypothesis.
It does not import the external proof. -/
def _root_.Group.OddOrderImpliesSolvable : Prop :=
  ∀ {H : Type u} [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H

/-- Theorem 7, first assertion, relative to Feit–Thompson.
The full type includes the implicit group variable and the two instance arguments. -/
theorem width_gt_one_of_odd_order_solvable.{v}
    (hOdd : Group.OddOrderImpliesSolvable.{v})
    {K : Type v} [Group K] [IsSimpleGroup K] [Finite K]
    (hne : ∃ a b : K, a * b ≠ b * a) :
    ∃ X : Set K, closure X = ⊤ ∧ ¬ WidthLE X 1 := by
  apply width_gt_one_of_even_order hne
  by_contra he
  obtain ⟨a, b, hab⟩ := hne
  exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr
    (hOdd (Nat.not_even_iff_odd.mp he)) a b)

example
    (externalTheorem : ∀ {G : Type u} [Group G] [Finite G]
      (_hodd : Odd (Nat.card G)), Group.IsSolvable G)
    {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ X : Set G, Subgroup.closure X = ⊤ ∧ ¬ WidthLE X 1 :=
  width_gt_one_of_odd_order_solvable (@externalTheorem) hne

end PalindromicWidth
