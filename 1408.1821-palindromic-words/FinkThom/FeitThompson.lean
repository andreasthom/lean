module

public import FinkThom.Involutions

/-!
# Feit–Thompson interface check

The variable below reproduces the type of the declaration in
https://github.com/yawara/odd-order/blob/ba8ec35982ceecbd31ca987cbe0cee30477f4883/OddOrder/FeitThompson.lean#L583-L585
with its implicit arguments preserved. No proof of the odd order theorem
is declared here. The application must elaborate without a conversion lemma.
-/

public section
namespace FinkThom

open Subgroup

/-- Theorem 7, first assertion, relative to Feit–Thompson.
The first argument has the full type of @OddOrder.feitThompson,
including the implicit group variable and the two instance arguments.
Source: yawara/odd-order, ba8ec35982ceecbd31ca987cbe0cee30477f4883,
OddOrder/FeitThompson.lean, lines 583–585. -/
theorem theorem7_of_odd_order.{v}
    (feitThompson : ∀ {H : Type v} [Group H] [Finite H],
      Odd (Nat.card H) → Group.IsSolvable H)
    {K : Type v} [Group K] [IsSimpleGroup K] [Finite K]
    (hne : ∃ a b : K, a * b ≠ b * a) :
    ∃ X : Set K, closure X = ⊤ ∧ ¬ WidthLE X 1 := by
  apply theorem7_even hne
  by_contra he
  obtain ⟨a, b, hab⟩ := hne
  exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr
    (feitThompson (Nat.not_even_iff_odd.mp he)) a b)

universe u

example
    (externalTheorem : ∀ {G : Type u} [Group G] [Finite G]
      (_hodd : Odd (Nat.card G)), Group.IsSolvable G)
    {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ X : Set G, Subgroup.closure X = ⊤ ∧ ¬ WidthLE X 1 :=
  theorem7_of_odd_order (@externalTheorem) hne

end FinkThom
