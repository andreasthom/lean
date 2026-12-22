module

public import FinkThom.PalindromicWidth
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Corollary 5 and its existence hypothesis -/

@[expose] public section
namespace FinkThom
open Subgroup
universe u

/-- No common bound on the number of commutators representing every element. -/
def UnboundedCW (G : Type u) [Group G] : Prop :=
  ∀ k : ℕ, ∃ g : G, ∀ l : List G,
    (∀ a ∈ l, ∃ x y : G, x * y * x⁻¹ * y⁻¹ = a) → l.prod = g → k < l.length

/-- Existence consequence of A. Muranov, arXiv:math/0608688, Theorem 5,
p. 3. Only finite generation and unbounded commutator width of an infinite
simple group are needed. Noncommutativity follows from Mathlib. -/
def Muranov : Prop :=
  ∃ (G : Type u) (_ : Group G), Infinite G ∧ IsSimpleGroup G ∧
    (∃ X : Set G, X.Finite ∧ closure X = ⊤) ∧ UnboundedCW G

/-- Corollary 5 as an existence statement, using only the existence result
cited by the paper. We retain infinitude and get width exactly one. -/
theorem corollary5_of_muranov
    (muranov : Muranov.{u}) :
    ∃ (G : Type u) (_ : Group G), Infinite G ∧ IsSimpleGroup G ∧ UnboundedCW G ∧
      ∃ Y : Set G, Y.Finite ∧ closure Y = ⊤ ∧ WidthLE Y 1 ∧ ¬ WidthLE Y 0 := by
  obtain ⟨G, groupG, hInf, hSimple, ⟨X, hf, hg⟩, hw⟩ := muranov
  have hn : ∃ a b : G, a * b ≠ b * a := by
    by_contra! hc
    let : CommGroup G := { groupG with mul_comm := hc }
    exact Infinite.not_finite (IsSimpleGroup.finite (α := G))
  obtain ⟨z, hz⟩ := theorem4_exact X hf hg hn
  exact ⟨G, groupG, hInf, hSimple, hw, insert z X, hz⟩

end FinkThom
