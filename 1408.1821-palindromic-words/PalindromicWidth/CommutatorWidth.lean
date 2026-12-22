module

public import PalindromicWidth.Length
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Corollary 5 and its existence hypothesis -/

@[expose] public section
namespace PalindromicWidth
open Subgroup
universe u

/-- No common bound on the number of commutators representing every element. -/
def UnboundedCommutatorWidth (G : Type u) [Group G] : Prop :=
  ∀ k : ℕ, ∃ g : G, ∀ l : List G,
    (∀ a ∈ l, ∃ x y : G, x * y * x⁻¹ * y⁻¹ = a) → l.prod = g → k < l.length

/-- Existence consequence of A. Muranov, arXiv:math/0608688, Theorem 5,
p. 3. Only finite generation and unbounded commutator width of an infinite
simple group are needed. Noncommutativity follows from Mathlib. -/
def _root_.Group.ExistsSimpleWithUnboundedCommutatorWidth : Prop :=
  ∃ (G : Type u) (_ : Group G), Infinite G ∧ IsSimpleGroup G ∧
    (∃ X : Set G, X.Finite ∧ closure X = ⊤) ∧ UnboundedCommutatorWidth G

/-- Corollary 5 as an existence statement, using only the existence result
cited by the paper. We retain infinitude and get width exactly one. -/
theorem width_one_of_unbounded_commutator_width
    (hExists : Group.ExistsSimpleWithUnboundedCommutatorWidth.{u}) :
    ∃ (G : Type u) (_ : Group G), Infinite G ∧ IsSimpleGroup G ∧ UnboundedCommutatorWidth G ∧
      ∃ Y : Set G, Y.Finite ∧ closure Y = ⊤ ∧ WidthLE Y 1 ∧ ¬ WidthLE Y 0 := by
  obtain ⟨G, groupG, hInf, hSimple, ⟨X, hf, hg⟩, hw⟩ := hExists
  have hn : ∃ a b : G, a * b ≠ b * a := by
    by_contra! hc
    let : CommGroup G := { groupG with mul_comm := hc }
    exact Infinite.not_finite (IsSimpleGroup.finite (α := G))
  obtain ⟨z, hz⟩ := width_one_finite_extension X hf hg hn
  exact ⟨G, groupG, hInf, hSimple, hw, insert z X, hz⟩

end PalindromicWidth
