module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Data.List.Palindrome
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.ENat.Lattice

/-! # Palindromic words in simple groups

Elisabeth Fink and Andreas Thom, arXiv:1408.1821v2, §§2–3.
Theorem 4, Corollary 6, the alternating lower bound in Theorem 7
and its unboundedness consequence are unconditional. Corollary 5
and the other assertions display their literature inputs below.
The rank in Theorem 8 is a parameter. No classification is assumed
implicitly. The solution proves the alternating class bound separately.
-/

@[expose] public section
namespace PalindromicWidth
open Subgroup
universe u
variable {G : Type*} [Group G]

/-- A word in the alphabet S and inverses of letters from S. -/
def Allowed (S : Set G) (w : List G) : Prop :=
  ∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S

/-- Palindromicity is a condition on a representative, not on all representatives. -/
def IsPal (S : Set G) (g : G) : Prop :=
  ∃ w : List G, Allowed S w ∧ w.Palindrome ∧ w.prod = g

/-- The minimum number of palindromic factors of g, with value ∞
if no factorization exists. Lists include the empty factorization. -/
noncomputable def palLength (X : Set G) (g : G) : ℕ∞ :=
  ⨅ l : {l : List G // (∀ p ∈ l, IsPal X p) ∧ l.prod = g}, (l.val.length : ℕ∞)

/-- Palindromic width is the supremum of the minimum lengths. -/
noncomputable def pw (X : Set G) : ℕ∞ := ⨆ g : G, palLength X g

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

/-- Odd order implies solvability, as in Feit–Thompson (1963), p. 775.
Yawara Ishida proved this in Lean as
[OddOrder.feitThompson](https://github.com/yawara/odd-order/blob/ba8ec35982ceecbd31ca987cbe0cee30477f4883/OddOrder/FeitThompson.lean#L583-L586).
This project checks the signature and takes the theorem as a hypothesis.
It does not import the external proof. -/
def _root_.Group.OddOrderImpliesSolvable : Prop :=
  ∀ {H : Type u} [Group H] [Finite H], Odd (Nat.card H) → Group.IsSolvable H

/-- Every element is a product of at most k members of the conjugacy class of x. -/
def ClassCovers (x : G) (k : ℕ) : Prop :=
  ∀ g : G, ∃ l : List G, (∀ a ∈ l, IsConj x a) ∧ l.prod = g ∧ l.length ≤ k

/-- Size of the conjugacy class of x in a finite group. -/
noncomputable def classSize (x : G) : ℕ := Nat.card (Group.conjugatesOfSet {x})

/-- Class case of Liebeck and Shalev, Ann. of Math. 154 (2001),
Theorem 1.1. Round the absolute constant up to an integer. When
|G| ≤ |xᴳ|^m, at most c m factors from xᴳ suffice. -/
def _root_.Group.LinearClassCovering : Prop :=
  ∃ c : ℕ, ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    ∀ x : G, x ≠ 1 → ∀ m : ℕ, Nat.card G ≤ classSize x ^ m → ClassCovers x (c * m)

/-- The lower bound on class sizes needed for the rank estimate.
The intended rank is n − 1 on Aₙ and algebraic rank for Lie type.
This is a hypothesis on a supplied function, including any sporadic cases. -/
def _root_.Group.ClassSizeRankBound (rank : ∀ (G : Type u) [Group G], ℕ) : Prop :=
  ∃ d : ℕ, ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    ∀ x : G, x ≠ 1 → Nat.card G ≤ classSize x ^ (d * rank G)

end PalindromicWidth

namespace PalindromicWidth
open Subgroup
universe u
variable {G : Type*} [Group G]

/-- Theorem 4. Adjoining one product of generators gives exact width one. -/
theorem simple_eq_one_after_insert [IsSimpleGroup G] (X : Set G) (hX : closure X = ⊤)
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ x ∈ X, ∃ y ∈ X, pw (insert (x * y) X) = 1 := by sorry

/-- Corollary 5, assuming Muranov's existence theorem. A finitely generated
infinite simple group can have unbounded commutator width and palindromic width one. -/
theorem exists_width_one_with_unbounded_commutator_width
    (hExists : Group.ExistsSimpleWithUnboundedCommutatorWidth.{u}) :
    ∃ (H : Type u) (_ : Group H), Infinite H ∧ IsSimpleGroup H ∧ UnboundedCommutatorWidth H ∧
      ∃ Y : Set H, Y.Finite ∧ closure Y = ⊤ ∧ pw Y = 1 := by sorry

/-- Corollary 6. The finite-index condition on nontrivial normal subgroups
gives finite width after adjoining at most one element. -/
theorem just_infinite_lt_top_after_insert (X : Set G) (hX : closure X = ⊤)
    (hji : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H.FiniteIndex) :
    ∃ z : G, pw (insert z X) < ⊤ := by sorry

/-- Theorem 7, first assertion, with Feit–Thompson as an explicit input.
Some generating set of each finite nonabelian simple group has width above one. -/
theorem finite_simple_exists_width_gt_one
    (hOdd : Group.OddOrderImpliesSolvable.{u})
    {K : Type u} [Group K] [IsSimpleGroup K] [Finite K]
    (hne : ∃ a b : K, a * b ≠ b * a) :
    ∃ X : Set K, closure X = ⊤ ∧ 1 < pw X := by sorry

/-- Theorem 7, second assertion. For Aₙ a class of double transpositions
gives the lower bound n/4, expressed without rounding down. -/
theorem alternating_lower_bound (n : ℕ) (hn : 5 ≤ n) :
    ∃ X : Set (alternatingGroup (Fin n)), closure X = ⊤ ∧
      ∀ k : ℕ, pw X ≤ k → n ≤ 4 * k := by sorry

/-- No absolute bound works for every generating set, even just for Aₙ. -/
theorem unbounded_on_alternating (k : ℕ) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ X : Set (alternatingGroup (Fin n)), closure X = ⊤ ∧ k < pw X := by sorry

/-- The bound by |X| in Theorem 8 uses only the uniform covering theorem. -/
theorem linear_bound_by_generators (cover : Group.LinearClassCovering.{u}) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H],
      (∃ a b : H, a * b ≠ b * a) → ∀ X : Set H, closure X = ⊤ →
        pw X ≤ ↑(C * Nat.card X) := by sorry

/-- Theorem 8 for Aₙ, with explicit rank n − 1 and only the covering input. -/
theorem alternating_upper_bound (cover : Group.LinearClassCovering.{0}) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n → ∀ X : Set (alternatingGroup (Fin n)),
      closure X = ⊤ → pw X ≤ ↑(C * min (n - 1) (Nat.card X)) := by sorry

/-- Theorem 8 as an implication. For a supplied rank satisfying the
class-size estimate, the constant is independent of the group and generators.
The classification and the rank estimate for all families remain external. -/
theorem linear_bound_by_rank_and_generators (rank : ∀ (H : Type u) [Group H], ℕ)
    (cover : Group.LinearClassCovering.{u}) (size : Group.ClassSizeRankBound rank) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H],
      (∃ a b : H, a * b ≠ b * a) → ∀ X : Set H, closure X = ⊤ →
        pw X ≤ ↑(C * min (rank H) (Nat.card X)) := by sorry

end PalindromicWidth
