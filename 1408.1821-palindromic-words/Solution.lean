module

public import PalindromicWidth

/-! # Palindromic words in simple groups

Elisabeth Fink and Andreas Thom, arXiv:1408.1821v2, §§2–3.
The external inputs occur only in the statements that use them. -/

public section
namespace PalindromicWidth
open Subgroup
universe u
variable {G : Type*} [Group G]

/-- Theorem 4. Adjoining one product of generators gives exact width one. -/
theorem simple_eq_one_after_insert [IsSimpleGroup G] (X : Set G) (hX : closure X = ⊤)
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ x ∈ X, ∃ y ∈ X, pw (insert (x * y) X) = 1 := by
  obtain ⟨x, hx, y, hy, hp⟩ := all_palindromes_after_insert X hX hne
  exact ⟨x, hx, y, hy, pw_eq_one (width_one_iff.mpr hp)⟩

/-- Corollary 5, assuming Muranov's existence theorem. A finitely generated
infinite simple group can have unbounded commutator width and palindromic width one. -/
theorem exists_width_one_with_unbounded_commutator_width
    (hExists : Group.ExistsSimpleWithUnboundedCommutatorWidth.{u}) :
    ∃ (H : Type u) (_ : Group H), Infinite H ∧ IsSimpleGroup H ∧ UnboundedCommutatorWidth H ∧
      ∃ Y : Set H, Y.Finite ∧ closure Y = ⊤ ∧ pw Y = 1 := by
  obtain ⟨H, inst, hInf, hS, hcw, Y, hf, hg, hw, _⟩ := width_one_of_unbounded_commutator_width hExists
  exact ⟨H, inst, hInf, hS, hcw, Y, hf, hg, pw_eq_one hw⟩

/-- Corollary 6. The finite-index condition on nontrivial normal subgroups
gives finite width after adjoining at most one element. -/
theorem just_infinite_lt_top_after_insert (X : Set G) (hX : closure X = ⊤)
    (hji : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H.FiniteIndex) :
    ∃ z : G, pw (insert z X) < ⊤ := by
  obtain ⟨z, k, hk⟩ := finite_width_after_insert X hX hji
  exact ⟨z, lt_of_le_of_lt ((pw_le_iff _ k).mpr hk) (ENat.natCast_lt_top _)⟩

/-- Theorem 7, first assertion, with Feit–Thompson as an explicit input.
Some generating set of each finite nonabelian simple group has width above one. -/
theorem finite_simple_exists_width_gt_one
    (hOdd : Group.OddOrderImpliesSolvable.{u})
    {K : Type u} [Group K] [IsSimpleGroup K] [Finite K]
    (hne : ∃ a b : K, a * b ≠ b * a) :
    ∃ X : Set K, closure X = ⊤ ∧ 1 < pw X := by
  obtain ⟨X, hg, h⟩ := width_gt_one_of_odd_order_solvable hOdd hne
  exact ⟨X, hg, lt_of_not_ge fun hw => h ((pw_le_iff X 1).mp (by simpa using hw))⟩

/-- Theorem 7, second assertion. For Aₙ a class of double transpositions
gives the lower bound n/4, expressed without rounding down. -/
theorem alternating_lower_bound (n : ℕ) (hn : 5 ≤ n) :
    ∃ X : Set (alternatingGroup (Fin n)), closure X = ⊤ ∧
      ∀ k : ℕ, pw X ≤ k → n ≤ 4 * k := by
  obtain ⟨X, hg, h⟩ := alternating_support_bound n hn
  exact ⟨X, hg, fun k hk => h k ((pw_le_iff _ _).mp hk)⟩

/-- No absolute bound works for every generating set, even just for Aₙ. -/
theorem unbounded_on_alternating (k : ℕ) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ X : Set (alternatingGroup (Fin n)), closure X = ⊤ ∧ k < pw X := by
  obtain ⟨n, hn, X, hg, h⟩ := no_uniform_bound k
  exact ⟨n, hn, X, hg, lt_of_not_ge fun hw => h ((pw_le_iff X k).mp hw)⟩

/-- The bound by |X| in Theorem 8 uses only the uniform covering theorem. -/
theorem linear_bound_by_generators (cover : Group.LinearClassCovering.{u}) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H],
      (∃ a b : H, a * b ≠ b * a) → ∀ X : Set H, closure X = ⊤ →
        pw X ≤ ↑(C * Nat.card X) := by
  obtain ⟨C, hc, h⟩ := generating_set_bound cover
  exact ⟨C, hc, fun H _ _ _ hn X hg => (pw_le_iff _ _).mpr (h H hn X hg)⟩

/-- Theorem 8 for Aₙ, with explicit rank n − 1 and only the covering input. -/
theorem alternating_upper_bound (cover : Group.LinearClassCovering.{0}) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n → ∀ X : Set (alternatingGroup (Fin n)),
      closure X = ⊤ → pw X ≤ ↑(C * min (n - 1) (Nat.card X)) := by
  obtain ⟨C, hc, h⟩ := alternating_bound_of_class_covering cover
  exact ⟨C, hc, fun n hn X hg => (pw_le_iff _ _).mpr (h n hn X hg)⟩

/-- Theorem 8 as an implication. For a supplied rank satisfying the
class-size estimate, the constant is independent of the group and generators.
The classification and the rank estimate for all families remain external. -/
theorem linear_bound_by_rank_and_generators (rank : ∀ (H : Type u) [Group H], ℕ)
    (cover : Group.LinearClassCovering.{u}) (size : Group.ClassSizeRankBound rank) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H],
      (∃ a b : H, a * b ≠ b * a) → ∀ X : Set H, closure X = ⊤ →
        pw X ≤ ↑(C * min (rank H) (Nat.card X)) := by
  obtain ⟨C, hc, h⟩ := uniform_bound_of_class_estimates rank cover size
  exact ⟨C, hc, fun H _ _ _ hn X hg => (pw_le_iff _ _).mpr (h H hn X hg)⟩

end PalindromicWidth
