module

public import PalindromicWidth.CommutatorWidth
public import PalindromicWidth.ClassSizes
public import PalindromicWidth.Alternating

/-! # Existential and uniform versions of the consequences in §3 -/

public section
namespace PalindromicWidth
open Subgroup
universe u

/-- Consequence of Theorem 7. No natural number bounds the widths across
all the indicated generating sets, even just in alternating groups. -/
theorem no_uniform_bound (k : ℕ) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ X : Set (alternatingGroup (Fin n)),
      closure X = ⊤ ∧ ¬ WidthLE X k := by
  obtain ⟨X, hg, hp⟩ := alternating_support_bound (4 * k + 5) (by omega)
  exact ⟨_, by omega, X, hg, fun hw => by have := hp k hw; omega⟩

/-- The order of quantifiers in Theorem 8. The rank function and the two
uniform estimates are external inputs, including for any exceptional families. -/
theorem uniform_bound_of_class_estimates
    (rank : ∀ (G : Type u) [Group G], ℕ)
    (cover : Group.LinearClassCovering.{u})
    (size : Group.ClassSizeRankBound rank) :
    ∃ C : ℕ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      (∃ a b : G, a * b ≠ b * a) → ∀ X : Set G, closure X = ⊤ →
        WidthLE X (C * min (rank G) (Nat.card X)) := by
  obtain ⟨c, hc⟩ := cover
  obtain ⟨d, hd⟩ := size
  refine ⟨2 * c * max d 1 + 1, Nat.succ_pos _, ?_⟩
  intro G _ _ _ hn X hg g
  obtain ⟨l, hl, he, hk⟩ :=
    width_bound_of_class_estimates hn hg (rank G) c d (hc G hn) (hd G hn) g
  exact ⟨l, hl, he, hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

/-- For alternating groups the class estimate is internal. Only [7] remains. -/
theorem alternating_bound_of_class_covering (cover : Group.LinearClassCovering.{0}) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n → ∀ X : Set (alternatingGroup (Fin n)),
      closure X = ⊤ → WidthLE X (C * min (n - 1) (Nat.card X)) := by
  obtain ⟨c, hc⟩ := cover
  refine ⟨2 * c * max 2 1 + 1, Nat.succ_pos _, ?_⟩
  intro n hn X hg g
  let A := alternatingGroup (Fin n)
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa using hn)
  have hne : ∃ a b : A, a * b ≠ b * a := by
    by_contra! h
    have hh : IsMulCommutative A := ⟨⟨h⟩⟩
    have := alternatingGroup.isMulCommutative_iff_card_le_three.mp hh
    rw [Nat.card_fin] at this
    omega
  obtain ⟨l, hl, he, hk⟩ :=
    width_bound_of_class_estimates hne hg (n - 1) c 2 (hc A hne) (alternating_class_bound hn) g
  exact ⟨l, hl, he, hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

end PalindromicWidth
