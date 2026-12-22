module

public import PalindromicWidth.Covering

/-! # The quantitative covering result used in Theorem 8 -/

@[expose] public section
namespace PalindromicWidth
universe u

/-- Class case of Liebeck and Shalev, Ann. of Math. 154 (2001),
Theorem 1.1. Round the absolute constant up to an integer. When
|G| ≤ |xᴳ|^m, at most c m factors from xᴳ suffice. -/
def _root_.Group.LinearClassCovering : Prop :=
  ∃ c : ℕ, ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    ∀ x : G, x ≠ 1 → ∀ m : ℕ, Nat.card G ≤ classSize x ^ m → ClassCovers x (c * m)

/-- The bound by the size of the generating set needs only the covering input. -/
theorem generating_set_bound (cover : Group.LinearClassCovering.{u}) :
    ∃ C : ℕ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      (∃ a b : G, a * b ≠ b * a) → ∀ X : Set G, Subgroup.closure X = ⊤ →
        WidthLE X (C * Nat.card X) := by
  obtain ⟨c, hc⟩ := cover
  refine ⟨2 * c + 1, Nat.succ_pos _, ?_⟩
  intro G _ _ _ hn X hg g
  obtain ⟨x, hx, hne, hsize⟩ := large_generator_class hn hg
  obtain ⟨l, hl, he, hk⟩ := width_of_class_cover hg hx (hc G hn x hne _ hsize) g
  rw [← Nat.mul_assoc] at hk
  exact ⟨l, hl, he, hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

end PalindromicWidth
