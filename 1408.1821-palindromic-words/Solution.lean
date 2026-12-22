module

public import FinkThom

/-! # Palindromic words in simple groups

Elisabeth Fink and Andreas Thom, arXiv:1408.1821v2, §§2–3.
The external inputs occur only in the statements that use them. -/

public section
namespace PalindromicWidth
open FinkThom Subgroup
universe u
variable {G : Type*} [Group G]

/-- Theorem 4. Adjoining one product of generators gives exact width one. -/
theorem simple [IsSimpleGroup G] (X : Set G) (hX : closure X = ⊤)
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ x ∈ X, ∃ y ∈ X, pw (insert (x * y) X) = 1 := by
  obtain ⟨x, hx, y, hy, hp⟩ := theorem4 X hX hne
  exact ⟨x, hx, y, hy, pw_eq_one (width_one_iff.mpr hp)⟩

/-- Corollary 5, assuming Muranov's existence theorem. A finitely generated
infinite simple group can have unbounded commutator width and palindromic width one. -/
theorem commutator (muranov : Muranov.{u}) :
    ∃ (H : Type u) (_ : Group H), Infinite H ∧ IsSimpleGroup H ∧ UnboundedCW H ∧
      ∃ Y : Set H, Y.Finite ∧ closure Y = ⊤ ∧ pw Y = 1 := by
  obtain ⟨H, inst, hInf, hS, hcw, Y, hf, hg, hw, _⟩ := corollary5_of_muranov muranov
  exact ⟨H, inst, hInf, hS, hcw, Y, hf, hg, pw_eq_one hw⟩

/-- Corollary 6. The finite-index condition on nontrivial normal subgroups
gives finite width after adjoining at most one element. -/
theorem justInfinite (X : Set G) (hX : closure X = ⊤)
    (hji : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H.FiniteIndex) :
    ∃ z : G, pw (insert z X) < ⊤ := by
  obtain ⟨z, k, hk⟩ := corollary6 X hX hji
  exact ⟨z, lt_of_le_of_lt ((pw_le_iff _ k).mpr hk) (ENat.natCast_lt_top _)⟩

/-- Theorem 7, first assertion, with Feit–Thompson as an explicit input.
Some generating set of each finite nonabelian simple group has width above one. -/
theorem finiteSimple
    (feitThompson : ∀ {H : Type u} [Group H] [Finite H],
      Odd (Nat.card H) → Group.IsSolvable H)
    {K : Type u} [Group K] [IsSimpleGroup K] [Finite K]
    (hne : ∃ a b : K, a * b ≠ b * a) :
    ∃ X : Set K, closure X = ⊤ ∧ 1 < pw X := by
  obtain ⟨X, hg, h⟩ := theorem7_of_odd_order (@feitThompson) hne
  exact ⟨X, hg, lt_of_not_ge fun hw => h ((pw_le_iff X 1).mp (by simpa using hw))⟩

/-- Theorem 7, second assertion. For Aₙ a class of double transpositions
gives the lower bound n/4, expressed without rounding down. -/
theorem alternating (n : ℕ) (hn : 5 ≤ n) :
    ∃ X : Set (alternatingGroup (Fin n)), closure X = ⊤ ∧
      ∀ k : ℕ, pw X ≤ k → n ≤ 4 * k := by
  obtain ⟨X, hg, h⟩ := theorem7_alternating n hn
  exact ⟨X, hg, fun k hk => h k ((pw_le_iff _ _).mp hk)⟩

/-- No absolute bound works for every generating set, even just for Aₙ. -/
theorem unbounded (k : ℕ) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ X : Set (alternatingGroup (Fin n)), closure X = ⊤ ∧ k < pw X := by
  obtain ⟨n, hn, X, hg, h⟩ := no_uniform_bound k
  exact ⟨n, hn, X, hg, lt_of_not_ge fun hw => h ((pw_le_iff X k).mp hw)⟩

/-- The bound by |X| in Theorem 8 uses only the uniform covering theorem. -/
theorem generatingSet (cover : LiebeckShalev.{u}) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H],
      (∃ a b : H, a * b ≠ b * a) → ∀ X : Set H, closure X = ⊤ →
        pw X ≤ ↑(C * Nat.card X) := by
  obtain ⟨C, hc, h⟩ := generating_set_bound cover
  exact ⟨C, hc, fun H _ _ _ hn X hg => (pw_le_iff _ _).mpr (h H hn X hg)⟩

/-- Theorem 8 for Aₙ, with explicit rank n − 1 and only the covering input. -/
theorem alternatingUpper (cover : LiebeckShalev.{0}) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n → ∀ X : Set (alternatingGroup (Fin n)),
      closure X = ⊤ → pw X ≤ ↑(C * min (n - 1) (Nat.card X)) := by
  obtain ⟨C, hc, h⟩ := theorem8_alternating cover
  exact ⟨C, hc, fun n hn X hg => (pw_le_iff _ _).mpr (h n hn X hg)⟩

/-- Theorem 8 as an implication. For a supplied rank satisfying the
class-size estimate, the constant is independent of the group and generators.
The classification and the rank estimate for all families remain external. -/
theorem rankBound (rank : ∀ (H : Type u) [Group H], ℕ)
    (cover : LiebeckShalev.{u}) (size : RankClassBound rank) :
    ∃ C : ℕ, 0 < C ∧ ∀ (H : Type u) [Group H] [Finite H] [IsSimpleGroup H],
      (∃ a b : H, a * b ≠ b * a) → ∀ X : Set H, closure X = ⊤ →
        pw X ≤ ↑(C * min (rank H) (Nat.card X)) := by
  obtain ⟨C, hc, h⟩ := theorem8_of_estimates rank cover size
  exact ⟨C, hc, fun H _ _ _ hn X hg => (pw_le_iff _ _).mpr (h H hn X hg)⟩

end PalindromicWidth
