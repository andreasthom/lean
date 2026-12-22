module

public import PalindromicWidth.Letters
public import Mathlib.Data.ENat.Lattice

/-! # The extended-natural-valued width of §2 -/

@[expose] public section
namespace PalindromicWidth
variable {G : Type*} [Group G] {X : Set G}

/-- The minimum number of palindromic factors of g, with value ∞
if no factorization exists. Lists include the empty factorization. -/
noncomputable def palLength (X : Set G) (g : G) : ℕ∞ :=
  ⨅ l : {l : List G // (∀ p ∈ l, IsPal X p) ∧ l.prod = g}, (l.val.length : ℕ∞)

/-- Palindromic width is the supremum of the minimum lengths. -/
noncomputable def pw (X : Set G) : ℕ∞ := ⨆ g : G, palLength X g

theorem palLength_le_iff (g : G) (k : ℕ) :
    palLength X g ≤ k ↔
      ∃ l : List G, (∀ a ∈ l, IsPal X a) ∧ l.prod = g ∧ l.length ≤ k := by
  rw [← ENat.lt_natCast_add_one_iff, palLength, iInf_lt_iff]
  simp only [ENat.lt_natCast_add_one_iff, ENat.natCast_le_natCast]
  constructor
  · rintro ⟨⟨l, hl, he⟩, h⟩
    exact ⟨l, hl, he, h⟩
  · rintro ⟨l, hl, he, h⟩
    exact ⟨⟨l, hl, he⟩, h⟩

/-- Each element has finite length when the alphabet generates. -/
theorem palLength_finite (hX : Subgroup.closure X = ⊤) (g : G) : palLength X g < ⊤ := by
  obtain ⟨w, hw, he⟩ := exists_word hX g
  exact lt_of_le_of_lt ((palLength_le_iff g w.length).mpr
    ⟨w, fun a ha => single a (hw a ha), he, le_rfl⟩) (ENat.natCast_lt_top _)

/-- The finite bounds in the proofs characterize the supremum exactly. -/
theorem pw_le_iff (X : Set G) (k : ℕ) : pw X ≤ k ↔ WidthLE X k := by
  simp only [pw, iSup_le_iff, palLength_le_iff, WidthLE]

theorem pw_eq_one [Nontrivial G] (hw : WidthLE X 1) : pw X = 1 := by
  apply le_antisymm
  · simpa using (pw_le_iff X 1).mpr hw
  · by_contra! h
    apply no_zero_width X
    exact (pw_le_iff X 0).mp (by simpa using (Order.lt_one_iff.mp h).le)

end PalindromicWidth
