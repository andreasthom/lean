module

public import PalindromicWidth.Width

/-!
# Comparison with the signed alphabet in §2

The same group element might be represented by two different signed
letters. Lift matching positions together to preserve the palindrome.
-/

@[expose] public section
namespace PalindromicWidth
variable {G : Type*} [Group G] {X : Set G}

/-- A generator labelled true represents the generator itself. -/
def letter (X : Set G) (t : X × Bool) : G :=
  if t.2 then t.1.val else t.1.val⁻¹

private lemma choose_letter {a : G} (h : a ∈ X ∨ a⁻¹ ∈ X) :
    ∃ t : X × Bool, letter X t = a := by
  rcases h with ha | ha
  · exact ⟨(⟨a, ha⟩, true), rfl⟩
  · exact ⟨(⟨a⁻¹, ha⟩, false), inv_inv a⟩

private lemma lift_word {w : List G} (hp : w.Palindrome) (hw : Allowed X w) :
    ∃ v : List (X × Bool), v.Palindrome ∧ v.map (letter X) = w := by
  induction hp with
  | nil => exact ⟨[], .nil, rfl⟩
  | singleton a =>
    obtain ⟨t, h⟩ := choose_letter (hw a (by simp))
    exact ⟨[t], .singleton _, by simp [h]⟩
  | @cons_concat a l _ ih =>
    obtain ⟨t, h⟩ := choose_letter (hw a (by simp))
    obtain ⟨v, hv, he⟩ := ih (fun x hx => hw x (by simp [hx]))
    exact ⟨t :: (v ++ [t]), .cons_concat _ hv, by simp [h, he]⟩

/-- Palindromic representatives using group values give precisely the same
elements as palindromes in formal positive and negative letters. -/
theorem signed_iff (X : Set G) (g : G) :
    IsPal X g ↔ ∃ w : List (X × Bool), w.Palindrome ∧ (w.map (letter X)).prod = g := by
  constructor
  · rintro ⟨w, hw, hp, rfl⟩
    obtain ⟨v, hv, he⟩ := lift_word hp hw
    exact ⟨v, hv, by rw [he]⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, ?_, hw.map _, rfl⟩
    intro a ha
    obtain ⟨⟨b, s⟩, _, rfl⟩ := List.mem_map.mp ha
    cases s <;> simp [letter, b.property]

lemma no_zero_width [Nontrivial G] (X : Set G) : ¬ WidthLE X 0 := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨w, _, he, hl⟩ := h g
  have hw : w = [] := by simpa using hl
  exact hg (by simpa [hw] using he.symm)

/-- Theorem 4 with the exact width and preservation of finite generation. -/
theorem width_one_finite_extension [IsSimpleGroup G] (X : Set G) (hfin : X.Finite)
    (hX : Subgroup.closure X = ⊤) (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ z : G, (insert z X).Finite ∧ Subgroup.closure (insert z X) = ⊤ ∧
      WidthLE (insert z X) 1 ∧ ¬ WidthLE (insert z X) 0 := by
  obtain ⟨x, _, y, _, hp⟩ := all_palindromes_after_insert X hX hne
  exact ⟨x * y, hfin.insert _, generates_insert hX _, width_one_iff.mpr hp, no_zero_width _⟩

end PalindromicWidth
