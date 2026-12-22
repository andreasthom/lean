module

public import PalindromicWidth.Involutions
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Max

/-!
# Theorem 8. Reduction to finite simple group estimates

The conjugation calculation and the counting argument using the whole
generating set are unconditional. Rank and covering estimates are explicit
inputs. The cardinal-power formulation avoids logarithms and rounding.
-/

@[expose] public section
namespace PalindromicWidth
open Subgroup
variable {G : Type*} [Group G] {X : Set G}

/-- A conjugate of a palindrome costs at most two palindromes. -/
theorem conjugate_two (hX : closure X = ⊤) {p : G} (hp : IsPal X p) (g : G) :
    ∃ a b, IsPal X a ∧ IsPal X b ∧ a * b = g * p * g⁻¹ := by
  obtain ⟨w, hw, hwg⟩ := exists_word hX g
  obtain ⟨v, hv, hpal, he⟩ := hp
  let u := invWord w
  refine ⟨(w ++ w.reverse).prod, (u.reverse ++ v ++ u).prod,
    ⟨_, hw.cat hw.rev, .append_reverse w, rfl⟩,
    ⟨_, (hw.inv.rev.cat hv).cat hw.inv, .of_reverse_eq ?_, rfl⟩, ?_⟩
  · simp [hpal.reverse_eq]
  · simp [u, hwg, he, mul_assoc]

/-- Every element is a product of at most k members of the conjugacy class of x. -/
def ClassCovers (x : G) (k : ℕ) : Prop :=
  ∀ g : G, ∃ l : List G, (∀ a ∈ l, IsConj x a) ∧ l.prod = g ∧ l.length ≤ k

theorem width_of_class_cover (hX : closure X = ⊤) {x : G} (hx : x ∈ X)
    {k : ℕ} (hc : ClassCovers x k) : WidthLE X (2 * k) := by
  have aux (l : List G) (hl : ∀ a ∈ l, IsConj x a) :
      ∃ w : List G, (∀ p ∈ w, IsPal X p) ∧ w.prod = l.prod ∧ w.length = 2 * l.length := by
    induction l with
    | nil => exact ⟨[], by simp⟩
    | cons a t ih =>
      obtain ⟨w, hw, hp, hn⟩ := ih (fun z hz => hl z (by simp [hz]))
      obtain ⟨g, hg⟩ := isConj_iff.mp (hl a (by simp))
      obtain ⟨b, c, hb, hd, he⟩ := conjugate_two hX (single _ (.inl hx)) g
      refine ⟨b :: c :: w, by simp [hb, hd]; exact hw, ?_, by simp; omega⟩
      simp only [List.prod_cons, hp, ← mul_assoc, he, hg]
  intro g
  obtain ⟨l, hl, h, hlen⟩ := hc g
  obtain ⟨w, hw, hp, hn⟩ := aux l hl
  exact ⟨w, hw, hp.trans h, hn.le.trans (Nat.mul_le_mul_left 2 hlen)⟩

/-- Size of the conjugacy class of x in a finite group. -/
noncomputable def classSize (x : G) : ℕ := Nat.card (Group.conjugatesOfSet {x})

/-- The images of all generators under conjugation determine the conjugator
when the center is trivial. Embed each orbit in one of maximal size. -/
theorem large_generator_class [Finite G] [IsSimpleGroup G]
    (hne : ∃ a b : G, a * b ≠ b * a) (hX : closure X = ⊤) :
    ∃ x ∈ X, x ≠ 1 ∧ Nat.card G ≤ classSize x ^ Nat.card X := by
  classical
  have hcenter := trivial_center hne
  have hnonempty : X.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hX
    exact bot_ne_top hX
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  have : Nonempty X := hnonempty.to_subtype
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset X)
    (fun z => classSize (z : G)) Finset.univ_nonempty
  have emb (z : X) : Nonempty (↥(Group.conjugatesOfSet {(z : G)}) ↪
      ↥(Group.conjugatesOfSet {(x : G)})) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [classSize, Nat.card_eq_fintype_card] using hmax z (Finset.mem_univ _)
  let f (g : G) (z : X) : ↥(Group.conjugatesOfSet {(x : G)}) :=
    (emb z).some ⟨g * z.val * g⁻¹, Group.conj_mem_conjugatesOfSet
      (Group.subset_conjugatesOfSet (Set.mem_singleton _))⟩
  have hi : Function.Injective f := by
    intro g h e
    have hc : h⁻¹ * g ∈ centralizer X := by
      apply mem_centralizer_iff.mpr
      intro z hz
      have hh : g * z * g⁻¹ = h * z * h⁻¹ :=
        congrArg Subtype.val ((emb ⟨z, hz⟩).some.injective (congrFun e ⟨z, hz⟩))
      calc
        z * (h⁻¹ * g) = h⁻¹ * (h * z * h⁻¹) * g := by group
        _ = h⁻¹ * (g * z * g⁻¹) * g := by rw [hh]
        _ = h⁻¹ * g * z := by group
    rw [← centralizer_closure, hX, coe_top, centralizer_univ, hcenter, mem_bot,
        inv_mul_eq_one] at hc
    exact hc.symm
  have hb : Nat.card G ≤ classSize (x : G) ^ Nat.card X := by
    simpa only [Nat.card_fun, classSize] using Nat.card_le_card_of_injective f hi
  refine ⟨x, x.property, ?_, hb⟩
  intro hx
  have hs : Group.conjugatesOfSet {(1 : G)} = {1} := by
    apply Set.Subset.antisymm _ Group.subset_conjugatesOfSet
    intro a ha
    obtain ⟨c, rfl⟩ := class_member ha
    simp
  rw [hx, classSize, hs] at hb
  have hg : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  exact (not_le.mpr hg) (by simpa using hb)

/-- Theorem 8 with two inputs from finite simple group theory. The rank
estimate is only asked for the group in question. Constants c and d must
be uniform over the family to deduce the paper's absolute constant. -/
theorem width_bound_of_class_estimates [Finite G] [IsSimpleGroup G]
    (hne : ∃ a b : G, a * b ≠ b * a) (hX : closure X = ⊤) (r c d : ℕ)
    (cover : ∀ x : G, x ≠ 1 → ∀ m : ℕ, Nat.card G ≤ classSize x ^ m →
      ClassCovers x (c * m))
    (rankBound : ∀ x : G, x ≠ 1 → Nat.card G ≤ classSize x ^ (d * r)) :
    WidthLE X (2 * c * max d 1 * min r (Nat.card X)) := by
  obtain ⟨x, hx, hn, hsize⟩ := large_generator_class hne hX
  have he : Nat.card G ≤ classSize x ^ min (d * r) (Nat.card X) := by
    rcases min_choice (d * r) (Nat.card X) with h | h
    · rw [h]; exact rankBound x hn
    · rw [h]; exact hsize
  have h := width_of_class_cover hX hx (cover x hn _ he)
  have hmin : min (d * r) (Nat.card X) ≤ max d 1 * min r (Nat.card X) := by
    rcases min_choice r (Nat.card X) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact (min_le_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  intro g
  obtain ⟨l, hl, hp, hk⟩ := h g
  refine ⟨l, hl, hp, hk.trans ?_⟩
  simp only [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmin)

end PalindromicWidth
