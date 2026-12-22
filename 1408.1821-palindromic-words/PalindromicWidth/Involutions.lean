module

public import PalindromicWidth.Width
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # Theorem 7. Generators of order two and the alternating groups -/

@[expose] public section
namespace PalindromicWidth
open Subgroup
variable {G : Type*} [Group G] {S : Set G}

/-- A nonidentity conjugacy class generates a simple group. -/
lemma class_generates [IsSimpleGroup G] {x : G} (hx : x ≠ 1) :
    closure (Group.conjugatesOfSet {x}) = ⊤ := by
  change normalClosure ({x} : Set G) = ⊤
  refine normalClosure_normal.eq_bot_or_eq_top.resolve_left ?_
  intro hb
  have hm : x ∈ normalClosure ({x} : Set G) := subset_normalClosure (Set.mem_singleton _)
  rw [hb] at hm
  exact hx (mem_bot.mp hm)

lemma class_member {x a : G} (ha : a ∈ Group.conjugatesOfSet {x}) :
    ∃ c : G, c * x * c⁻¹ = a := by
  obtain ⟨b, hb, h⟩ := Group.mem_conjugatesOfSet_iff.mp ha
  rw [Set.mem_singleton_iff.mp hb] at h
  exact isConj_iff.mp h

lemma involution_class {x : G} (hx : x⁻¹ = x) :
    ∀ a ∈ Group.conjugatesOfSet {x}, a⁻¹ = a := by
  intro a ha
  obtain ⟨c, rfl⟩ := class_member ha
  simp [mul_inv_rev, hx, mul_assoc]

/-- The two parity cases in Theorem 7. A palindrome in involutions
has value one in even length and is conjugate to its middle letter in odd length. -/
theorem midpoint_cases (hi : ∀ a ∈ S, a⁻¹ = a) {w : List G}
    (hw : Allowed S w) (hpal : w.Palindrome) :
    (Even w.length ∧ w.prod = 1) ∨
      (Odd w.length ∧ ∃ a ∈ S, ∃ c : G, c * a * c⁻¹ = w.prod) := by
  have hs : ∀ a ∈ w, a ∈ S := by
    intro a ha
    rcases hw a ha with h | h
    · exact h
    · have e := hi _ h
      rw [inv_inv] at e
      rwa [e]
  clear hw
  induction hpal with
  | nil => exact .inl ⟨⟨0, rfl⟩, rfl⟩
  | singleton x => exact .inr ⟨odd_one, x, hs x (by simp), 1, by simp⟩
  | @cons_concat x l _ ih =>
    have ex := hi x (hs x (by simp))
    rcases ih (fun a ha => hs a (by simp [ha])) with ⟨hl, he⟩ | ⟨hl, a, ha, c, hc⟩
    · refine .inl ⟨by simp only [List.length_cons, List.length_append]; exact hl.add even_two, ?_⟩
      simpa [he] using (show x * x = 1 by simpa only [ex] using mul_inv_cancel x)
    · exact .inr ⟨by simp only [List.length_cons, List.length_append]; exact hl.add_even even_two, a, ha, x * c,
        by simp [← hc, mul_inv_rev, ex, mul_assoc]⟩

theorem midpoint (hi : ∀ a ∈ S, a⁻¹ = a) {p : G} (hp : IsPal S p) :
    p = 1 ∨ ∃ a ∈ S, ∃ c : G, c * a * c⁻¹ = p := by
  obtain ⟨w, hw, hpal, rfl⟩ := hp
  exact (midpoint_cases hi hw hpal).imp And.right And.right

/-- A nonabelian simple group has trivial center. -/
theorem trivial_center [IsSimpleGroup G] (hne : ∃ a b : G, a * b ≠ b * a) :
    center G = ⊥ := by
  refine (Subgroup.Normal.eq_bot_or_eq_top (center G)).resolve_right ?_
  intro hc
  obtain ⟨a, b, hab⟩ := hne
  exact hab (mem_center_iff.mp (show b ∈ center G by rw [hc]; exact mem_top b) a)

/-- Theorem 7. A nonabelian finite simple group cannot be a 2-group.
Cauchy's theorem for an odd prime divisor gives the required witness. -/
theorem odd_prime_order [IsSimpleGroup G] [Finite G] (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ g : G, (orderOf g).Prime ∧ Odd (orderOf g) := by
  have hn : ¬ IsPGroup 2 G :=
    fun h => h.bot_lt_center.ne (trivial_center hne).symm
  rw [isPGroup_iff_primeFactors_card_subset (by decide : 2 ≠ 0),
    Nat.prime_two.primeFactors, Finset.subset_iff] at hn
  push Not at hn
  obtain ⟨p, hp, hne2⟩ := hn
  have hprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hprime⟩
  let := Fintype.ofFinite G
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
  rw [Finset.mem_singleton] at hne2
  exact ⟨g, hg.symm ▸ hprime, hg.symm ▸ hprime.odd_of_ne_two hne2⟩

/-- In a nonabelian finite simple group a conjugacy class of involutions
generates, but its palindromes miss every element of odd prime order. -/
theorem width_gt_one_of_involution [IsSimpleGroup G] [Finite G] (hne : ∃ a b : G, a * b ≠ b * a)
    (hinv : ∃ x : G, x ≠ 1 ∧ x⁻¹ = x) :
    ∃ X : Set G, closure X = ⊤ ∧ ¬ WidthLE X 1 := by
  obtain ⟨x, hx, hxx⟩ := hinv
  obtain ⟨g, hp, ho⟩ := odd_prime_order hne
  refine ⟨_, class_generates hx, fun hw => ?_⟩
  have he : g⁻¹ = g := by
    rcases midpoint (involution_class hxx) (width_one_iff.mp hw g) with h | ⟨a, ha, c, rfl⟩
    · simp [h]
    · simp [mul_inv_rev, involution_class hxx _ ha, mul_assoc]
  have hd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [sq]
    simpa only [he] using mul_inv_cancel g)
  have ht := (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left hp.ne_one
  rw [ht] at ho
  exact (by decide : ¬ Odd 2) ho

/-- Even order suffices by Cauchy's theorem. -/
theorem width_gt_one_of_even_order [IsSimpleGroup G] [Finite G] (hne : ∃ a b : G, a * b ≠ b * a)
    (he : Even (Nat.card G)) :
    ∃ X : Set G, closure X = ⊤ ∧ ¬ WidthLE X 1 := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, even_iff_two_dvd] at he
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 he
  refine width_gt_one_of_involution hne ⟨x, fun h => ?_, ?_⟩
  · simp [h] at hx
  · apply inv_eq_of_mul_eq_one_right
    rw [← sq, ← hx]
    exact pow_orderOf_eq_one x

end PalindromicWidth
