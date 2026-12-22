module

public import PalindromicWidth.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! # Finite width and Corollary 6 -/

@[expose] public section
namespace PalindromicWidth
variable {G : Type*} [Group G] {S : Set G}

lemma single (a : G) (ha : a ∈ S ∨ a⁻¹ ∈ S) : IsPal S a :=
  ⟨[a], by simpa [Allowed] using ha, List.Palindrome.singleton _, by simp⟩

lemma width_one_iff : WidthLE S 1 ↔ ∀ g, IsPal S g := by
  constructor
  · intro h g
    obtain ⟨l, hl, rfl, hk⟩ := h g
    match l with
    | [] => exact ⟨[], by simp [Allowed], .nil, rfl⟩
    | [a] => simpa using hl a (by simp)
    | _ :: _ :: _ => simp at hk
  · exact fun h g => ⟨[g], fun a _ => h a, by simp, le_rfl⟩

/-- A shortest representative word for a given left coset. -/
theorem shortest_coset_word (hS : Subgroup.closure S = ⊤)
    (H : Subgroup G) (q : G ⧸ H) :
    ∃ w : List G, Allowed S w ∧ (w.prod : G ⧸ H) = q ∧
      ∀ v : List G, Allowed S v → (v.prod : G ⧸ H) = q → w.length ≤ v.length := by
  classical
  have h : ∃ n : ℕ, ∃ w : List G, Allowed S w ∧ (w.prod : G ⧸ H) = q ∧ w.length = n := by
    obtain ⟨w, hw, he⟩ := exists_word hS q.out
    exact ⟨w.length, w, hw, by rw [he]; exact Quotient.out_eq q, rfl⟩
  obtain ⟨w, hw, he, hn⟩ := Nat.find_spec h
  exact ⟨w, hw, he, fun v hv eq => hn.le.trans (Nat.find_min' h ⟨v, hv, eq, rfl⟩)⟩

/-- Bound the lengths of shortest words over the finite quotient. -/
theorem finite_width_of_finite_index (hS : Subgroup.closure S = ⊤)
    (H : Subgroup G) (hH : H.FiniteIndex) (hp : ∀ a ∈ H, IsPal S a) :
    ∃ k : ℕ, WidthLE S k := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp hH
  choose w hw he _ using shortest_coset_word hS H
  obtain ⟨k, hk⟩ := (Set.finite_range (fun q => (w q).length)).bddAbove
  refine ⟨k + 1, fun g => ?_⟩
  let q : G ⧸ H := g
  have hm : (w q).prod⁻¹ * g ∈ H := QuotientGroup.eq.mp (he q)
  refine ⟨w q ++ [(w q).prod⁻¹ * g], ?_, by simp, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact single a (hw q a h)
    · rw [List.mem_singleton.mp h]
      exact hp _ hm
  · simpa using Nat.add_le_add_right (show (w q).length ≤ k from hk ⟨q, rfl⟩) 1

lemma powers_are_palindromes {x : G} (hx : x ∈ S) (a : G) (ha : a ∈ Subgroup.zpowers x) :
    IsPal S a := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have aux (b : G) (hb : b ∈ S ∨ b⁻¹ ∈ S) (j : ℕ) : IsPal S (b ^ j) := by
    refine ⟨List.replicate j b, ?_, .of_reverse_eq List.reverse_replicate, List.prod_replicate _ _⟩
    intro z hz
    rw [(List.mem_replicate.mp hz).2]
    exact hb
  cases k with
  | ofNat n => simpa using aux x (.inl hx) n
  | negSucc n => simpa [zpow_negSucc, inv_pow] using aux x⁻¹ (.inr (by simpa using hx)) (n+1)

/-- Corollary 6, including the abelian case. Only the finite-index condition
on nontrivial normal subgroups is needed. The witness z may already lie in X. -/
theorem finite_width_after_insert (X : Set G) (hX : Subgroup.closure X = ⊤)
    (hji : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → H.FiniteIndex) :
    ∃ z : G, ∃ k : ℕ, WidthLE (insert z X) k := by
  by_cases hn : ∃ a b : G, a * b ≠ b * a
  · obtain ⟨x, _, y, _, hN⟩ := reversed_relations_ne_bot_after_insert X hX hn
    have hg := generates_insert hX (x * y)
    exact ⟨x * y, finite_width_of_finite_index hg _
      (hji _ (reversedRelations_normal hg) hN) (fun _ => isPal_of_mem_reversedRelations)⟩
  · push Not at hn
    by_cases h : ∃ x ∈ X, x ≠ 1
    · obtain ⟨x, hx, hne⟩ := h
      have hN : (Subgroup.zpowers x).Normal := by
        constructor
        intro a ha b
        rwa [hn b a, mul_assoc, mul_inv_cancel, mul_one]
      have hfi := hji _ hN (mt Subgroup.zpowers_eq_bot.mp hne)
      exact ⟨x, finite_width_of_finite_index (generates_insert hX _) _ hfi
        (powers_are_palindromes (Set.mem_insert _ _))⟩
    · push Not at h
      have hb : (⊤ : Subgroup G) ≤ ⊥ := by
        rw [← hX, Subgroup.closure_le]
        exact fun x hx => Subgroup.mem_bot.mpr (h x hx)
      refine ⟨1, 0, fun g => ⟨[], by simp, ?_, le_rfl⟩⟩
      exact (Subgroup.mem_bot.mp (hb (Subgroup.mem_top g))).symm

end PalindromicWidth
