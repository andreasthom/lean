module

public import PalindromicWidth.Involutions

/-! # Theorem 7, alternating groups

Use a conjugacy class of double transpositions. The lower bound needs an
even permutation moving every point, including when n is even. -/

public section
namespace PalindromicWidth
open Equiv Equiv.Perm
variable {n : ℕ}

private lemma even_permutation_of_type (m : Multiset ℕ) (hsize : m.sum ≤ n)
    (hparts : ∀ a ∈ m, 2 ≤ a) (hp : Even (m.sum + m.card)) :
    ∃ x : alternatingGroup (Fin n), (x : Perm (Fin n)).cycleType = m := by
  obtain ⟨x, hx⟩ := (exists_with_cycleType_iff (Fin n) (m := m)).mpr
    ⟨by simpa using hsize, hparts⟩
  have he : x ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup, sign_of_cycleType, hx]
    exact hp.neg_one_pow
  exact ⟨⟨x, he⟩, hx⟩

/-- An n-cycle for n odd, a transposition and an (n−2)-cycle for n even. -/
theorem full_support (hn : 5 ≤ n) :
    ∃ g : alternatingGroup (Fin n), (g : Perm (Fin n)).supportFinset.card = n := by
  suffices ∃ m : Multiset ℕ, m.sum = n ∧ (∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + m.card) by
    obtain ⟨m, hs, ha, hp⟩ := this
    obtain ⟨x, hx⟩ := even_permutation_of_type m hs.le ha hp
    exact ⟨x, by rw [← sum_cycleType, hx, hs]⟩
  by_cases h : n % 2 = 1
  · exact ⟨{n}, by simp, by simp; omega, by simp [Nat.even_iff]; omega⟩
  · refine ⟨{2, n - 2}, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · simp [Nat.even_iff]; omega

theorem double_swap (hn : 5 ≤ n) :
    ∃ x : alternatingGroup (Fin n), x ≠ 1 ∧ x⁻¹ = x ∧
      (x : Perm (Fin n)).supportFinset.card = 4 := by
  obtain ⟨x, hx⟩ := even_permutation_of_type (n := n) {2, 2}
    (by simp; omega) (by simp) (by simp [Nat.even_iff])
  have hs : (x : Perm (Fin n)).supportFinset.card = 4 := by
    rw [← sum_cycleType, hx]; simp
  refine ⟨x, fun he => ?_, ?_, hs⟩
  · simp [he] at hs
  · apply Subtype.ext
    change (x : Perm (Fin n))⁻¹ = (x : Perm (Fin n))
    apply inv_eq_of_mul_eq_one_right
    rw [← sq, ← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, hx]
    simp

private lemma small_support {x : alternatingGroup (Fin n)} (hx : x⁻¹ = x)
    (hs : (x : Perm (Fin n)).supportFinset.card = 4)
    {p : alternatingGroup (Fin n)} (hp : IsPal (Group.conjugatesOfSet {x}) p) :
    (p : Perm (Fin n)).supportFinset.card ≤ 4 := by
  rcases midpoint (involution_class hx) hp with he | ⟨a, ha, c, rfl⟩
  · simp [he]
  · obtain ⟨b, rfl⟩ := class_member ha
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, card_supportFinset_conj, hs, le_rfl]

private theorem product_support (l : List (alternatingGroup (Fin n)))
    (hl : ∀ p ∈ l, (p : Perm (Fin n)).supportFinset.card ≤ 4) :
    (l.prod : Perm (Fin n)).supportFinset.card ≤ 4 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, Subgroup.coe_mul, List.length_cons]
    refine (Finset.card_le_card (supportFinset_mul_subset _ _)).trans
      ((Finset.card_union_le _ _).trans ?_)
    have ha := hl a (by simp)
    have ht := ih (fun p hp => hl p (by simp [hp]))
    omega

/-- Theorem 7, second assertion. The integer inequality expresses the bound
n/4 without silently rounding down when n is not a multiple of four. -/
theorem alternating_support_bound (n : ℕ) (hn : 5 ≤ n) :
    ∃ X : Set (alternatingGroup (Fin n)), Subgroup.closure X = ⊤ ∧
      ∀ k : ℕ, WidthLE X k → n ≤ 4 * k := by
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  obtain ⟨x, hx, hi, hs⟩ := double_swap hn
  obtain ⟨g, hg⟩ := full_support hn
  refine ⟨_, class_generates hx, fun k hk => ?_⟩
  obtain ⟨l, hl, he, hlen⟩ := hk g
  have h := product_support l (fun p hp => small_support hi hs (hl p hp))
  rw [he, hg] at h
  exact h.trans (Nat.mul_le_mul_left 4 hlen)

end PalindromicWidth
