module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Data.List.Palindrome
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Push

/-!
# Palindromic words in simple groups

Lemma 2, Proposition 3 and Theorem 4 of
Elisabeth Fink and Andreas Thom, https://arxiv.org/abs/1408.1821v2, §3.

The file Letters proves equivalence with the formal signed alphabet.
Reversal acts on words and depends on the representative.
-/

@[expose] public section
namespace PalindromicWidth
variable {G : Type*} [Group G] {S : Set G}

/-- A word in the alphabet S and inverses of letters from S. -/
def Allowed (S : Set G) (w : List G) : Prop :=
  ∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S

/-- Palindromicity is a condition on a representative, not on all representatives. -/
def IsPal (S : Set G) (g : G) : Prop :=
  ∃ w : List G, Allowed S w ∧ w.Palindrome ∧ w.prod = g

/-- Uniform width at most k, with the empty product allowed. -/
def WidthLE (S : Set G) (k : ℕ) : Prop :=
  ∀ g : G, ∃ l : List G, (∀ a ∈ l, IsPal S a) ∧ l.prod = g ∧ l.length ≤ k

lemma Allowed.cat {v w : List G} (hv : Allowed S v) (hw : Allowed S w) :
    Allowed S (v ++ w) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hv x) (hw x)

lemma Allowed.rev {w : List G} (hw : Allowed S w) : Allowed S w.reverse :=
  fun x hx => hw x (List.mem_reverse.mp hx)

def invWord (w : List G) := w.reverse.map fun a => a⁻¹

lemma Allowed.inv {w : List G} (hw : Allowed S w) : Allowed S (invWord w) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  simpa only [inv_inv] using (hw.rev a ha).symm

@[simp] lemma prod_invWord (w : List G) : (invWord w).prod = w.prod⁻¹ := by
  simpa only [invWord, List.reverse_reverse, inv_inv] using
    (congrArg (fun a : G => a⁻¹) (List.prod_reverse_noncomm w.reverse)).symm

@[simp] lemma rev_invWord (w : List G) :
    (invWord w).reverse.prod = w.reverse.prod⁻¹ := by
  rw [invWord, List.map_reverse, List.reverse_reverse]
  simp only [List.prod_reverse_noncomm, inv_inv]

lemma exists_word (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, Allowed S w ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa [Allowed] using Or.inl (b := x⁻¹ ∈ S) hx, by simp⟩
  | one => exact ⟨[], by simp [Allowed], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨v ++ w, hv.cat hw, List.prod_append⟩
  | inv x _ hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨invWord w, hw.inv, prod_invWord _⟩

/-- Values of reversals of words evaluating to the identity.
Each value also equals the product of the palindrome w.reverse ++ w. -/
def reversedRelations (S : Set G) : Subgroup G where
  carrier := {g | ∃ w : List G, Allowed S w ∧ w.prod = 1 ∧ w.reverse.prod = g}
  one_mem' := ⟨[], by simp [Allowed], rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨u, hu, eu, ru⟩ ⟨v, hv, ev, rv⟩
    exact ⟨v ++ u, hv.cat hu, by simp [ev, eu], by simp [ru, rv]⟩
  inv_mem' := by
    rintro a ⟨u, hu, eu, ru⟩
    exact ⟨invWord u, hu.inv, by simp [eu], by simp [ru]⟩

/-- Proposition 3. Conjugate using a representative word for g. -/
theorem reversedRelations_normal (hS : Subgroup.closure S = ⊤) :
    (reversedRelations S).Normal := by
  constructor
  rintro a ⟨w, hw, ew, rw'⟩ g
  obtain ⟨u, hu, rfl⟩ := exists_word hS g
  refine ⟨invWord u.reverse ++ w ++ u.reverse, (hu.rev.inv.cat hw).cat hu.rev, ?_, ?_⟩
  · simp [ew]
  · simp [rw', mul_assoc]

lemma isPal_of_mem_reversedRelations {g : G} (hg : g ∈ reversedRelations S) : IsPal S g := by
  obtain ⟨v, hv, ev, rv⟩ := hg
  have hp : (v.reverse ++ v).Palindrome := by
    simpa using List.Palindrome.append_reverse v.reverse
  exact ⟨v.reverse ++ v, hv.rev.cat hv, hp, by simp [ev, rv]⟩

/-- Remark 1. Appending a relation preserves the represented element.
When the reverse of the relation is nontrivial, palindromicity is lost. -/
theorem append_relation {s r : List G} (hs : Allowed S s) (hp : s.Palindrome)
    (hr : Allowed S r) (he : r.prod = 1) :
    Allowed S (s ++ r) ∧ (s ++ r).prod = s.prod ∧
    (r.reverse.prod ≠ 1 → ¬ (s ++ r).Palindrome) := by
  refine ⟨hs.cat hr, by simp [he], ?_⟩
  intro hn h
  have eq := congrArg List.prod h.reverse_eq
  exact hn (by simpa [he, hp.reverse_eq] using eq)

/-- Lemma 2, the two cases for a relation x y w. Use the original
relation if possible. Otherwise replace the first two letters by c = xy. -/
theorem relation_cases {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hne : x * y ≠ y * x)
    {w : List G} (hw : Allowed S w) (he : x * y * w.prod = 1) :
    ∃ q : List G, Allowed (insert (x * y) S) q ∧ q.prod = 1 ∧ q.reverse.prod ≠ 1 := by
  have hw' : Allowed (insert (x * y) S) w := by
    intro a ha
    exact (hw a ha).imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)
  by_cases hr : w.reverse.prod * (y * x) = 1
  · refine ⟨x * y :: w, ?_, he, ?_⟩
    · simpa [Allowed] using hw'
    · simpa using (show w.reverse.prod * (x * y) ≠ 1 from
        fun e => hne (mul_left_cancel (e.trans hr.symm)))
  · refine ⟨x :: y :: w, ?_, by simpa [mul_assoc] using he, ?_⟩
    · simpa [Allowed, hx, hy] using hw'
    · simpa using hr

/-- Lemma 2 in the form used by Theorem 4. A representative of (xy)⁻¹
supplies a tail w even when no presentation has been fixed. -/
theorem reversed_relations_ne_bot_after_insert (X : Set G) (hX : Subgroup.closure X = ⊤)
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ x ∈ X, ∃ y ∈ X, reversedRelations (insert (x * y) X) ≠ ⊥ := by
  have hn : ∃ x ∈ X, ∃ y ∈ X, x * y ≠ y * x := by
    by_contra! h
    obtain ⟨a, b, hab⟩ := hne
    have hc := Subgroup.closure_le_centralizer_centralizer X
    rw [hX] at hc
    exact hab (Set.centralizer_centralizer_comm_of_comm (S := X)
      (fun {_} hx {_} hy _ => h _ hx _ hy) a (hc (Subgroup.mem_top a))
      b (hc (Subgroup.mem_top b)))
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  obtain ⟨w, hw, hprod⟩ := exists_word hX (x * y)⁻¹
  obtain ⟨q, hq, he, hr⟩ := relation_cases hx hy hxy hw (by rw [hprod, mul_inv_cancel])
  refine ⟨x, hx, y, hy, fun hb => ?_⟩
  have hm : q.reverse.prod ∈ reversedRelations (insert (x * y) X) := ⟨q, hq, he, rfl⟩
  rw [hb, Subgroup.mem_bot] at hm
  exact hr hm

lemma generates_insert {X : Set G} (hX : Subgroup.closure X = ⊤) (z : G) :
    Subgroup.closure (insert z X) = ⊤ :=
  top_unique (hX ▸ Subgroup.closure_mono (Set.subset_insert z X) :
    (⊤ : Subgroup G) ≤ Subgroup.closure (insert z X))

/-- Theorem 4. In fact one can adjoin the product of two original generators,
and the proof produces even palindromes. The set X need not be finite. -/
theorem all_palindromes_after_insert [IsSimpleGroup G] (X : Set G) (hX : Subgroup.closure X = ⊤)
    (hne : ∃ a b : G, a * b ≠ b * a) :
    ∃ x ∈ X, ∃ y ∈ X, ∀ g : G, ∃ w : List G,
      (∀ a ∈ w, a ∈ insert (x * y) X ∨ a⁻¹ ∈ insert (x * y) X) ∧
      w.Palindrome ∧ w.prod = g := by
  obtain ⟨x, hx, y, hy, hn⟩ := reversed_relations_ne_bot_after_insert X hX hne
  have ht := (reversedRelations_normal (generates_insert hX (x * y))).eq_bot_or_eq_top.resolve_left hn
  refine ⟨x, hx, y, hy, fun g => isPal_of_mem_reversedRelations ?_⟩
  rw [ht]
  exact Subgroup.mem_top g

end PalindromicWidth
