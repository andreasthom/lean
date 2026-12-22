module

public import SpanningForest.Width
public import TauCeti.GroupTheory.FreeGroup.ConjugateBasis
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]

section

variable {V K : Type} [Group K] {H : SimpleGraph V}

def word (w : V → V → K) {x y : V} (p : H.Walk x y) : K :=
  (p.darts.reverse.map fun e => w e.fst e.snd).prod

theorem word_concat (w : V → V → K) {x y z : V} (p : H.Walk x y) (h : H.Adj y z) :
    word w (p.concat h) = w y z * word w p := by
  simp [word, Walk.darts_concat, List.concat_eq_append]

/-- A word read along a forest path is determined by its endpoints.
Choose a root in each component and read along the unique simple path. -/
theorem read_words (hf : H.IsAcyclic) (w : V → V → K)
    (hw : ∀ x y, w y x = (w x y)⁻¹) :
    ∃ f : V → K, ∀ x y, H.Adj x y → f y = w x y * f x := by
  let root (x : V) := (H.connectedComponentMk x).nonempty_supp.choose
  have hr (x : V) : H.Reachable (root x) x :=
    ConnectedComponent.exact (H.connectedComponentMk x).nonempty_supp.choose_spec
  choose p hp using fun x => (hr x).exists_isPath
  refine ⟨fun x => word w (p x), fun x y h => ?_⟩
  have he : root x = root y := congrArg (fun c : H.ConnectedComponent =>
    c.nonempty_supp.choose) (ConnectedComponent.connectedComponentMk_eq_of_adj h)
  suffices hh : ∀ (u v : V) (q : H.Walk u x) (r : H.Walk v y), u = v →
      q.IsPath → r.IsPath → word w r = w x y * word w q from hh _ _ _ _ he (hp x) (hp y)
  rintro u _ q r rfl hq hr
  by_cases hx : x ∈ r.support
  · rw [hf.path_concat hq hr h hx, word_concat]
  · have hy := hf.mem_support_of_ne_mem_support_of_adj_of_isPath hq hr h hx
    rw [hf.path_concat hr hq h.symm hy, word_concat, hw x y, mul_inv_cancel_left]

end

open FreeGroup

abbrev A := FreeGroup.of true
abbrev B := FreeGroup.of false

/-- The basis used in Lemma 5. -/
def basis : FreeGroup ℕ →* FreeGroup Bool :=
  FreeGroup.lift fun i : ℕ => A^(i+1) * B * (A^(i+1))⁻¹

theorem basis_injective : Function.Injective basis := by
  simpa only [basis, A, B, zpow_natCast] using
    (FreeGroup.injective_lift_conj_zpow_iff_of_ne (show false ≠ true by decide)
      (k := fun i : ℕ => ((i+1:ℕ) : ℤ))).mpr (by intro i j h; dsimp at h; omega)

def erase (i : ℕ) : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun j => if i = j then 1 else FreeGroup.of j

/-- Words in the other basis letters cannot be the distinguished generator. -/
theorem no_word (i : ℕ) {w : FreeGroup ℕ} (hw : erase i w = w)
    (he : basis w = basis (FreeGroup.of i)) : False := by
  have h := basis_injective he
  rw [h] at hw
  simp [erase, FreeGroup.one_ne_of] at hw

variable {a b : Γ} {H : SimpleGraph Γ}

/-- Read a along the lines. Read b only on the chosen original b-edge,
forgetting all other b-edges. This also handles b of order two. -/
def letter (a r t x y : Γ) : FreeGroup Bool :=
  if y = a*x then A else if x = a*y then A⁻¹ else
  if x = r ∧ y = t then B else if x = t ∧ y = r then B⁻¹ else 1

theorem letters_reverse (ha : orderOf a = 0) {r t : Γ} (hne : r ≠ t) (x y : Γ) :
    letter a r t y x = (letter a r t x y)⁻¹ := by
  have hn : y = a*x → x ≠ a*y := by
    rintro rfl he
    have hh : a^2 = 1 := mul_right_cancel (show a^2*x = 1*x by
      rw [pow_two,mul_assoc,one_mul]; exact he.symm)
    have := orderOf_dvd_of_pow_eq_one hh
    simp [ha] at this
  unfold letter
  split_ifs <;> first | simp | grind
  all_goals grind

theorem read_shift (ha : orderOf a = 0) (hl : Lines a ha ≤ H)
    {r t : Γ} {f : Γ → FreeGroup Bool}
    (hf : ∀ x y, H.Adj x y → f y = letter a r t x y * f x)
    (x : Γ) (i : ℕ) : f (a^i*x) = A^i * f x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, hf _ _ (hl (Or.inl rfl)), ih, pow_succ', mul_assoc]
    simp [letter]

theorem read_back (ha : orderOf a = 0) (hl : Lines a ha ≤ H)
    {r t : Γ} {f : Γ → FreeGroup Bool}
    (hf : ∀ x y, H.Adj x y → f y = letter a r t x y * f x)
    {x y : Γ} {i : ℕ} (he : H.Adj (back a i x) (back a i y)) :
    f y = A^(i+1) * letter a r t (back a i x) (back a i y) * (A^(i+1))⁻¹ * f x := by
  have h (z : Γ) : f z = A^(i+1) * f (back a i z) := by
    simpa [back] using read_shift ha hl hf (back a i z) (i+1)
  rw [h y, h x, hf _ _ he]
  group

theorem off_line (hb : b ≠ a) (hi : b ≠ a⁻¹) {x y : Γ}
    (he : y = b*x ∨ x = b*y) : y ≠ a*x ∧ x ≠ a*y := by
  have h (u : Γ) : u ≠ a * (b*u) := by
    intro hu
    have eq : a*b = 1 := mul_right_cancel (show a*b*u = 1*u by rwa [mul_assoc,one_mul,eq_comm])
    exact hi (eq_inv_of_mul_eq_one_right eq)
  rcases he with rfl|rfl
  · exact ⟨fun he => hb (mul_right_cancel he),h x⟩
  · exact ⟨h y,fun he => hb (mul_right_cancel he)⟩

end SpanningForest.Relative
