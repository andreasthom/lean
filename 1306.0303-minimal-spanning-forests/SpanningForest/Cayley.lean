module

public import SpanningForest.Degree
public import TauCeti.GroupTheory.Amenable.Discrete
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic

@[expose] public section
noncomputable section
open TauCeti Set Filter
namespace SpanningForest
open scoped Classical


variable {Γ : Type} [Group Γ]

/-- Symmetric generating multiset. The fixed-point-free indexing also pairs
copies of the identity, as required for the reversal of a loop. -/
structure Alphabet (Γ : Type) [Group Γ] where
  I : Type
  finite : Fintype I
  inhabited : Nonempty I
  val : I → Γ
  flip : I → I
  inv : ∀ i, val (flip i) = (val i)⁻¹
  twice : Function.Involutive flip
  free : ∀ i, flip i ≠ i
  generates : Subgroup.closure (range val) = ⊤

attribute [instance] Alphabet.finite Alphabet.inhabited

theorem Regular.step {G : SerreGraph} {d : ℕ} (D : Regular G d) (x y : G.V) (n : ℕ) :
    (D.paths x y (n+1)).card =
    ∑ e ∈ D.star x, (D.paths (G.tgt e) y n).card := by
  rw [Regular.paths, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro e _
    exact Finset.card_image_of_injective _ List.cons_injective
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro l hl hr
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hr
    exact hab (List.cons.inj he).1.symm

namespace Alphabet

variable (S : Alphabet Γ)

abbrev graph : SerreGraph where
  V := Γ
  E := Γ × S.I
  src := Prod.fst
  rev e := (S.val e.2 * e.1, S.flip e.2)
  rev_rev e := by simp [S.inv, S.twice e.2]
  rev_ne e h := S.free e.2 (congrArg Prod.snd h)

def data : Regular S.graph (Fintype.card S.I) where
  star x := Finset.univ.image (fun i : S.I => (x,i))
  mem x e := by
    change (e : Γ × S.I) ∈ Finset.univ.image (fun i : S.I => (x,i)) ↔ e.1 = x
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact congrArg Prod.fst hi.symm
    · intro h
      exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩
  card x := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

def rho : ℝ := S.data.radius (1 : Γ)
def degree : ℝ := S.data.expected (1 : Γ)

theorem rho_pos : 0 < S.rho := by
  obtain ⟨i⟩ := S.inhabited
  have h : 1 ≤ S.data.growth (1 : Γ) := S.data.one_le ((1:Γ),i)
  exact div_pos (by linarith : 0 < S.data.growth (1 : Γ)) (by positivity)

theorem step (x y : Γ) (n : ℕ) :
    (S.data.paths x y (n+1)).card =
    ∑ i : S.I, (S.data.paths (S.val i * x) y n).card := by
  rw [S.data.step]
  change ∑ e ∈ (Finset.univ.image (fun i : S.I => (x,i))),
      (S.data.paths (S.graph.tgt e) y n).card = _
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  rfl

/-- Triples suffice to iterate the word-power argument. Odd powers preserve
generation even in the presence of a quotient of order two. -/
abbrev cube : Alphabet Γ where
  I := S.I × S.I × S.I
  finite := inferInstance
  inhabited := inferInstance
  val t := S.val t.2.2 * (S.val t.2.1 * S.val t.1)
  flip t := (S.flip t.2.2, S.flip t.2.1, S.flip t.1)
  inv t := by simp [S.inv, mul_assoc]
  twice t := by simp [S.twice _]
  free t h := S.free t.2.1 (congrArg (fun z : S.I × S.I × S.I => z.2.1) h)
  generates := by
    apply top_unique
    rw [← S.generates]
    apply Subgroup.closure_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨(i,S.flip i,i), by simp [S.inv]⟩

theorem cube_count (x y : Γ) (n : ℕ) :
    (S.cube.data.paths x y n).card = (S.data.paths x y (3*n)).card := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = y <;> simp [Regular.paths, h]
  | succ n ih =>
    rw [S.cube.step, Nat.mul_succ, S.step _ _ (3*n+2)]
    simp only [ih, S.step]
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_prod_type, mul_assoc]

theorem growth_le {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ n : ℕ, ((S.data.paths (1:Γ) (1:Γ) n).card : ℝ) ≤ R^n) :
    S.data.growth (1:Γ) ≤ R := by
  unfold Regular.growth
  apply limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
    (a := 0) (Frequently.of_forall fun _ => by positivity))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) hR (by positivity), Real.rpow_natCast]
  exact h n

theorem rho_cube : S.cube.rho = S.rho ^ 3 := by
  have h := S.data.growth_nonneg (1:Γ)
  have hc : S.cube.data.growth (1:Γ) = S.data.growth (1:Γ) ^ 3 := by
    apply le_antisymm
    · apply S.cube.growth_le (by positivity)
      intro n
      rw [S.cube_count, ← pow_mul]
      exact S.data.return_le _ _
    · have hp := S.cube.data.growth_nonneg (1:Γ)
      have hl : S.data.growth (1:Γ) ≤ (S.cube.data.growth (1:Γ)) ^ (↑(3:ℕ) : ℝ)⁻¹ := by
        apply S.growth_le (by positivity)
        intro n
        apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
        rw [← pow_mul, mul_comm n, pow_mul, Real.rpow_inv_natCast_pow hp (by decide)]
        have hh := S.cube.data.return_le (1:Γ) n
        rw [S.cube_count, mul_comm 3 n] at hh
        exact le_trans (by exact_mod_cast S.data.powers (1:Γ) n 3) hh
      rw [Real.le_rpow_inv_iff_of_pos h hp (by norm_num), Real.rpow_natCast] at hl
      exact hl
  have he : Fintype.card S.cube.I = (Fintype.card S.I)^3 := by
    simp [cube, Fintype.card_prod]; ring
  unfold rho Regular.radius
  rw [hc, he, Nat.cast_pow, div_pow]

theorem exists_alphabet (Γ : Type) [Group Γ] [Group.FG Γ] : Nonempty (Alphabet Γ) := by
  obtain ⟨_,s,_,hs⟩ := Group.fg_iff'.mp (inferInstance : Group.FG Γ)
  let t := insert (1:Γ) s
  have : Nonempty ↥t := ⟨⟨1,Finset.mem_insert_self _ _⟩⟩
  refine ⟨⟨↥t × Bool, inferInstance, inferInstance,
    fun i => if i.2 then i.1.val else i.1.val⁻¹,
    fun i => (i.1,!i.2), ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨i,_|_⟩ <;> simp
  · rintro ⟨i,b⟩; simp
  · rintro ⟨i,b⟩; simp
  · apply top_unique
    rw [← hs]
    apply Subgroup.closure_mono
    intro x hx
    exact ⟨(⟨x,Finset.mem_insert_of_mem hx⟩,true),rfl⟩

end Alphabet

end SpanningForest
