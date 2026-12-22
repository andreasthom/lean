module

public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section
noncomputable section
open TauCeti Set Filter
namespace SpanningForest
open scoped Classical

/-- A finite star at each vertex, with a common degree. -/
structure Regular (G : SerreGraph) (d : ℕ) where
  star : G.V → Finset G.E
  mem : ∀ x e, e ∈ star x ↔ G.src e = x
  card : ∀ x, (star x).card = d

variable {G : SerreGraph} {d : ℕ}

namespace Regular

variable (D : Regular G d)

@[expose] def paths (x y : G.V) : ℕ → Finset (List G.E)
  | 0 => if x = y then {[]} else ∅
  | n+1 => (D.star x).biUnion fun e =>
    (paths (G.tgt e) y n).image (List.cons e)

theorem mem_paths {x y : G.V} {n : ℕ} {l : List G.E} :
    l ∈ D.paths x y n ↔ l.length = n ∧ x :: l.map G.tgt = l.map G.src ++ [y] := by
  induction n generalizing x l with
  | zero =>
    by_cases h : x = y <;> cases l <;> simp [paths, h]
  | succ n ih =>
    cases l with
    | nil => simp [paths]
    | cons e l =>
      simp [paths, D.mem, ih, eq_comm (a := x), and_assoc, and_comm]

theorem path_card (x y : G.V) (n : ℕ) : (D.paths x y n).card ≤ d ^ n := by
  induction n generalizing x with
  | zero => by_cases h : x = y <;> simp [paths, h]
  | succ n ih =>
    rw [paths]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun e _ => Finset.card_image_le.trans (ih (G.tgt e)))).trans ?_)
    simp [D.card, pow_succ']

theorem append_card (x y z : G.V) (n m : ℕ) :
    (D.paths x y n).card * (D.paths y z m).card ≤ (D.paths x z (n+m)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => p.1 ++ p.2)
  · rintro ⟨l,r⟩ h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp h
    obtain ⟨hn, a⟩ := D.mem_paths.mp hl
    obtain ⟨hm, b⟩ := D.mem_paths.mp hr
    apply D.mem_paths.mpr
    refine ⟨by simp [hn,hm], ?_⟩
    rw [List.map_append, ← List.cons_append, a, List.append_assoc, List.singleton_append,
      b, List.map_append, List.append_assoc]
  · rintro ⟨l,r⟩ h ⟨l',r'⟩ h' he
    have hl := (D.mem_paths.mp (Finset.mem_product.mp h).1).1
    have hl' := (D.mem_paths.mp (Finset.mem_product.mp h').1).1
    exact Prod.ext (List.append_inj he (hl.trans hl'.symm)).1
      (List.append_inj he (hl.trans hl'.symm)).2

theorem rev_card (x y : G.V) (n : ℕ) :
    (D.paths x y n).card ≤ (D.paths y x n).card := by
  apply Finset.card_le_card_of_injOn (fun l => l.reverse.map G.rev)
  · intro l hl
    obtain ⟨hn, hw⟩ := D.mem_paths.mp hl
    refine D.mem_paths.mpr ⟨by simp [hn], ?_⟩
    obtain ⟨p,hp⟩ := G.exists_path_darts_eq l hw
    simpa [hp] using SerreGraph.Path.cons_map_tgt_darts G p.reverse
  · intro l _ r _ he
    exact List.reverse_injective (List.map_injective_iff.mpr G.rev_injective he)

/-- Unnormalized return growth, equal to λd when d is positive. -/
@[expose] def growth (x : G.V) : ℝ :=
  limsup (fun n : ℕ => ((D.paths x x n).card : ℝ) ^ (n : ℝ)⁻¹) atTop

@[expose] def radius (x : G.V) : ℝ := D.growth x / d

theorem powers (x : G.V) (n k : ℕ) :
    (D.paths x x n).card ^ k ≤ (D.paths x x (n*k)).card := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (D.append_card x x x _ _)

theorem growth_bdd (x : G.V) : IsBoundedUnder (· ≤ ·) atTop
    (fun n : ℕ => ((D.paths x x n).card : ℝ) ^ (n : ℝ)⁻¹) := by
  apply isBoundedUnder_of_eventually_le (a := (d : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast D.path_card x x n

theorem growth_nonneg (x : G.V) : 0 ≤ D.growth x :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => by positivity) (D.growth_bdd x)

/-- Concatenation along arbitrarily long multiples avoids any aperiodicity assumption. -/
theorem return_le (x : G.V) (n : ℕ) :
    ((D.paths x x n).card : ℝ) ≤ D.growth x ^ n := by
  by_cases hn : n = 0
  · simp [hn, paths]
  have h : ((D.paths x x n).card : ℝ) ^ (n : ℝ)⁻¹ ≤ D.growth x := by
    refine le_limsup_of_frequently_le (frequently_atTop.mpr ?_) (D.growth_bdd x)
    intro k
    refine ⟨n*(k+1), by nlinarith [Nat.one_le_iff_ne_zero.mpr hn], ?_⟩
    rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast, pow_mul, Real.rpow_inv_natCast_pow (by positivity) hn]
    exact_mod_cast D.powers x n (k+1)
  rwa [Real.rpow_inv_le_iff_of_pos (by positivity) (D.growth_nonneg x) (by positivity),
    Real.rpow_natCast] at h

/-- Equation (1) by counting a pair of walks followed in opposite directions. -/
theorem paths_le (x y : G.V) (n : ℕ) :
    ((D.paths x y n).card : ℝ) ≤ D.growth x ^ n := by
  have h := (Nat.mul_le_mul_left _ (D.rev_card x y n)).trans (D.append_card x y x n n)
  have hc : ((D.paths x y n).card : ℝ) * (D.paths x y n).card ≤
      ((D.paths x x (n+n)).card : ℝ) := by exact_mod_cast h
  have h' := hc.trans (D.return_le x (n+n))
  rw [pow_add] at h'
  nlinarith [pow_nonneg (D.growth_nonneg x) n]

theorem single (e : G.E) : [e] ∈ D.paths (G.src e) (G.tgt e) 1 :=
  D.mem_paths.mpr (by simp)

theorem one_le (e : G.E) : 1 ≤ D.growth (G.src e) := by
  have h := D.paths_le (G.src e) (G.tgt e) 1
  rw [pow_one] at h
  exact le_trans (by exact_mod_cast Finset.card_pos.mpr ⟨[e], D.single e⟩ :
    (1:ℝ) ≤ (D.paths (G.src e) (G.tgt e) 1).card) h

end Regular
end SpanningForest
