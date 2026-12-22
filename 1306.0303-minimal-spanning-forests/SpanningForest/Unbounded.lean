module

public import SpanningForest.Cayley
import Mathlib.Tactic

@[expose] public section
noncomputable section
open TauCeti Set Filter
namespace SpanningForest
open scoped Classical

variable {Γ : Type} [Group Γ]

theorem unbounded_of_gap (S : Alphabet Γ) (hs : S.rho < 1) (n : ℕ) :
    ∃ T : Alphabet Γ, (n : ℝ) < T.degree := by
  have hp := S.rho_pos
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1 / (4 * n + 1) by positivity) hs
  have h : ∀ i : ℕ, ∃ T : Alphabet Γ, T.rho = S.rho ^ (3 ^ i : ℕ) := by
    intro i
    induction i with
    | zero => exact ⟨S, by simp⟩
    | succ i ih =>
      obtain ⟨T,hT⟩ := ih
      exact ⟨T.cube, by rw [T.rho_cube, hT, pow_succ (3:ℕ) i, pow_mul]⟩
  obtain ⟨T,hT⟩ := h k
  have hk' : T.rho < 1 / (4 * n + 1) := by
    rw [hT]
    apply lt_of_le_of_lt _ hk
    apply pow_le_pow_of_le_one hp.le hs.le
    exact (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
  refine ⟨T, lt_of_lt_of_le ?_ (T.data.degree_bounds (1:Γ)).1⟩
  have ht := T.rho_pos
  change (n:ℝ) < 1 / (4 * T.rho) - 1 / 4
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at hk'
  linarith

variable (Γ) [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ]

/-- The nonamenable direction of Kesten's spectral criterion for the
symmetric finitely supported walks used here, with the discrete topology. -/
def SpectralGap : Prop :=
  DiscreteTopology Γ → ¬ TauCeti.Amenable Γ → ∀ S : Alphabet Γ, S.rho < 1

variable [Group.FG Γ]
/-- Corollary 2. -/
theorem unbounded_degree (gap : SpectralGap Γ) (hna : ¬ TauCeti.Amenable Γ) :
    (∀ n : ℕ, ∃ S : Alphabet Γ, (n:ℝ) ≤ S.degree) ∧
    ∃ S T : Alphabet Γ, S.degree ≠ T.degree := by
  obtain ⟨S⟩ := Alphabet.exists_alphabet Γ
  have h := unbounded_of_gap S (gap inferInstance hna S)
  constructor
  · intro n
    obtain ⟨T,ht⟩ := h n
    exact ⟨T,ht.le⟩
  · obtain ⟨T,ht⟩ := h (Fintype.card S.I)
    exact ⟨S,T,((S.data.degree_bounds (1:Γ)).2.trans_lt ht).ne⟩

end SpanningForest
