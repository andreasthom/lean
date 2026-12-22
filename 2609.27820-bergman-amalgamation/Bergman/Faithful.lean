module
public import Bergman.PropositionC
public import Bergman.Characters

/-! §3. Apply Proposition C to q_c, then twist by the determinant. -/
@[expose] public noncomputable section
namespace Bergman
open Function
variable {s : ℕ}

def twiceAbs (c : Fin s → ℤ) := Fin.append (absWeights c) (absWeights c)

lemma qc (c : Fin s → ℤ) : binomials (twiceAbs c) = (binomials (absWeights c)) ^ 2 := by
  rw [binomials, Fin.prod_univ_add]
  simp only [twiceAbs, binomials, pow_two, Fin.append_left, Fin.append_right]

/-- Proposition 3.1. The factor list for q_c repeats each absolute weight twice. -/
theorem faithful_characters (pos : ∀ m : ℕ, 0 < m → PropositionC m) (m : ℕ) (hm : 0 < m)
    (c : Fin s → ℤ) (hc : ∃ j, c j = 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ Φ : U m →ₜ* U (dimension m s n),
      Injective Φ ∧ ∀ u, tr (Φ u) = H c n u := by
  obtain ⟨j,hj⟩ := hc
  obtain ⟨N,hN⟩ := pos m hm (twiceAbs c)
    ⟨Fin.castAdd s j,by simp [twiceAbs, absWeights, hj]⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨_,ρ,_,hρ⟩ := (hN n (by omega)).2
  apply realize_H c ⟨j,hj⟩ (by omega) ρ
  intro u
  rw [hρ, qc, ← pow_mul, det_binomials]

end Bergman
