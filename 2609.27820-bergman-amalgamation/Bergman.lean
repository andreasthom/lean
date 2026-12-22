module
public import Bergman.Construction

/-! Andreas Thom, Bergman's amalgamation problem over the circle,
arXiv:2609.27820v2. The only external mathematical hypothesis is the
Grassmannian case of Catlin–D’Angelo, Theorem 1, p. 44 (1999).
It is assumed as a published result. Its proof lies outside this project. -/
@[expose] public noncomputable section
namespace Bergman
universe u v

variable (hSquares : ∀ m : ℕ, 0 < m → Grassmannian.eventualHermitianSquares m)

include hSquares

/-- Propositions C and A and Theorem B. -/
theorem paper_certificate :
    (∀ m : ℕ, 0 < m → PropositionC m) ∧ PropositionA.{u,v} ∧ TheoremB.{u} := by
  have c (m : ℕ) (hm : 0 < m) : PropositionC m :=
    propositionC (hSquares m hm)
  have a : PropositionA.{u,v} := propositionA c
  exact ⟨c, a, theoremB a.1⟩

/-- Theorem B on its own, for auditing its proof dependencies. -/
theorem amalgamation : TheoremB.{u} :=
  theoremB (circleA.{u,0} (fun m hm => propositionC (hSquares m hm)))

end Bergman
