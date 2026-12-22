module

public import Bergman

/-! The only external literature hypothesis is Catlin–D’Angelo (1999),
Theorem 1, p. 44, in the Grassmannian specialization of §2.1. -/
public section
namespace Bergman
universe u v

/-- Propositions C and A and Theorem B of arXiv:2609.27820v2, conditional
on the Grassmannian case of the Catlin–D’Angelo theorem in every positive rank. -/
theorem conditional_amalgamation
    (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo.Grassmannian.eventualHermitianSquares m) :
    (∀ m : ℕ, 0 < m → PropositionC m) ∧ PropositionA.{u,v} ∧ TheoremB.{u} :=
  paper_certificate cd

end Bergman
