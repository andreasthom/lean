module

public import Bergman

/-! Proof of the conditional statement for arXiv:2609.27820v2. -/
public section
namespace Bergman
universe u v

/-- Conditional compact amalgamation for the three bases, including the
finite-dimensional Lie case, under the stated frame hypothesis. -/
theorem conditional_amalgamation (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    (LieBase.{u,v} Circle ∧ LieBase.{u,v} SU2 ∧ LieBase.{u,v} SO3) ∧
    (AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3) :=
  paper_certificate cd

end Bergman
