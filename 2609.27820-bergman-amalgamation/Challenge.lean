module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bergman's amalgamation problem over the circle

The claim is the implication in Andreas Thom, arXiv:2609.27820v2,
Propositions C and A and Theorem B. The only external literature hypothesis
is the Grassmannian case of Catlin and D’Angelo (1999), Theorem 1, p. 44,
doi:10.4310/MRL.1999.v6.n1.a4. This project assumes that result explicitly.
It does not formalize its proof.

For q a product of binomials 1 + X^k including a factor with k = 1, all
sufficiently high powers of the torus polynomial have nonnegative integral
Schur coefficients and yield polynomial unitary characters. For the circle,
SU(2) and SO(3), any two compact Hausdorff groups containing the same base
embed in a compact Hausdorff group with their specified copies identified.
For compact Lie groups a finite-dimensional unitary group suffices.
No further constraint is placed on the intersection of the images.

The independent statement below reproduces the definitions used by the
proof so that its only imports are from Mathlib.
-/

@[expose] public noncomputable section
namespace CatlinDAngelo.Grassmannian
open Matrix InnerProductSpace Laplacian
open scoped Matrix

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

variable {m : ℕ}

/-- The two blocks of an m by 2m matrix. Rank is imposed separately. -/
structure Frame (m : ℕ) where
  A : Mat m
  B : Mat m

def graphFrame (Z : Mat m) : Frame m := ⟨1,Z⟩
def changeFrame (E : Mat m) (V : Frame m) : Frame m := ⟨E * V.A, E * V.B⟩
def rows (V : Frame m) := Matrix.fromCols V.A V.B

def Normalized (V : Frame m) := V.A * V.Aᴴ + V.B * V.Bᴴ = 1
def FullFrame (V : Frame m) :=
  ∃ E : Mat m, E.det ≠ 0 ∧ Normalized (changeFrame E V)

def SamePlane (V W : Frame m) : Prop :=
  ∃ E F : Mat m, E.det ≠ 0 ∧ F.det ≠ 0 ∧ E * rows V = F * rows W

/-- An increasing selection of m columns indexes a maximal minor. -/
abbrev Minor (m : ℕ) := ↥(Set.powersetCard (Fin (m+m)) m)

def wide (V : Frame m) := (rows V).submatrix id finSumFinEquiv.symm

def minor (V : Frame m) (t : Minor m) :=
  ((wide V).submatrix id (Set.powersetCard.ofFinEmbEquiv.symm t)).det

abbrev Kernel (m : ℕ) := Frame m → Frame m → ℂ

/-- Products of d diagonal sesquilinear forms in the maximal minors.
Hermitian symmetry is a separate hypothesis on the product. -/
inductive Biform : ℕ → Kernel m → Prop
  | one : Biform 0 (fun _ _ => 1)
  | linear (a : Minor m → ℂ) : Biform 1 (fun V W =>
      ∑ t, a t * minor V t * star (minor W t))
  | mul {k l : ℕ} {K L : Kernel m} (h : Biform k K) (g : Biform l L) :
      Biform (k + l) (fun V W => K V W * L V W)

def shift (V W : Frame m) (t : ℂ) : Frame m := ⟨V.A + t • W.A, V.B + t • W.B⟩

def potential (K : Kernel m) (V W : Frame m) (z : ℂ) :=
  Real.log (K (shift V W z) (shift V W z)).re

/-- The real Laplacian along a complex line, four times the Levi form. -/
def curvature (K : Kernel m) (V W : Frame m) := Δ (potential K V W) 0

/-- Strict positivity in every nonzero horizontal direction at a normalized frame. -/
def PositiveCurvature (K : Kernel m) : Prop :=
  ∀ (V W : Frame m), Normalized V → rows W * (rows V)ᴴ = 0 → rows W ≠ 0 →
    0 < curvature K V W

/-- A finite Hermitian square decomposition on the specified domain. -/
def Squares {X : Type} (K : X → X → ℂ) : Prop :=
  ∃ r : ℕ, ∃ a : X → Fin r → ℂ, ∀ x y, K x y = ∑ l, a x l * star (a y l)

/-- For a Hermitian algebraic kernel with the Plücker transformation law,
positive diagonal, strict Cauchy–Schwarz on distinct planes and positive
curvature, all sufficiently high powers are sums of Hermitian squares on
the graph chart. The threshold may depend on the degree and the kernel. -/
def eventualHermitianSquares (m : ℕ) : Prop :=
  ∀ (d : ℕ) (K : Kernel m), Biform d K →
    (∀ V W, star (K V W) = K W V) →
    (∀ (E F : Mat m) V W, K (changeFrame E V) (changeFrame F W) =
      (E.det * star F.det)^d * K V W) →
    (∀ V, FullFrame V → 0 < (K V V).re) →
    (∀ V W, FullFrame V → FullFrame W → ¬ SamePlane V W →
      ‖K V W‖^2 < (K V V).re * (K W W).re) →
    PositiveCurvature K →
    ∃ N : ℕ, ∀ n ≥ N, Squares (fun z w : Mat m => K (graphFrame z) (graphFrame w) ^ n)

end CatlinDAngelo.Grassmannian
end

@[expose] public noncomputable section
namespace Bergman
open Matrix Polynomial Function Topology
open scoped Matrix Manifold ContDiff

universe u v
variable {m s : ℕ}

/-- Complex square matrices of size m. -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- The unitary group of degree m with its matrix topology. -/
abbrev U (m : ℕ) := ↥(Matrix.unitaryGroup (Fin m) ℂ)

/-- The complex special unitary group of degree two. -/
abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- The real special orthogonal group of degree three. -/
abbrev SO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- Trace of the unitary matrix. -/
def tr {m : ℕ} (u : U m) := u.val.trace

/-- Product of the binomials with the listed natural exponents. -/
def binomials (k : Fin s → ℕ) : ℤ[X] := ∏ j, (1 + X ^ k j)

/-- Determinant of the integer polynomial evaluated at the unitary matrix. -/
def detEval (p : ℤ[X]) (u : U m) := (aeval u.val p).det

/-- The staircase exponents m−1, …, 0. -/
def delta (m : ℕ) (i : Fin m) : ℕ := m - 1 - i.val

/-- Alternating determinant with the specified column exponents. -/
def alternant (e : Fin m → ℕ) (x : Fin m → ℂ) : ℂ :=
  (Matrix.of fun i j => x i ^ e j).det

/-- Nonnegative integral Schur expansion of the product over the m variables.
Multiplication by the Vandermonde determinant clears the denominator.
The strictly decreasing exponent lists are partitions plus the staircase. -/
def SchurPositive (m : ℕ) (p : ℤ[X]) : Prop :=
  ∃ (l : ℕ) (e : Fin l → Fin m → ℕ) (c : Fin l → ℕ), (∀ i, StrictAnti (e i)) ∧
    ∀ x : Fin m → ℂ, (∏ j, aeval (x j) p) * alternant (delta m) x =
      ∑ i, (c i : ℂ) * alternant (e i) x

/-- All matrix entries are complex polynomials in the entries of the input. -/
def PolynomialRep {d : ℕ} (ρ : U m →ₜ* U d) : Prop :=
  ∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) ℂ, ∀ u,
    (ρ u).val i j = MvPolynomial.aeval (fun a => u.val a.1 a.2) p

/-- The determinant function is the trace of a polynomial unitary representation. -/
def PolynomialCharacter (m : ℕ) (p : ℤ[X]) : Prop :=
  ∃ d : ℕ, ∃ ρ : U m →ₜ* U d, PolynomialRep ρ ∧ ∀ u, tr (ρ u) = detEval p u

/-- Eventual Schur positivity and polynomial character realization in rank m. -/
def PropositionC (m : ℕ) : Prop :=
  ∀ {s : ℕ} (k : Fin s → ℕ), (∃ j, k j = 1) →
    ∃ N : ℕ, ∀ n ≥ N, SchurPositive m (binomials k ^ n) ∧
      PolynomialCharacter m (binomials k ^ n)

section
variable {G : Type} [Group G] [TopologicalSpace G]
  {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
  (i : G →ₜ* A) (j : G →ₜ* B)

/-- Faithful continuous unitary representations agreeing on G. -/
def UnitaryAmalgam : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (π : A →ₜ* U d) (τ : B →ₜ* U d),
    Injective π ∧ Injective τ ∧ ∀ g, π (i g) = τ (j g)

/-- Closed continuous embeddings into a compact Hausdorff group agreeing on G. -/
def CompactAmalgam : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (π : A →ₜ* K) (τ : B →ₜ* K),
    IsClosedEmbedding π ∧ IsClosedEmbedding τ ∧ ∀ g, π (i g) = τ (j g)

end

/-- Every pair of embeddings of G in compact Hausdorff real Lie groups
admits a common finite-dimensional unitary target. -/
def LieBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace F B] [LieGroup 𝓘(ℝ,E) ∞ A] [LieGroup 𝓘(ℝ,F) ∞ B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (i : G →ₜ* A) (j : G →ₜ* B), Function.Injective i → Function.Injective j → UnitaryAmalgam i j

/-- Every pair of embeddings of G in compact Hausdorff groups
admits a compact Hausdorff amalgam. -/
def AmalgamationBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] (i : G →ₜ* A) (j : G →ₜ* B),
    Injective i → Injective j → CompactAmalgam i j

/-- Unitary amalgamation for compact Lie groups over the three bases. -/
def PropositionA : Prop :=
  LieBase.{u,v} Circle ∧ LieBase.{u,v} SU2 ∧ LieBase.{u,v} SO3

/-- Compact amalgamation over the three bases. -/
def TheoremB : Prop :=
  AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3

/-- Propositions C and A and Theorem B of arXiv:2609.27820v2, conditional
on the Grassmannian case of the Catlin–D’Angelo theorem in every positive rank. -/
theorem conditional_amalgamation
    (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo.Grassmannian.eventualHermitianSquares m) :
    (∀ m : ℕ, 0 < m → PropositionC m) ∧ PropositionA.{u,v} ∧ TheoremB.{u} :=
  by sorry

end Bergman
