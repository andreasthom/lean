module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Compact amalgamation over the circle, SU(2) and SO(3)

Conditional version of Proposition A and Theorem B of Andreas Thom,
*Bergman's amalgamation problem over the circle*, arXiv:2609.27820v2.

If the frame implication below holds in each positive rank, any two compact
Hausdorff groups containing the same one of the three base groups embed
into a compact Hausdorff group with their specified copies identified.
For compact Lie groups a finite-dimensional unitary group suffices.
No further constraint is placed on the intersection of the images.

The analytic hypothesis isolates the passage from positivity, strict
Cauchy–Schwarz and a quantitative separation estimate to Hermitian squares
on the graph chart. The application of the complex-geometric theorem in
Section 2 of the paper is external to this conditional formalization.
-/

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

/-- Two blocks of an m by 2m matrix, possibly rank deficient. -/
structure Frame (m : ℕ) where
  A : Mat m
  B : Mat m

/-- The horizontal concatenation of the blocks. -/
def rows (V : Frame m) := Matrix.fromCols V.A V.B

/-- The graph chart with first block the identity. -/
def graphFrame (Z : Mat m) : Frame m := ⟨1,Z⟩

/-- Left multiplication of the rows by E. -/
def changeFrame (E : Mat m) (V : Frame m) : Frame m := ⟨E * V.A, E * V.B⟩

/-- The rows are orthonormal. -/
def Normalized (V : Frame m) := V.A * V.Aᴴ + V.B * V.Bᴴ = 1

/-- The rows can be orthonormalized by an invertible change of basis. -/
def FullFrame (V : Frame m) :=
  ∃ E : Mat m, E.det ≠ 0 ∧ Normalized (changeFrame E V)

/-- The two row matrices agree after invertible changes of basis. -/
def SamePlane (V W : Frame m) : Prop :=
  ∃ E F : Mat m, E.det ≠ 0 ∧ F.det ≠ 0 ∧ E * rows V = F * rows W

/-- Roots of the binomial with multiplicities. -/
def factors (k : ℕ) := (X ^ k + C (1 : ℂ)).roots

/-- The determinant product associated to the binomial of exponent k.
The zero exponent contributes the constant 2 to the power m. -/
def pencil (k : ℕ) (P Q : Mat m) : ℂ :=
  if k = 0 then ((1 : Mat m) + 1).det
  else ((factors k).map fun r => (Q - r • P).det).prod

/-- The binomial kernel evaluated on two row matrices. -/
def frameKernel (k : ℕ) (V W : Frame m) :=
  pencil k (V.A * W.Aᴴ) (V.B * W.Bᴴ)

/-- The kernel of the entire finite list of exponents. -/
def productKernel (k : Fin s → ℕ) (V W : Frame m) := ∏ j, frameKernel (k j) V W

/-- The point V + tW on a complex affine line of frames. -/
def shift (V W : Frame m) (t : ℂ) : Frame m := ⟨V.A + t • W.A, V.B + t • W.B⟩

/-- A uniform quadratic gap along each nonzero horizontal direction.
The positive constant may depend on the base frame and direction. -/
def QuadraticSeparation (K : Frame m → Frame m → ℂ) : Prop :=
  ∀ V W, Normalized V → rows W * (rows V)ᴴ = 0 → rows W ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℂ, (1 + ‖t‖^2 * c) * ‖K V (shift V W t)‖^2 ≤
      (K V V).re * (K (shift V W t) (shift V W t)).re

/-- Finite Gram factorization of the kernel by complex functions. -/
def Squares {X : Type} (K : X → X → ℂ) : Prop :=
  ∃ r : ℕ, ∃ a : X → Fin r → ℂ, ∀ x y, K x y = ∑ l, a x l * star (a y l)

/-- Remaining analytic hypothesis in rank m. Three frame estimates imply
eventual finite Hermitian square decompositions on the graph chart. -/
def CatlinDAngelo (m : ℕ) : Prop :=
  ∀ {s : ℕ} (k : Fin s → ℕ),
    (∀ V : Frame m, FullFrame V → 0 < (productKernel k V V).re) →
    (∀ V W : Frame m, FullFrame V → FullFrame W → ¬ SamePlane V W →
      ‖productKernel k V W‖^2 < (productKernel k V V).re * (productKernel k W W).re) →
    QuadraticSeparation (productKernel (m := m) k) →
    ∃ N : ℕ, ∀ n ≥ N, Squares (fun z w : Mat m =>
      productKernel k (graphFrame z) (graphFrame w) ^ n)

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

/-- Conditional compact amalgamation for the three bases, including the
finite-dimensional Lie case, under the stated frame hypothesis. -/
theorem conditional_amalgamation (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    (LieBase.{u,v} Circle ∧ LieBase.{u,v} SU2 ∧ LieBase.{u,v} SO3) ∧
    (AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3) :=
  by sorry

end Bergman
