module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Order.Hom.PowersetCard

/-!
# Eventual Hermitian squares on the complex Grassmannian Gr(m, 2m)

This module states the special case of the Catlin–D’Angelo theorem for products
of diagonal forms in Plücker coordinates. The conclusion is restricted to the
graph chart. We take `eventualHermitianSquares m` as an external literature result.
This module states the special case used by the application. Its proof lies
outside the scope of this project. The module declares no axiom.

Reference: D. W. Catlin and J. P. D’Angelo, *An isometric imbedding theorem for
holomorphic bundles*, Math. Res. Lett. 6 (1999), Theorem 1, p. 44,
doi:10.4310/MRL.1999.v6.n1.a4. The auxiliary bundle is trivial.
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
