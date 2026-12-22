module
public import NonSofic.TriangleGeometry

@[expose] public noncomputable section
namespace NonSofic
open Set

abbrev UnitCube (n : ℕ) := Fin n → unitInterval

/-- Embedded closed Euclidean cubes with unit sides. -/
structure Cube (Y : Type) [MetricSpace Y] where
  dim : ℕ
  chart : UnitCube dim → Y
  metric : ∀ a b, dist (chart a) (chart b) ^ 2 =
    ∑ i, ((a i).val - (b i).val)^2

variable {Y : Type} [MetricSpace Y]
def Cube.Face (c : Cube Y) (F : Set Y) :=
  ∃ (I : Set (Fin c.dim)) (v : Fin c.dim → Bool),
    F = c.chart '' {x | ∀ i ∈ I, x i = if v i then 1 else 0}

/-- CAT(0) midpoint comparison in a geodesic metric space, with the
intrinsic unit cube metric and gluings along faces. -/
def CubicalCATZero (C : Set (Cube Y)) : Prop :=
  (∀ x y : Y, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
    ∃ z, dist x z = t ∧ dist z y = dist x y - t) ∧
  (∀ x y z m : Y, dist x m = dist x y / ((2 : ℕ) : ℝ) → dist m y = dist x y / ((2 : ℕ) : ℝ) →
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2)/((2 : ℕ) : ℝ) - dist x y ^ 2/4) ∧
  (∀ c ∈ C, ∀ F, c.Face F → ∃ d ∈ C, range d.chart = F) ∧
  (∀ c ∈ C, ∀ d ∈ C, (range c.chart ∩ range d.chart).Nonempty →
    c.Face (range c.chart ∩ range d.chart)) ∧
  (∀ y : Y, ∃ c ∈ C, y ∈ range c.chart) ∧
  ∀ x y : Y, ∃ (n : ℕ) (p : ℕ → Y), p 0 = x ∧ p n = y ∧
    (∀ i < n, ∃ c ∈ C, p i ∈ range c.chart ∧ p (i+1) ∈ range c.chart) ∧
    (∑ i ∈ Finset.range n, dist (p i) (p (i+1))) = dist x y

def Cubulated (H : Type) [Group H] :=
  ∃ (Z : Type) (_ : MetricSpace Z) (_ : Nonempty Z) (C : Set (Cube Z)) (ρ : H →* (Z ≃ᵢ Z)),
    CubicalCATZero C ∧ Geometric ρ ∧ ∀ g : H, ∀ c ∈ C,
      ∃ d ∈ C, ρ g '' (range c.chart) = range d.chart

/-- Agol, Theorem 1.1 and Haglund–Wise, Theorem 4.4, combined
in their residual finiteness consequence used after Theorem A. -/
def CubulatedHyperbolicRF := ∀ (H : Type) [Group H],
  Hyperbolic H → Cubulated H → Group.ResiduallyFinite H

end NonSofic
