module
public import NonSofic.Complex

@[expose] public noncomputable section
namespace NonSofic
open Set Real Filter Topology

def TorsionFree (H : Type) [Group H] := ∀ g : H, ∀ n : ℕ, n ≠ 0 → g^n = 1 → g = 1

/-- Thin geodesic triangles in the vertex metric of a Cayley graph for a finite generating set. -/
def Hyperbolic (H : Type) [Group H] :=
  ∃ (m : ℕ) (S : Group.Generators H (Fin m)) (δ : ℕ),
  let d := fun x y => S.wordLength (x⁻¹*y)
  let side := fun a b (p : ℕ → H) => p 0 = a ∧ p (d a b) = b ∧
    ∀ i j, i ≤ j → j ≤ d a b → d (p i) (p j) = j-i
  ∀ a b c p q r, side a b p → side a c q → side c b r → ∀ i ≤ d a b,
    (∃ j ≤ d a c, d (p i) (q j) ≤ δ) ∨ ∃ j ≤ d c b, d (p i) (r j) ≤ δ

/-- Hyperbolic comparison in the vertex-to-side form of the law of cosines.
The first conjunct gives points at every distance along a shortest segment. -/
def CATon {X : Type} [MetricSpace X] (U : Set X) :=
  (∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
    ∃ p ∈ U, dist x p = t ∧ dist p y = dist x y - t) ∧
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ p ∈ U, dist x p + dist p y = dist x y →
    cosh (dist z p) * sinh (dist x y) ≤
      cosh (dist z x) * sinh (dist p y) + cosh (dist z y) * sinh (dist x p)

def LocalCAT (X : Type) [MetricSpace X] :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ CATon (Metric.ball x r)

def LocalLine {X : Type} [MetricSpace X] (p : unitInterval → X) (v : ℝ) :=
  ∀ t : unitInterval, ∃ U ∈ 𝓝 t, ∀ a ∈ U, ∀ b ∈ U, dist (p a) (p b) = v * dist a b

def PairLoop {X : Type} [MetricSpace X] {v w : X} (a b : Path v w) : (FundamentalGroup X v)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans b.symm)))

abbrev OpenFace := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
abbrev openEdge := {t : unitInterval // 0 < t.val ∧ t.val < 1}

namespace Diagram
variable (D : Diagram)
abbrev Cells := Fin 3 ⊕ (D.Edge × openEdge) ⊕ (D.T × OpenFace)

/-- The compact realization is specified by its cell charts.
The open cells partition X and the three restrictions prescribe all gluings. -/
structure Charts (X : Type) [MetricSpace X] where
  o : X
  v : X
  w : X
  a : D.A → Path v w
  l : D.L → Path o v
  b : D.R → Path o w
  face : D.T → ℝ × ℝ → X
  cont : ∀ t, ContinuousOn (face t) {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
  left : ∀ t (u : unitInterval), face t (u.val,0) = l (D.l t) u
  right : ∀ t (u : unitInterval), face t (0,u.val) = b (D.b t) u
  top : ∀ t (u : unitInterval), face t (1-u.val,u.val) = a (D.a t) u

variable {D} {X : Type} [MetricSpace X]
def Charts.assemble (C : D.Charts X) : D.Cells → X
  | .inl i => ![C.o,C.v,C.w] i
  | .inr (.inl (.inl e,t)) => C.a e t.val
  | .inr (.inl (.inr (.inl e),t)) => C.l e t.val
  | .inr (.inl (.inr (.inr e),t)) => C.b e t.val
  | .inr (.inr (f,p)) => C.face f p.val

def Charts.Presentation (C : D.Charts X) :=
  ∃ E : D.GroupOf ≃* (FundamentalGroup X C.v)ᵐᵒᵖ,
    ∀ a b, E (D.mid a * (D.mid b)⁻¹) = PairLoop (C.a a) (C.a b)

def Charts.Angles (C : D.Charts X) :=
  ∀ a b c d, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    Separated D.a D.b a b → Separated D.a D.l b c →
    Separated D.a D.b c d → Separated D.a D.l d a →
    ∃ v : ℝ, 0 < v ∧ LocalLine
      (((C.a a).trans (C.a b).symm).trans ((C.a c).trans (C.a d).symm)) v

end Diagram

/-- A proper, cocompact isometric action, with properness for a discrete group. -/
def Geometric {H Y : Type} [Group H] [MetricSpace Y] (ρ : H →* (Y ≃ᵢ Y)) :=
  (∀ K : Set Y, IsCompact K → {g : H | ∃ y ∈ K, ρ g y ∈ K}.Finite) ∧
  ∃ K : Set Y, IsCompact K ∧ ∀ z : Y, ∃ g : H, ∃ y ∈ K, ρ g y = z

structure Lifted (H X : Type) [Group H] [MetricSpace X] where
  Y : Type
  [metric : MetricSpace Y]
  [loc : LocallyCompactSpace Y]
  [complete : CompleteSpace Y]
  [simple : SimplyConnectedSpace Y]
  p : Y → X
  cov : IsCoveringMap p
  onto : Function.Surjective p
  localIso : ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U, dist (p a) (p b) = dist a b
  cat : LocalCAT Y
  length : ∀ x y : Y, ∀ ε : ℝ, 0 < ε →
    ∃ z, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε
  action : H →* (Y ≃ᵢ Y)
  projects : ∀ g y, p (action g y) = p y
  free : ∀ g y, action g y = y → g = 1
  geometric : Geometric action

attribute [instance] Lifted.metric Lifted.loc Lifted.complete Lifted.simple

/-- Metric graph criterion on the links at O,V,W in the original metric.
An edge subdivision preserves arc length. At an edge midpoint each complete
passage between the two edge germs has length π. The interior link is one
circle of circumference 2π. -/
def Angular {A B T : Type} (a : T → A) (b : T → B) (θ : ℝ) :=
  ∀ n v t, Reduced a b n v t → v 0 = v n → 2*π ≤ n*θ

def AngleTest (D : Diagram) :=
  0 < π/2 ∧ 0 < π/5 ∧ π/2 + π/5 + π/5 < π ∧
  Angular D.l D.b (π/2) ∧ Angular D.a D.l (π/5) ∧ Angular D.a D.b (π/5)

/-- The metric inputs of §4, specialized to finite three-vertex complexes.
The first two fields include the usual cell presentation and deck action
identifications. None of the hypotheses mention marked lines or permutations. -/
structure TriangleGeometry : Prop where
  /-- I.7 and II.5.2, II.5.6. Angles are π/2,π/5,π/5. -/
  links : ∀ D : Diagram, Nonempty D.T → AngleTest D →
    ∃ (X : Type) (_ : MetricSpace X) (C : D.Charts X),
      Function.Bijective C.assemble ∧ CompactSpace X ∧ PathConnectedSpace X ∧
      LocalCAT X ∧ C.Presentation ∧ C.Angles
  /-- Lifted finite-shape length metric and deck transformations, I.7.13. -/
  cover : ∀ (D : Diagram) {X : Type} [MetricSpace X] (C : D.Charts X),
    Function.Bijective C.assemble → CompactSpace X → PathConnectedSpace X →
    LocalCAT X → C.Presentation → Nonempty (Lifted D.GroupOf X)
  /-- Hopf–Rinow I.3.7 and Cartan–Hadamard II.4.1. -/
  globalCAT : ∀ {H X : Type} [Group H] [MetricSpace X] (B : Lifted H X),
    ProperSpace B.Y ∧ CATon (Set.univ : Set B.Y)
  /-- II.1.4 and contractibility by geodesic contraction, II.1.5. -/
  contract : ∀ {Y : Type} [MetricSpace Y] [Nonempty Y], CATon (Set.univ : Set Y) → ContractibleSpace Y
  geodesic : ∀ {Y : Type} [MetricSpace Y], CATon (Set.univ : Set Y) →
    ∀ (p : C(unitInterval,Y)) (v : ℝ), 0 < v → LocalLine p v → dist (p 0) (p 1) = v
  /-- II.2.8 for a finite cyclic isometry group. -/
  fixed : ∀ {Y : Type} [MetricSpace Y] [Nonempty Y] [CompleteSpace Y],
    CATon (Set.univ : Set Y) → ∀ g : Y ≃ᵢ Y, ∀ n : ℕ, n ≠ 0 → g^n = 1 → ∃ y, g y = y
  /-- III.H and Švarc–Milnor I.8.19 for a proper CAT(-1) space. -/
  milnor : ∀ {H Y : Type} [Group H] [MetricSpace Y] [Nonempty Y] [ProperSpace Y],
    CATon (Set.univ : Set Y) → ∀ ρ : H →* (Y ≃ᵢ Y), Geometric ρ → Hyperbolic H

end NonSofic
