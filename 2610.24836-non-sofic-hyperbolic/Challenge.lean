module
public import Mathlib

@[expose] public noncomputable section
namespace NonSofic

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

def fixCount (σ : Sym n) := (Finset.univ.filter fun a => σ a = a).card
def errors (σ τ : Sym n) := Finset.univ.filter fun a => σ a ≠ τ a
def dH (σ τ : Sym n) : ℝ := ((errors σ τ).card : ℝ) / n

/-- §1. Values outside F are unconstrained. A map on F can be extended by 1. -/
def Sofic (H : Type) [Group H] : Prop :=
  ∀ F : Finset H, 1 ∈ F → ∀ ε : ℝ, 0 < ε →
  ∃ (m : ℕ) (_ : 0 < m) (φ : H → Sym m), φ 1 = 1 ∧
    (∀ a ∈ F, ∀ b ∈ F, a*b ∈ F → dH (φ a * φ b) (φ (a*b)) < ε) ∧
    ∀ a ∈ F, a ≠ 1 → (fixCount (φ a) : ℝ) / m < ε

def Ends {V : Type} (u v a b : V) := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

variable {A B T : Type}
def Corner (a : T → A) (b : T → B) (t : T) (u v : A ⊕ B) :=
  Ends u v (.inl (a t)) (.inr (b t))

def Reduced (a : T → A) (b : T → B) (n : ℕ) (v : ℕ → A ⊕ B) (t : ℕ → T) :=
  0 < n ∧ (∀ j, j < n → Corner a b (t j) (v j) (v (j+1))) ∧
  ∀ j, j+2 ≤ n → t j ≠ t (j+1)

def Separated (a : T → A) (b : T → B) (i j : A) :=
  ∀ n v t, Reduced a b n v t → v 0 = .inl i → v n = .inl j → 10 ≤ n

/-- Finite triangle complexes with vertices O,V,W and ordered faces O→V→W.
Each closed cell is embedded because the three vertices are distinct.
The two tree edges ensure connectivity. -/
structure Diagram where
  A : Type
  L : Type
  R : Type
  T : Type
  [fa : Fintype A]
  [fl : Fintype L]
  [fr : Fintype R]
  [ft : Fintype T]
  a : T → A
  l : T → L
  b : T → R
  cv : L
  cw : R

attribute [instance] Diagram.fa Diagram.fl Diagram.fr Diagram.ft

namespace Diagram
variable (D : Diagram)
abbrev Edge := D.A ⊕ D.L ⊕ D.R
def boundary (t : D.T) : FreeGroup D.Edge :=
  FreeGroup.of (.inr (.inl (D.l t))) * FreeGroup.of (.inl (D.a t)) *
    (FreeGroup.of (.inr (.inr (D.b t))))⁻¹
def relations : Set (FreeGroup D.Edge) :=
  Set.range D.boundary ∪ {FreeGroup.of (.inr (.inl D.cv)), FreeGroup.of (.inr (.inr D.cw))}
abbrev GroupOf := PresentedGroup D.relations
def edge (e : D.Edge) : D.GroupOf := PresentedGroup.of e
def mid (a : D.A) := D.edge (.inl a)

end Diagram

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

def Realized (D : Diagram) : Prop :=
  Nonempty D.T ∧ ∃ (X : Type) (_ : MetricSpace X) (C : D.Charts X),
    Function.Bijective C.assemble ∧ CompactSpace X ∧ PathConnectedSpace X ∧ LocalCAT X ∧
    C.Presentation ∧ ∃ B : Lifted D.GroupOf X, ProperSpace B.Y ∧
      CATon (Set.univ : Set B.Y) ∧ ContractibleSpace B.Y

/-- A nontrivial sofic image, with surjectivity explicit. -/
def HasSoficQuotient (H : Type) [Group H] :=
  ∃ (Q : Type) (_ : Group Q) (f : H →* Q), Function.Surjective f ∧ Nontrivial Q ∧ Sofic Q

def ResiduallySofic (H : Type) [Group H] :=
  ∀ x : H, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (f : H →* Q),
    Function.Surjective f ∧ Sofic Q ∧ f x ≠ 1

def SubgroupsSofic :=
  ∀ {H Q : Type} [Group H] [Group Q] (f : H →* Q), Function.Injective f → Sofic Q → Sofic H

/-- Kapovich–Wise, J. Algebra 223 (2000), Theorem 3.4, torsion-free case. -/
def SoficQuotientsCriterion :=
  SubgroupsSofic →
  (∀ (H : Type) [Group H], Nontrivial H → TorsionFree H → Hyperbolic H → HasSoficQuotient H) →
  ∀ (H : Type) [Group H], TorsionFree H → Hyperbolic H → ResiduallySofic H

/-- Elek–Szabó, On sofic groups, Theorem 1(a), restricted to subgroups of
products obtained from the diagonal map into separating quotients. -/
def SoficOfResiduallySofic :=
  ∀ (H : Type) [Group H], ResiduallySofic H → Sofic H

section Cubes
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
end Cubes

/-- Theorem A and Proposition 4.2, with a proper contractible CAT(-1) universal cover. -/
theorem theoremA (geo : TriangleGeometry) :
    ∃ D : Diagram, Realized D ∧ TorsionFree D.GroupOf ∧ Hyperbolic D.GroupOf ∧
      ¬ Sofic D.GroupOf := by sorry

/-- Corollary B. The group here need not be the group in Theorem A. -/
theorem corollaryB (geo : TriangleGeometry) (criterion : SoficQuotientsCriterion)
    (closure : SoficOfResiduallySofic) :
    ∃ (H : Type) (_ : Group H), Nontrivial H ∧ TorsionFree H ∧ Hyperbolic H ∧
      ¬ HasSoficQuotient H := by sorry

/-- The observation after Theorem A. The final input is the residual
finiteness case in the proof of Elek–Szabó, Theorem 2. -/
theorem no_cubulation (cubeRF : CubulatedHyperbolicRF)
    (rf : ∀ (H : Type) [Group H], Group.ResiduallyFinite H → Sofic H)
    (H : Type) [Group H] (hh : Hyperbolic H) (hn : ¬ Sofic H) : ¬ Cubulated H := by sorry

section Coordinates
variable {k : Type} [Field k]
local notation "V" => Fin 5 → k

def label (x : V) (a : k) : V :=
  ![a, x 1 + a*x 0, x 2 + (x 1 + a*x 0)*x 0, x 3 + a*x 1, x 4 + a*x 2]
end Coordinates

def Incidence {k : Type} [Field k] (u v : (Fin 5 → k) ⊕ (Fin 5 → k)) : Prop :=
  ∃ l x : Fin 5 → k, label x (l ⟨0, by decide⟩) = l ∧ Ends u v (.inl l) (.inr x)

/-- Lazebnik, Ustimenko and Woldar, Bull. AMS 32 (1995), Proposition
2.1(iii), k = 5. Girth in the equivalent form excluding short closed
walks with no internal reversal. No condition at the base point. -/
def GirthTen (k : Type) [Field k] : Prop :=
  ∀ (n : ℕ) (v : ℕ → (Fin 5 → k) ⊕ (Fin 5 → k)), 0 < n → v 0 = v n →
  (∀ j, j < n → Incidence (v j) (v (j+1))) →
  (∀ j, j + 2 ≤ n → v j ≠ v (j+2)) → 10 ≤ n

/-- The girth bound used in the proof of Theorem A, proved from the four equations. -/
theorem Girth.ten (k : Type) [Field k] : GirthTen k := by sorry
end NonSofic
