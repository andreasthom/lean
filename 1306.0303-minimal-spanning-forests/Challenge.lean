module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import TauCeti.Combinatorics.Graph.Serre.Iso
public import TauCeti.GroupTheory.Amenable.Discrete
public import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-! # The expected degree of minimal spanning forests

Andreas Thom, arXiv:1306.0303v1, §§1–2. Theorem 1 counts both directions
of loops. Theorem 3 uses the symmetric graphing definition of cost.
Lemma 5 uses actual translated edges and bounds allowing involutions.
The last remark and the percolation discussion are outside these claims. -/

@[expose] public section
noncomputable section
namespace SpanningForest
open MeasureTheory Set TauCeti SerreGraph Filter
open scoped Classical
/-- Uniform label in the ambient real line. -/
def uniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform, Real.volume_Icc]⟩
/-- Independent uniform edge labels. -/
def labels (E : Type*) : Measure (E → ℝ) := Measure.infinitePi fun _ : E => uniform
/-- All darts leaving each vertex, with common finite cardinality d. -/
structure Regular (G : SerreGraph) (d : ℕ) where
  star : G.V → Finset G.E
  mem : ∀ x e, e ∈ star x ↔ G.src e = x
  card : ∀ x, (star x).card = d
/-- Maximal label on a closed trail, including a one-edge loop. -/
def Cut (G : SerreGraph) (w : G.GeomEdge → ℝ) (e : G.E) : Prop :=
  ∃ p : G.Path (G.tgt e) (G.src e),
    (G.toGeomEdge e :: (Path.darts G p).map G.toGeomEdge).Nodup ∧
    ∀ f ∈ Path.darts G p, w (G.toGeomEdge f) ≤ w (G.toGeomEdge e)
/-- Retain the edges that are never maximal on a cycle. -/
def free (G : SerreGraph) (w : G.GeomEdge → ℝ) (a : G.GeomEdge) : Bool :=
  decide (¬ Cut G w (GeomEdge.out G a))
/-- Law of the free forest. -/
def fmsf (G : SerreGraph) : Measure (G.GeomEdge → Bool) :=
  (labels G.GeomEdge).map (free G)
/-- A spanning subgraph with no nonempty closed trail. -/
def Forest (G : SerreGraph) (F : G.GeomEdge → Bool) : Prop :=
  ∀ (x : G.V) (p : G.Path x x), ((Path.darts G p).map G.toGeomEdge).Nodup →
    (∀ e ∈ Path.darts G p, F (G.toGeomEdge e) = true) → Path.darts G p = []

namespace Regular
variable {G : SerreGraph} {d : ℕ} (D : Regular G d)
/-- Dart sequences of given length between two vertices. -/
def paths (x y : G.V) : ℕ → Finset (List G.E)
  | 0 => if x = y then {[]} else ∅
  | n+1 => (D.star x).biUnion fun e =>
    (paths (G.tgt e) y n).image (List.cons e)
/-- Limsup of nth roots of closed walk counts. -/
def growth (x : G.V) : ℝ :=
  limsup (fun n : ℕ => ((D.paths x x n).card : ℝ) ^ (n : ℝ)⁻¹) atTop
/-- Spectral radius of simple random walk. -/
def radius (x : G.V) : ℝ := D.growth x / d
/-- Integral of the number of retained outgoing darts. -/
def expected (x : G.V) : ℝ :=
  ∫ F, ∑ e ∈ D.star x, ({F : G.GeomEdge → Bool | F (G.toGeomEdge e) = true} :
    Set _).indicator (1 : (G.GeomEdge → Bool) → ℝ) F ∂fmsf G

end Regular
variable {Γ : Type} [Group Γ]
/-- Finite symmetric generating multiset with paired reverse indices. -/
structure Alphabet (Γ : Type) [Group Γ] where
  I : Type
  finite : Fintype I
  inhabited : Nonempty I
  val : I → Γ
  flip : I → I
  inv : ∀ i, val (flip i) = (val i)⁻¹
  twice : Function.Involutive flip
  free : ∀ i, flip i ≠ i
  generates : Subgroup.closure (range val) = ⊤

attribute [instance] Alphabet.finite Alphabet.inhabited
namespace Alphabet
variable (S : Alphabet Γ)
/-- Cayley multigraph for left multiplication. -/
abbrev graph : SerreGraph where
  V := Γ
  E := Γ × S.I
  src := Prod.fst
  rev e := (S.val e.2 * e.1, S.flip e.2)
  rev_rev e := by simp [S.inv, S.twice e.2]
  rev_ne e h := S.free e.2 (congrArg Prod.snd h)
/-- Cayley stars, counting multiplicity. -/
def data : Regular S.graph (Fintype.card S.I) where
  star x := Finset.univ.image (fun i : S.I => (x,i))
  mem x e := by
    change (e : Γ × S.I) ∈ Finset.univ.image (fun i : S.I => (x,i)) ↔ e.1 = x
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact congrArg Prod.fst hi.symm
    · intro h
      exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩
  card x := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
/-- Spectral radius at the identity. -/
def rho : ℝ := S.data.radius (1 : Γ)
/-- Mean degree at the identity. -/
def degree : ℝ := S.data.expected (1 : Γ)

end Alphabet
variable (Γ) [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ] in
/-- Kesten’s spectral criterion, nonamenable direction. -/
def SpectralGap : Prop :=
  DiscreteTopology Γ → ¬ TauCeti.Amenable Γ → ∀ S : Alphabet Γ, S.rho < 1

namespace Relative
open SimpleGraph
/-- Invariance under right multiplication. -/
def Stable (G : SimpleGraph Γ) : Prop :=
  ∀ g x y : Γ, G.Adj (x*g) (y*g) ↔ G.Adj x y
/-- Connected right-invariant simple graph with finite star at the identity. -/
structure Network (Γ : Type) [Group Γ] where
  graph : SimpleGraph Γ
  stable : Stable graph
  conn : graph.Connected
  star : Finset Γ
  mem : ∀ y, y ∈ star ↔ graph.Adj 1 y
/-- Union of the bi-infinite a-lines. -/
def Lines (a : Γ) (ha : orderOf a = 0) : SimpleGraph Γ where
  Adj x y := y = a*x ∨ x = a*y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    have e : a = 1 := mul_right_cancel ((h.elim id id).symm.trans (one_mul x).symm)
    simp [e] at ha⟩

variable {V : Type} (N : Network Γ)
/-- Labellings of the actual graph edges. -/
abbrev Sample (G : SimpleGraph V) := G.edgeSet → ℝ
/-- Translation of a geometric edge. -/
def edgeShift (g : Γ) (e : N.graph.edgeSet) : N.graph.edgeSet :=
  ⟨Sym2.map (· * g) e.val, by
    rcases e with ⟨⟨x,y⟩,he⟩
    exact (N.stable g x y).mpr he⟩
/-- Translation action on the edge labels. -/
def shift (g : Γ) (w : Sample N.graph) : Sample N.graph := fun e => w (edgeShift N g e)
/-- The output graph follows the translation of the labels. -/
def Equivariant (F : Sample N.graph → SimpleGraph Γ) : Prop :=
  ∀ g w x y, (F (shift N g w)).Adj x y ↔ (F w).Adj (x*g) (y*g)
/-- Sum of adjacency probabilities from x into a finite set. -/
def mean (G : SimpleGraph V) (F : Sample G → SimpleGraph V) (x : V) (s : Finset V) : ℝ :=
  ∑ y ∈ s, (labels G.edgeSet).real {w | (F w).Adj x y}
/-- Infimum of half-degree bounds of connected equivariant graphings on a free action. -/
def cost {X : Type} [MeasurableSpace X] (μ : Measure X) (T : Γ → X → X) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ F : X → SimpleGraph Γ,
    Measurable F ∧ (∀ g w x y, (F (T g w)).Adj x y ↔ (F w).Adj (x*g) (y*g)) ∧
    (∀ᵐ w ∂μ, (F w).Connected) ∧
    ∀ s : Finset Γ, ∑ y ∈ s, μ.real {w | (F w).Adj 1 y} ≤ 2*c}
/-- Essentially free p.m.p. action on a standard Borel probability space. -/
structure FreeAction (Γ : Type) [Group Γ] where
  X : Type
  measurable : MeasurableSpace X
  standard : StandardBorelSpace X
  law : Measure X
  prob : IsProbabilityMeasure law
  act : Γ → X → X
  one : ∀ w, act 1 w = w
  mul : ∀ g h w, act (g*h) w = act g (act h w)
  preserves : ∀ g, MeasurePreserving (act g) law law
  free : ∀ g, g ≠ 1 → ∀ᵐ w ∂law, act g w ≠ w

attribute [instance] FreeAction.measurable FreeAction.standard FreeAction.prob
/-- Cost of the action. -/
def FreeAction.price (A : FreeAction Γ) := cost A.law A.act
/-- Every essentially free p.m.p. action has cost one. -/
def FixedPriceOne (Γ : Type) [Group Γ] := ∀ A : FreeAction Γ, A.price = 1
/-- Cost of the shift on the space of edge labels. -/
def edgeCost := cost (labels N.graph.edgeSet) (shift N)
/-- Pull back adjacency by right multiplication. -/
def move (g : Γ) (H : SimpleGraph Γ) : SimpleGraph Γ := H.comap (· * g)
/-- The law is invariant under every such pullback. -/
def Invariant (μ : Measure (SimpleGraph Γ)) : Prop := ∀ g, μ.map (move g) = μ
/-- Event that the given vertices are adjacent. -/
def edge (x y : Γ) := {H : SimpleGraph Γ | H.Adj x y}
/-- Expected degree when s contains every possible neighbour of the identity. -/
def total (μ : Measure (SimpleGraph Γ)) (s : Finset Γ) := ∑ x ∈ s, μ.real (edge 1 x)
/-- Translate back i+1 steps along an a-line. -/
def back (a : Γ) (i : ℕ) (x : Γ) := (a^(i+1))⁻¹ * x
/-- Move the sampled b-edges forward by 1 through n steps and take their union. -/
def theta (a b : Γ) (n : ℕ) (H : SimpleGraph Γ) : SimpleGraph Γ where
  Adj x y := ∃ i : Fin n,
    H.Adj (back a i x) (back a i y) ∧
      (back a i y = b * back a i x ∨ back a i x = b * back a i y)
  symm := ⟨by rintro x y ⟨i,h,he⟩; exact ⟨i,h.symm,he.symm⟩⟩
  loopless := ⟨by rintro x ⟨_,h,_⟩; exact h.ne rfl⟩
/-- Uniform degree-squared bound by a constant times the width. -/
def BoundedForests (Γ : Type) [Group Γ] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (SimpleGraph Γ)) [IsProbabilityMeasure μ],
    Invariant μ → (∀ᵐ H ∂μ, H.IsAcyclic) → ∀ s : Finset Γ,
    (∀ x, x ∈ s ↔ 0 < μ.real (edge 1 x)) → total μ s ^ 2 ≤ C * s.card
/-- All uniformly bounded complex Hilbert space representations are unitarizable. -/
def Unitarizable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ Γ V), (∃ C : ℝ, ∀ g, ‖π g‖ ≤ C) →
    ∃ e : V ≃L[ℂ] V, (e.congr π).IsUnitary

end Relative
end SpanningForest

namespace SpanningForest
open MeasureTheory TauCeti
open scoped Classical

variable {G : SerreGraph} {d : ℕ}
/-- The cutting rule is measurable and produces a forest for every labelling.
The law and expected degree are invariant under automorphisms. -/
theorem free_forest_law (D : Regular G d) :
    Measurable (free G) ∧ (∀ w, Forest G (free G w)) ∧
    ∀ φ : G.Iso G, (fmsf G).map (fun F => F ∘ φ.geomEdgeEquiv) = fmsf G ∧
      ∀ x, D.expected x = D.expected (φ.equivV x) := by sorry
/-- Theorem 1 at each root. The proof only needs finite regularity. -/
theorem expected_degree (D : Regular G d) (x : G.V) :
    1 / (4 * D.radius x) - 1/4 ≤ D.expected x ∧ D.expected x ≤ d := by sorry

variable {Γ : Type} [Group Γ]
/-- Corollary 2, assuming the nonamenable direction of Kesten's criterion. -/
theorem generating_multisets [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [DiscreteTopology Γ] [Group.FG Γ] (gap : SpectralGap Γ) (hna : ¬ Amenable Γ) :
    (∀ n : ℕ, ∃ S : Alphabet Γ, (n:ℝ) ≤ S.degree) ∧
    ∃ S T : Alphabet Γ, S.degree ≠ T.degree := by sorry

open Relative
/-- Theorem 3. F is the factor map. Its pushforward is invariant, contains
the lines, and has degree at least twice the cost of the edge action. -/
theorem relative_spanning_forest [Countable Γ] (N : Network Γ) {a : Γ}
    (ha : orderOf a = 0) (h : N.graph.Adj 1 a) :
    ∃ F : Sample N.graph → SimpleGraph Γ, Measurable F ∧ Equivariant N F ∧
      Invariant ((labels N.graph.edgeSet).map F) ∧
      (∀ w, Lines a ha ≤ F w ∧ F w ≤ N.graph) ∧ (∀ᵐ w ∂labels N.graph.edgeSet, (F w).IsAcyclic) ∧
      2 * edgeCost N ≤ mean N.graph F 1 N.star := by sorry
/-- Remark 4 for the edge action used here. -/
theorem edge_cost_criterion [Countable Γ] (N : Network Γ) {a : Γ}
    (ha : orderOf a = 0) (h : N.graph.Adj 1 a)
    (floor : ∀ A : FreeAction Γ, 1 ≤ A.price)
    (maximal : ∀ A : FreeAction Γ, A.price ≤ edgeCost N) :
    1 < edgeCost N ↔ ¬ FixedPriceOne Γ := by sorry
/-- Corrected Lemma 5. Width counts positive-probability neighbours. -/
theorem conjugate_forests [Countable Γ] {μ : Measure (SimpleGraph Γ)}
    [IsProbabilityMeasure μ] {a b : Γ} (hinv : Invariant μ) (ha : orderOf a = 0)
    (hb : b ≠ a) (hi : b ≠ a⁻¹) (hl : ∀ᵐ H ∂μ, Lines a ha ≤ H)
    (hf : ∀ᵐ H ∂μ, H.IsAcyclic) (n : ℕ) :
    let ν := μ.map (theta a b n)
    Invariant ν ∧ (∀ᵐ H ∂ν, H.IsAcyclic) ∧
    ∃ s : Finset Γ, (∀ x, x ∈ s ↔ 0 < ν.real (edge 1 x)) ∧ s.card ≤ 2*n ∧
      n * μ.real (edge 1 b) ≤ total ν s := by sorry
/-- Corollary 6, using the cost floor, maximality for the edge action and
the Epstein–Monod bound. -/
theorem failure_of_unitarizability [TopologicalSpace Γ] [DiscreteTopology Γ] [Group.FG Γ]
    {a : Γ} (ha : orderOf a = 0) (floor : ∀ A : FreeAction Γ, 1 ≤ A.price)
    (maximal : ∀ N : Network Γ, N.graph.Adj 1 a → ∀ A : FreeAction Γ, A.price ≤ edgeCost N)
    (bound : Unitarizable Γ → BoundedForests Γ) (hp : ¬ FixedPriceOne Γ) :
    ¬ Unitarizable Γ := by sorry

end SpanningForest
