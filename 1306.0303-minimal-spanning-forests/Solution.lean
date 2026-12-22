module

public import SpanningForest.Symmetry
public import SpanningForest.Unbounded
public import SpanningForest.Price

/-! # The expected degree of minimal spanning forests

Andreas Thom, arXiv:1306.0303v1. The statement for Lemma 5 uses the
translated edges in the proof and allows for coincident conjugates. -/

public section
namespace SpanningForest
open MeasureTheory TauCeti
open scoped Classical

variable {G : SerreGraph} {d : ℕ}

/-- The cutting rule is measurable and produces a forest for every labelling.
The law and expected degree are invariant under automorphisms. -/
theorem free_forest_law (D : Regular G d) :
    Measurable (free G) ∧ (∀ w, Forest G (free G w)) ∧
    ∀ φ : G.Iso G, (fmsf G).map (fun F => F ∘ φ.geomEdgeEquiv) = fmsf G ∧
      ∀ x, D.expected x = D.expected (φ.equivV x) := by
  exact ⟨D.measurable_free, free_forest G, fun φ =>
    ⟨D.fmsf_invariant φ, D.expected_invariant φ⟩⟩

/-- Theorem 1 at each root. The proof only needs finite regularity. -/
theorem expected_degree (D : Regular G d) (x : G.V) :
    1 / (4 * D.radius x) - 1/4 ≤ D.expected x ∧ D.expected x ≤ d := by
  exact D.degree_bounds x

variable {Γ : Type} [Group Γ]

/-- Corollary 2, assuming the nonamenable direction of Kesten's criterion. -/
theorem generating_multisets [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [DiscreteTopology Γ] [Group.FG Γ] (gap : SpectralGap Γ) (hna : ¬ Amenable Γ) :
    (∀ n : ℕ, ∃ S : Alphabet Γ, (n:ℝ) ≤ S.degree) ∧
    ∃ S T : Alphabet Γ, S.degree ≠ T.degree := by
  exact unbounded_degree Γ gap hna

open Relative

/-- Theorem 3. F is the factor map. Its pushforward is invariant, contains
the lines, and has degree at least twice the cost of the edge action. -/
theorem relative_spanning_forest [Countable Γ] (N : Network Γ) {a : Γ}
    (ha : orderOf a = 0) (h : N.graph.Adj 1 a) :
    ∃ F : Sample N.graph → SimpleGraph Γ, Measurable F ∧ Equivariant N F ∧
      Invariant ((labels N.graph.edgeSet).map F) ∧
      (∀ w, Lines a ha ≤ F w ∧ F w ≤ N.graph) ∧ (∀ᵐ w ∂labels N.graph.edgeSet, (F w).IsAcyclic) ∧
      2 * edgeCost N ≤ mean N.graph F 1 N.star := by
  obtain ⟨F,hm,he,hs,hf,hb⟩ := relative_lines N ha h
  exact ⟨F,hm,he,invariant_factor hm he,hs,hf,hb⟩

/-- Remark 4 for the edge action used here. -/
theorem edge_cost_criterion [Countable Γ] (N : Network Γ) {a : Γ}
    (ha : orderOf a = 0) (h : N.graph.Adj 1 a)
    (floor : ∀ A : FreeAction Γ, 1 ≤ A.price)
    (maximal : ∀ A : FreeAction Γ, A.price ≤ edgeCost N) :
    1 < edgeCost N ↔ ¬ FixedPriceOne Γ := by
  exact price_criterion N ha h floor maximal

/-- Corrected Lemma 5. Width counts positive-probability neighbours. -/
theorem conjugate_forests [Countable Γ] {μ : Measure (SimpleGraph Γ)}
    [IsProbabilityMeasure μ] {a b : Γ} (hinv : Invariant μ) (ha : orderOf a = 0)
    (hb : b ≠ a) (hi : b ≠ a⁻¹) (hl : ∀ᵐ H ∂μ, Lines a ha ≤ H)
    (hf : ∀ᵐ H ∂μ, H.IsAcyclic) (n : ℕ) :
    let ν := μ.map (theta a b n)
    Invariant ν ∧ (∀ᵐ H ∂ν, H.IsAcyclic) ∧
    ∃ s : Finset Γ, (∀ x, x ∈ s ↔ 0 < ν.real (edge 1 x)) ∧ s.card ≤ 2*n ∧
      n * μ.real (edge 1 b) ≤ total ν s := by
  exact translated_forests hinv ha hb hi hl hf n

/-- Corollary 6, using the cost floor, maximality for the edge action and
the Epstein–Monod bound. -/
theorem failure_of_unitarizability [TopologicalSpace Γ] [DiscreteTopology Γ] [Group.FG Γ]
    {a : Γ} (ha : orderOf a = 0) (floor : ∀ A : FreeAction Γ, 1 ≤ A.price)
    (maximal : ∀ N : Network Γ, N.graph.Adj 1 a → ∀ A : FreeAction Γ, A.price ≤ edgeCost N)
    (bound : Unitarizable Γ → BoundedForests Γ) (hp : ¬ FixedPriceOne Γ) :
    ¬ Unitarizable Γ := by
  exact not_unitarizable ha floor maximal bound hp

end SpanningForest
