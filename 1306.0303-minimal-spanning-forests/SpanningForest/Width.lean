module

public import SpanningForest.Translate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]

variable {μ : Measure (SimpleGraph Γ)} [IsProbabilityMeasure μ] {a b : Γ}

/-- Positive-probability neighbours. -/
def active (μ : Measure (SimpleGraph Γ)) (s : Finset Γ) :=
  s.filter fun x => 0 < μ.real (edge 1 x)

theorem support_exact (a b : Γ) (n : ℕ) (μ : Measure (SimpleGraph Γ)) (x : Γ) :
    x ∈ active (μ.map (theta a b n)) (supportSet a b n) ↔
      0 < (μ.map (theta a b n)).real (edge 1 x) := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun hx => Finset.mem_filter.mpr ⟨?_,hx⟩⟩
  by_contra hn
  have he : theta a b n ⁻¹' edge 1 x = ∅ := by
    ext H
    exact iff_false_intro fun h => hn (theta_support h)
  rw [Measure.real_def, Measure.map_apply (theta_measurable _ _ _) (measurable_edge _ _), he] at hx
  simp at hx

theorem total_active (μ : Measure (SimpleGraph Γ)) (s : Finset Γ) :
    total μ (active μ s) = total μ s := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hn
  exact le_antisymm (not_lt.mp fun hp => hn (Finset.mem_filter.mpr ⟨hx,hp⟩)) measureReal_nonneg

def witness (a b : Γ) (i : ℕ) := edge (back a i 1) (b * back a i 1)

omit [IsProbabilityMeasure μ] in
theorem witness_measure (hi : Invariant μ) (a b : Γ) (i : ℕ) :
    μ.real (witness a b i) = μ.real (edge 1 b) := by
  have h := congrArg (fun ν : Measure (SimpleGraph Γ) => ν (edge 1 b)) (hi (back a i 1))
  simp only [Measure.map_apply (move_measurable _) (measurable_edge _ _)] at h
  have he : move (back a i 1) ⁻¹' edge 1 b = witness a b i := by
    ext H
    change H.Adj (1 * back a i 1) _ ↔ _
    rw [one_mul]; rfl
  rw [he] at h
  exact congrArg ENNReal.toReal h

theorem back_neighbour (a b : Γ) (i : ℕ) :
    back a i (neighbour a b i) = b * back a i 1 := by
  simp [back, neighbour, mul_assoc]

/-- Count by fibres. Identical group elements at different indices cause no
loss when the two witness events are almost surely disjoint. -/
theorem degree_theta (hi : Invariant μ)
    (hd : ∀ᵐ H ∂μ, ∀ i j, H ∈ witness a b i → H ∈ witness a b j →
      neighbour a b i = neighbour a b j → i = j) (n : ℕ) :
    n * μ.real (edge 1 b) ≤ total (μ.map (theta a b n)) (supportSet a b n) := by
  let f (i : Fin n) := neighbour a b i
  let A (i : Fin n) := witness a b i
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : f i ∈ supportSet a b n :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  calc
    _ = ∑ i : Fin n, μ.real (A i) := by simp [A,witness_measure hi]
    _ = ∑ x ∈ supportSet a b n, ∑ i : Fin n with f i = x, μ.real (A i) :=
      (Finset.sum_fiberwise_of_maps_to hf (fun i => μ.real (A i))).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      have dis : Set.Pairwise (↑(Finset.univ.filter (fun i : Fin n => f i = x)))
          (fun i j => AEDisjoint μ (A i) (A j)) := by
        intro i hi j hj hne
        have eq := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
        exact measure_mono_null (t := {H | ¬ (∀ k l, H ∈ witness a b k → H ∈ witness a b l →
          neighbour a b k = neighbour a b l → k = l)})
          (fun H h h' => hne (Fin.ext (h' _ _ h.1 h.2 eq))) (ae_iff.mp hd)
      rw [← measureReal_biUnion_finset₀ (f := A) dis
        (fun _ _ => (measurable_edge _ _).nullMeasurableSet), Measure.real_def (μ.map _),
        Measure.map_apply (theta_measurable _ _ _) (measurable_edge _ _)]
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro H hh
      obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hh
      refine ⟨i, ?_⟩
      rw [← (Finset.mem_filter.mp hi).2, show f i = neighbour a b i from rfl, back_neighbour]
      exact ⟨he,Or.inl rfl⟩

end SpanningForest.Relative
