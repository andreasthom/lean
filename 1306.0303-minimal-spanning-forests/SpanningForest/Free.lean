module

public import SpanningForest.Labels
public import SpanningForest.Walks
public import TauCeti.Combinatorics.Graph.Serre.Iso
import Mathlib.Tactic

public section
noncomputable section
open TauCeti Set Filter
namespace SpanningForest
open scoped Classical

open MeasureTheory SerreGraph

variable {G : SerreGraph} {d : ℕ}

/-- An edge is maximal on a closed trail. Removing excursions gives the
same rule as testing simple cycles. The empty return path cuts a loop. -/
@[expose] def Cut (G : SerreGraph) (w : G.GeomEdge → ℝ) (e : G.E) : Prop :=
  ∃ p : G.Path (G.tgt e) (G.src e),
    (G.toGeomEdge e :: (Path.darts G p).map G.toGeomEdge).Nodup ∧
    ∀ f ∈ Path.darts G p, w (G.toGeomEdge f) ≤ w (G.toGeomEdge e)

@[expose] def free (G : SerreGraph) (w : G.GeomEdge → ℝ) (a : G.GeomEdge) : Bool :=
  decide (¬ Cut G w (GeomEdge.out G a))

@[expose] def fmsf (G : SerreGraph) : Measure (G.GeomEdge → Bool) :=
  (labels G.GeomEdge).map (free G)

/-- Acyclicity expressed by excluding nonempty closed trails. -/
@[expose] def Forest (G : SerreGraph) (F : G.GeomEdge → Bool) : Prop :=
  ∀ (x : G.V) (p : G.Path x x), ((Path.darts G p).map G.toGeomEdge).Nodup →
    (∀ e ∈ Path.darts G p, F (G.toGeomEdge e) = true) → Path.darts G p = []

theorem reverse_cut {w : G.GeomEdge → ℝ} {e : G.E} (h : Cut G w e) :
    Cut G w (G.rev e) := by
  obtain ⟨p,hp,hw⟩ := h
  unfold Cut
  rw [G.tgt_rev, G.src_rev, G.toGeomEdge_rev]
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, List.nodup_cons] using hp
  · simp only [Path.darts_reverse, List.mem_map, List.mem_reverse]
    rintro f ⟨g,hg,rfl⟩
    simpa using hw g hg

theorem free_iff (G : SerreGraph) (w : G.GeomEdge → ℝ) (e : G.E) :
    free G w (G.toGeomEdge e) = true ↔ ¬ Cut G w e := by
  simp only [free, decide_eq_true_eq]
  rcases GeomEdge.out_toGeomEdge_eq_or_eq_rev G e with h|h
  · rw [h]
  rw [h]
  exact not_congr ⟨fun h => by simpa using reverse_cut h, reverse_cut⟩

theorem free_forest (G : SerreGraph) (w : G.GeomEdge → ℝ) : Forest G (free G w) := by
  intro x p hnd hkeep
  by_contra hn
  obtain ⟨e, he, hm⟩ := Finset.exists_max_image (Path.darts G p).toFinset
    (fun e => w (G.toGeomEdge e)) (by simpa using hn)
  have he' := List.mem_toFinset.mp he
  apply (free_iff G w e).mp (hkeep e he')
  obtain ⟨q,r,rfl⟩ := Path.exists_eq_cons_comp_of_mem_darts G p he'
  simp only [Path.darts_comp, Path.darts_cons, dart_val, List.map_append, List.map_cons,
    List.append_assoc, List.singleton_append] at hnd hm
  refine ⟨r.comp q, ?_, ?_⟩
  · rw [Path.darts_comp, List.map_append, ← List.cons_append, List.nodup_append_comm]
    exact hnd
  · intro f hf
    apply hm f
    simp only [Path.darts_comp, List.mem_append] at hf
    simp; tauto

namespace Regular

variable (D : Regular G d)

include D in
theorem countable_paths (x y : G.V) : Countable (G.Path x y) := by
  have hc : (⋃ n, (D.paths x y n : Set (List G.E))).Countable :=
    countable_iUnion fun n => Finset.countable_toSet _
  have : Countable ↥(⋃ n, (D.paths x y n : Set (List G.E))) := hc
  let f : G.Path x y → ↥(⋃ n, (D.paths x y n : Set (List G.E))) :=
    fun p => ⟨Path.darts G p, mem_iUnion.mpr ⟨_, D.mem_paths.mpr
      ⟨rfl, Path.cons_map_tgt_darts G p⟩⟩⟩
  exact Function.Injective.countable (f := f)
    (fun _ _ h => Path.darts_injective G (congrArg Subtype.val h))

include D in
theorem measurable_cut (e : G.E) : MeasurableSet {w | Cut G w e} := by
  have := D.countable_paths (G.tgt e) (G.src e)
  simp only [Cut, ofPred_exists]
  apply MeasurableSet.iUnion
  intro p
  rw [ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.biInter (p := fun e => e ∈ Path.darts G p) (by simpa using (Path.darts G p).toFinset.countable_toSet) fun f _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

include D in
theorem measurable_free : Measurable (free G) := by
  apply Measurable.of_eval
  intro a
  apply measurable_to_countable'
  rintro (_|_)
  · simpa [free, Set.preimage] using D.measurable_cut (GeomEdge.out G a)
  · simpa [free, Set.preimage, Set.compl_ofPred] using (D.measurable_cut (GeomEdge.out G a)).compl

/-- The expected star size under the pushforward law. -/
@[expose] def expected (x : G.V) : ℝ :=
  ∫ F, ∑ e ∈ D.star x, ({F : G.GeomEdge → Bool | F (G.toGeomEdge e) = true} :
    Set _).indicator (1 : (G.GeomEdge → Bool) → ℝ) F ∂fmsf G

@[expose] def survive (G : SerreGraph) (e : G.E) : Set (G.GeomEdge → ℝ) := {w | ¬ Cut G w e}

theorem expected_sum (x : G.V) :
    D.expected x = ∑ e ∈ D.star x, (labels G.GeomEdge).real (survive G e) := by
  have hm (e : G.E) : MeasurableSet {F : G.GeomEdge → Bool | F (G.toGeomEdge e) = true} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have : IsProbabilityMeasure (fmsf G) := (Measure.isProbabilityMeasure_map_iff
    D.measurable_free.aemeasurable).mpr inferInstance
  unfold expected
  rw [integral_finsetSum]
  case hf => exact fun e _ => (integrable_const (1 : ℝ)).indicator (hm e)
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_indicator_one (hm e), Measure.real_def, fmsf,
    Measure.map_apply D.measurable_free (hm e)]
  simp [Set.preimage, free_iff, survive, Measure.real_def]

end Regular
end SpanningForest
