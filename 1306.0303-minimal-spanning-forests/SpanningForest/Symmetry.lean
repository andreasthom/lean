module

public import SpanningForest.Free

public section
noncomputable section
open TauCeti Set Filter
namespace SpanningForest
open scoped Classical

open MeasureTheory SerreGraph

variable {G : SerreGraph} {d : ℕ}

namespace Regular

variable (D : Regular G d)

theorem cut_map (φ : G.Iso G) {w : G.GeomEdge → ℝ} {e : G.E}
    (h : Cut G (w ∘ φ.geomEdgeEquiv) e) : Cut G w (φ.equivE e) := by
  obtain ⟨p,hnd,hp⟩ := h
  unfold Cut
  rw [φ.map_tgt,φ.map_src]
  have hd : Path.darts G (φ.toHom.toPrefunctor.mapPath p) = (Path.darts G p).map φ.equivE :=
    Hom.darts_mapPath G φ.toHom p
  have aux : ∀ l : List G.E, l = (Path.darts G p).map φ.equivE →
      (G.toGeomEdge (φ.equivE e) :: l.map G.toGeomEdge).Nodup ∧
      ∀ f ∈ l, w (G.toGeomEdge f) ≤ w (G.toGeomEdge (φ.equivE e)) := by
    rintro _ rfl
    constructor
    · simpa only [List.map_map, List.map_cons, Function.comp_def,
        Iso.geomEdgeEquiv_toGeomEdge] using hnd.map φ.geomEdgeEquiv.injective
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      simpa using hp g hg
  exact ⟨φ.toHom.toPrefunctor.mapPath p, aux _ hd⟩

theorem cut_equiv (φ : G.Iso G) (w : G.GeomEdge → ℝ) (e : G.E) :
    Cut G (w ∘ φ.geomEdgeEquiv) e ↔ Cut G w (φ.equivE e) := by
  refine ⟨cut_map φ, fun h => ?_⟩
  have he : Cut G ((w ∘ φ.geomEdgeEquiv) ∘ φ.symm.geomEdgeEquiv) (φ.equivE e) := by
    simpa [Function.comp_def] using h
  simpa using cut_map φ.symm he

theorem equivariant_free (φ : G.Iso G) (w : G.GeomEdge → ℝ) :
    free G (w ∘ φ.geomEdgeEquiv) = free G w ∘ φ.geomEdgeEquiv := by
  funext a
  obtain ⟨e,rfl⟩ := G.toGeomEdge_surjective a
  apply Bool.eq_iff_iff.mpr
  simp [free_iff, cut_equiv]

include D in
theorem fmsf_invariant (φ : G.Iso G) :
    (fmsf G).map (fun F => F ∘ φ.geomEdgeEquiv) = fmsf G := by
  have hm : Measurable fun F : G.GeomEdge → Bool => F ∘ φ.geomEdgeEquiv :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hn : Measurable fun w : G.GeomEdge → ℝ => w ∘ φ.geomEdgeEquiv :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have eq : (fun F : G.GeomEdge → Bool => F ∘ φ.geomEdgeEquiv) ∘ free G =
      free G ∘ (fun w => w ∘ φ.geomEdgeEquiv) :=
    funext fun w => (equivariant_free φ w).symm
  unfold fmsf
  rw [Measure.map_map hm D.measurable_free, eq, ← Measure.map_map D.measurable_free hn]
  exact congrArg (Measure.map (free G)) (reindex φ.geomEdgeEquiv.injective)

theorem expected_invariant (φ : G.Iso G) (x : G.V) :
    D.expected x = D.expected (φ.equivV x) := by
  rw [D.expected_sum, D.expected_sum]
  have h : (D.star x).image φ.equivE = D.star (φ.equivV x) := by
    ext y
    obtain ⟨e,rfl⟩ := φ.equivE.surjective y
    simp [Finset.mem_image, D.mem]
  rw [← h, Finset.sum_image φ.equivE.injective.injOn]
  refine Finset.sum_congr rfl fun e _ => ?_
  have eq : (fun w => w ∘ φ.geomEdgeEquiv) ⁻¹' survive G e = survive G (φ.equivE e) := by
    ext w
    exact not_congr (cut_equiv φ w e)
  have he := congrArg (fun μ : Measure (G.GeomEdge → ℝ) => μ (survive G e))
    (reindex φ.geomEdgeEquiv.injective)
  have hm : MeasurableSet (survive G e) := (D.measurable_cut e).compl
  have hn : Measurable fun w : G.GeomEdge → ℝ => w ∘ φ.geomEdgeEquiv :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change (labels G.GeomEdge).map (fun w => w ∘ φ.geomEdgeEquiv) (survive G e) = _ at he
  rw [Measure.map_apply hn hm,eq] at he
  exact congrArg ENNReal.toReal he.symm

end Regular
end SpanningForest
