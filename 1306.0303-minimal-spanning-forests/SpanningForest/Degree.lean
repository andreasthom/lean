module

public import SpanningForest.Free
import Mathlib.Tactic

public section
noncomputable section
open TauCeti Set Filter
namespace SpanningForest
open scoped Classical

open MeasureTheory SerreGraph

variable {G : SerreGraph} {d : ℕ}

namespace Regular

variable (D : Regular G d)

@[expose] def detours (e : G.E) (n : ℕ) : Finset (List G.E) :=
  (D.paths (G.tgt e) (G.src e) n).filter fun l =>
    (G.toGeomEdge e :: l.map G.toGeomEdge).Nodup

@[expose] def box (G : SerreGraph) (t : ℝ) (l : List G.E) : Set (G.GeomEdge → ℝ) :=
  ((l.map G.toGeomEdge).toFinset : Set G.GeomEdge).pi fun _ => Iic t

theorem box_bound (e : G.E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (labels G.GeomEdge).real (⋃ l ∈ D.detours e n, box G t l) ≤
      (D.growth (G.src e) * t) ^ n := by
  apply (measureReal_biUnion_finset_le _ _).trans
  have hc : ((D.detours e n).card : ℝ) ≤ D.growth (G.src e) ^ n := by
    refine le_trans ?_ (D.paths_le _ (G.tgt e) n)
    exact_mod_cast (Finset.card_filter_le _ _).trans (D.rev_card (G.tgt e) (G.src e) n)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg ht.1 _))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨hl, hnd⟩ := Finset.mem_filter.mp hl
  rw [box, low_box _ ht, List.toFinset_card_of_nodup (List.nodup_cons.mp hnd).2,
    List.length_map, (D.mem_paths.mp hl).1]

theorem survival_bound (e : G.E) (hne : G.src e ≠ G.tgt e) :
    1 / (4 * D.growth (G.src e)) ≤ (labels G.GeomEdge).real (survive G e) := by
  apply survival (D.measurable_cut e).compl (G.toGeomEdge e) (D.one_le e)
  intro t ht
  have hR := D.one_le e
  have hpos := D.growth_nonneg (G.src e)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)⟩
  have hlt : D.growth (G.src e) * t < 1 := by
    linarith [(le_div_iff₀ (by linarith : 0 < 2 * D.growth (G.src e))).mp ht.2]
  have hs := (hasSum_nat_add_iff' 1).mpr
    (hasSum_geometric_of_lt_one (mul_nonneg hpos ht'.1) hlt)
  simp only [Finset.sum_range_one, pow_zero] at hs
  refine le_trans (measureReal_mono ?_) (union_bound hs fun i => D.box_bound e ht' (i+1))
  intro w hw
  change ¬ ¬ Cut G (refresh (G.toGeomEdge e) (t,w)) e at hw
  obtain ⟨p,hnd,hp⟩ := not_not.mp hw
  have hne' : Path.darts G p ≠ [] :=
    fun h => hne (Path.eq_of_darts_eq_nil G p h).symm
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hne').ne'
  refine mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨Path.darts G p,
    Finset.mem_filter.mpr ⟨D.mem_paths.mpr ⟨hn, Path.cons_map_tgt_darts G p⟩, hnd⟩, ?_⟩⟩
  intro a ha
  have ha' := List.mem_toFinset.mp ha
  have hne'' : a ≠ G.toGeomEdge e := by
    rintro rfl
    exact (List.nodup_cons.mp hnd).1 ha'
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha'
  simpa [refresh, hne''] using hp f hf

theorem loops (x : G.V) :
    (((D.star x).filter (fun e => G.tgt e = x)).card : ℝ) ≤ D.growth x := by
  have h := D.return_le x 1
  rw [pow_one] at h
  refine le_trans ?_ h
  norm_cast
  apply Finset.card_le_card_of_injOn (fun e => [e])
  · intro e he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp he
    apply D.mem_paths.mpr
    simp [(D.mem x e).mp h₁, h₂]
  · intro _ _ _ _ h
    simpa using h

/-- Theorem 1, in fact for any regular graph at the indicated root. -/
theorem degree_bounds (x : G.V) :
    1 / (4 * D.radius x) - 1/4 ≤ D.expected x ∧ D.expected x ≤ d := by
  rw [D.expected_sum]
  constructor
  · by_cases hd : d = 0
    · simp [Finset.card_eq_zero.mp ((D.card x).trans hd), radius, hd]
    have hd' : 0 < (d:ℝ) := by positivity
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [D.card]; omega : 0 < (D.star x).card)
    have hpos : 0 < D.growth x := by
      have h := D.one_le e
      rw [(D.mem x e).mp he] at h
      linarith
    let s := (D.star x).filter (fun e => G.tgt e ≠ x)
    have hc : (d:ℝ) - D.growth x ≤ s.card := by
      have hadd : (((D.star x).filter (fun e => G.tgt e = x)).card : ℝ) + s.card = d := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not
          (s := D.star x) (fun e => G.tgt e = x)).trans (D.card x)
      linarith [D.loops x]
    calc
      _ = ((d:ℝ) - D.growth x) * (1 / (4 * D.growth x)) := by
        unfold radius; field_simp
      _ ≤ s.card * (1 / (4 * D.growth x)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ∑ _e ∈ s, 1 / (4 * D.growth x) := by simp
      _ ≤ ∑ e ∈ s, (labels G.GeomEdge).real (survive G e) := by
        apply Finset.sum_le_sum
        intro e he
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp he
        have hx := (D.mem x e).mp h₁
        simpa [hx] using D.survival_bound e (by rw [hx]; exact Ne.symm h₂)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => measureReal_nonneg)
  · calc
      _ ≤ ∑ _e ∈ D.star x, (1:ℝ) := Finset.sum_le_sum fun _ _ => measureReal_le_one
      _ = d := by simp [D.card]

end Regular
end SpanningForest
