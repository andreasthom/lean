module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Prod

public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SpanningForest
open scoped Classical

/-- Lebesgue labels on the unit interval, represented in the ambient real line. -/
@[expose] def uniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform, Real.volume_Icc]⟩

@[expose] def labels (E : Type*) : Measure (E → ℝ) := Measure.infinitePi fun _ : E => uniform

instance (E : Type*) : IsProbabilityMeasure (labels E) := by unfold labels; infer_instance

variable {E : Type*}

theorem reindex {F : Type*} {f : F → E} (hf : Function.Injective f) :
    (labels E).map (fun x i => x (f i)) = labels F :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => uniform) hf

/-- Replace a coordinate by a fresh independent label. -/
@[expose] def refresh (e : E) (p : ℝ × (E → ℝ)) : E → ℝ :=
  Function.update p.2 e p.1

theorem refresh_measurable (e : E) : Measurable (refresh e) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = e
  · subst i; simpa [refresh] using (measurable_fst (α := ℝ) (β := E → ℝ))
  · simpa [refresh, h, Function.comp_def] using (measurable_pi_apply i (X := fun _ : E => ℝ)).comp
      (measurable_snd (α := ℝ))

theorem refresh_law (e : E) :
    (uniform.prod (labels E)).map (refresh e) = labels E := by
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (refresh_measurable e) (.pi s.countable_toSet ht)]
  by_cases he : e ∈ s
  · have eq : refresh e ⁻¹' (s : Set E).pi t =
        t e ×ˢ ((s.erase e : Finset E) : Set E).pi t := by
      ext ⟨r,x⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase, refresh]
      exact ⟨fun h => ⟨by simpa using h e he, fun i hi => by
        simpa [hi.1] using h i hi.2⟩, fun h i hi => by
          by_cases h' : i = e
          · subst i; simpa using h.1
          · simpa [h'] using h.2 i ⟨h',hi⟩⟩
    rw [eq, Measure.prod_prod, labels, Measure.infinitePi_pi _ (fun i hi =>
      ht i (Finset.mem_of_mem_erase hi)), Finset.mul_prod_erase s (fun i => uniform (t i)) he]
  · have eq : refresh e ⁻¹' (s : Set E).pi t =
        (univ : Set ℝ) ×ˢ (s : Set E).pi t := by
      ext ⟨r,x⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, true_and, refresh]
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      have h : i ≠ e := by rintro rfl; contradiction
      simp [h]
    rw [eq, Measure.prod_prod, measure_univ, one_mul, labels, Measure.infinitePi_pi _ ht]

theorem low_box (s : Finset E) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (labels E).real ((s : Set E).pi fun _ => Iic r) = r ^ s.card := by
  have eq : Iic r ∩ Icc (0:ℝ) 1 = Icc 0 r := by
    ext x; simp; grind
  rw [Measure.real_def, labels, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
  simp [uniform, Measure.restrict_apply, measurableSet_Iic, eq, Real.volume_Icc, hr.1]

/-- Countable union bound in real probabilities with a summable majorant. -/
theorem union_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} {f : ℕ → ℝ} {a : ℝ} (hs : HasSum f a)
    (h : ∀ i, μ.real (A i) ≤ f i) : μ.real (⋃ i, A i) ≤ a := by
  have hp : ∀ i, 0 ≤ f i := fun i => measureReal_nonneg.trans (h i)
  apply ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' hs (fun s => Finset.sum_nonneg
    (fun i _ => hp i)))
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hp hs.summable]
  refine (measure_iUnion_le A).trans (tsum_le_tsum fun i => ?_)
  simpa [Measure.real_def] using ENNReal.ofReal_le_ofReal (h i)

/-- The integral in Theorem 1. -/
theorem integrated_bound {R : ℝ} (hR : 1 ≤ R) {p : ℝ → ℝ}
    (hm : Measurable p) (hp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (h : ∀ t ∈ Ioc 0 (1 / (2 * R)), 2 - (1 - R*t)⁻¹ ≤ p t) :
    1 / (4 * R) ≤ ∫ t, p t ∂uniform := by
  have hpos : 0 < R := by linarith
  let b := 1 / (2 * R)
  have hb : 0 < b := by unfold b; positivity
  have hb' : R * b = 1/2 := by unfold b; field_simp
  have hsub : Ioc 0 b ⊆ Icc (0:ℝ) 1 := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc le_rfl (by unfold b; rw [div_le_iff₀ (by positivity)]; linarith))
  have hi : IntegrableOn p (Icc 0 1) := by
    refine (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Icc])).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hp t).1] using (hp t).2
  have hc : ContinuousOn (fun t => (1-R*t)⁻¹) (Icc 0 b) := by
    refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀ ?_
    intro t ht
    change 1 - R * t ≠ 0
    linarith [mul_le_mul_of_nonneg_left ht.2 hpos.le]
  calc
    _ ≤ (1 - Real.log 2) / R := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith [mul_lt_mul_of_pos_right Real.log_two_lt_d9 hpos]
    _ = ∫ t in (0:ℝ)..b, 2 - (1 - R*t)⁻¹ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hc.intervalIntegrable_of_Icc hb.le), intervalIntegral.integral_const,
        intervalIntegral.integral_comp_mul_left (fun x : ℝ => (1 - x)⁻¹) hpos.ne',
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1,
        hb', mul_zero, integral_inv_of_pos (by norm_num) (by norm_num)]
      norm_num [smul_eq_mul, b]
      ring
    _ ≤ ∫ t in Ioc 0 b, p t := by
      rw [intervalIntegral.integral_of_le hb.le]
      exact setIntegral_mono_on ((continuousOn_const.sub hc).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (hi.mono_set hsub) measurableSet_Ioc h
    _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ fun t => (hp t).1)
      (ae_of_all _ fun _ => @hsub _)

/-- Conditioning on the distinguished edge via the product integral. -/
theorem survival {A : Set (E → ℝ)} (hA : MeasurableSet A) (e : E) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ t ∈ Ioc 0 (1 / (2 * R)),
      (labels E).real {x | refresh e (t,x) ∉ A} ≤ (1 - R*t)⁻¹ - 1) :
    1 / (4 * R) ≤ (labels E).real A := by
  have hB := hA.preimage (refresh_measurable e)
  rw [Measure.real_def, ← refresh_law e, Measure.map_apply (refresh_measurable e) hA,
    Measure.prod_apply hB, ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  refine integrated_bound hR (measurable_measure_prodMk_left hB).ennreal_toReal
    (fun t => ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩) ?_
  intro t ht
  have h' := h t ht
  change (labels E).real (Prod.mk t ⁻¹' (refresh e ⁻¹' A))ᶜ ≤ _ at h'
  rw [measureReal_compl (s := Prod.mk t ⁻¹' (refresh e ⁻¹' A)) (hB.preimage (by fun_prop)),
    probReal_univ] at h'
  unfold Measure.real at h'
  linarith

end SpanningForest
