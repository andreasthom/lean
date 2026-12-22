module
public import Bergman.Forms
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! §2.2. The Levi form on a complex line is one quarter of the real
Laplacian. We use its sign, so we keep the factor four throughout. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix Filter Topology Set InnerProductSpace Laplacian
open scoped Matrix ComplexOrder

/-- The second derivative test in the direction v at a minimum. -/
lemma second_nonneg {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hm : IsLocalMin f 0) (v : ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ f) 0 v v := by
  let l := fun t : ℝ => t • v
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using (hasDerivAt_id' t).smul_const v
  have l0 : l 0 = 0 := zero_smul _ _
  have tl : Tendsto l (𝓝 0) (𝓝 0) := l0 ▸ (dl 0).continuousAt.tendsto
  let g := fun t => fderiv ℝ f (l t) v
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' : HasDerivAt g (fderiv ℝ (fderiv ℝ f) 0 v v) 0 := by
    have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v (0 : ℂ))
    have hh₀ : HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ f 0).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) 0).flip v) (l 0) := by rw [l0]; exact hh
    have hh' := hh₀.comp_hasDerivAt 0 (dl 0)
    simpa [g, Function.comp_def] using hh'
  have hg : g 0 = 0 := by simp [g, l0, hm.fderiv_eq_zero]
  by_contra! h
  have hn := hd'.tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  have he : ∀ᶠ t : ℝ in 𝓝 0, f 0 ≤ f (l t) ∧ HasDerivAt (f ∘ l) (g t) t := by
    filter_upwards [tl.eventually (show ∀ᶠ z in 𝓝 (0 : ℂ), f 0 ≤ f z from hm),
      tl.eventually (hf.eventually (by simp))] with t ht ht'
    exact ⟨ht,(ht'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ (dl t)⟩
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (he.and (eventually_nhdsWithin_iff.mp hn))
  obtain ⟨x,hx,hxb⟩ := exists_between hb
  have hs (t) (ht : t ∈ Icc 0 x) := hab (show t ∈ Ioo a b from
    ⟨ha.trans_le ht.1,ht.2.trans_lt hxb⟩)
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope (f ∘ l) g hx
    (fun t ht => (hs t ht).1.2.continuousAt.continuousWithinAt)
    (fun t ht => (hs t (Ioo_subset_Icc_self ht)).1.2)
  have hh := (hs c (Ioo_subset_Icc_self hc)).2 hc.1
  change c⁻¹ • (g (0+c) - g 0) < (0 : ℝ) at hh
  simp only [zero_add, hg, sub_zero, smul_eq_mul, hc', Function.comp_apply, l0] at hh
  exact hh.not_ge (mul_nonneg (inv_nonneg.mpr hc.1.le)
    (div_nonneg (sub_nonneg.mpr (hs x ⟨hx.le,le_rfl⟩).1.1) hx.le))

lemma laplacian_min {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hm : IsLocalMin f 0) :
    0 ≤ Δ f 0 := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  exact add_nonneg (second_nonneg hf hm 1) (second_nonneg hf hm Complex.I)

variable {m : ℕ}

/-- The logarithmic gap from §2.2 with the constant term suppressed. -/
lemma frame_min (k : ℕ) (hk : k ≠ 0) (V W : Frame m) (hv : FullFrame V) :
    IsLocalMin (fun z => potential (frameKernel k) V W z -
      Real.log (‖frameKernel k (shift V W z) V‖^2)) 0 := by
  have hp := (frame_positive V hv k).1
  have he : ‖frameKernel k V V‖ = (frameKernel k V V).re := by
    have hr : frameKernel k V V = ((frameKernel k V V).re : ℂ) :=
      Complex.ext (by simp) (by simp [(frame_positive V hv k).2])
    conv_lhs => rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have h0 : frameKernel k (shift V W 0) V ≠ 0 := by
    rw [shift_zero, ← norm_ne_zero_iff, he]
    exact hp.ne'
  filter_upwards [(biform_polar (frame_biform k hk) V W).continuousAt.eventually_ne h0] with z hz
  have h := frame_cs k (shift V W z) V
  have hpz := pow_pos (norm_pos_iff.mpr hz) 2
  have hl := Real.log_le_log hpz h
  rw [Real.log_mul (pos_of_mul_pos_left (hpz.trans_le h) hp.le).ne' hp.ne'] at hl
  simp only [potential, shift_zero, he, Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  linarith

theorem semipositive (k : ℕ) (hk : k ≠ 0) (V W : Frame m) (hv : FullFrame V) :
    0 ≤ curvature (frameKernel k) V W := by
  let f := fun z => frameKernel k (shift V W z) V
  have hf : f 0 ≠ 0 := by
    simp only [f,shift_zero]
    exact fun h => (frame_positive V hv k).1.ne' (by simp [h])
  have ha := (biform_polar (frame_biform k hk) V W).harmonicAt_log_norm hf
  have hh : HarmonicAt (fun z => Real.log (‖f z‖^2)) 0 := by
    convert ha.add ha using 1
    ext z
    simp [Real.log_pow, f, two_mul]
  have hp : ContDiffAt ℝ 2 (potential (frameKernel k) V W) 0 :=
    (biform_smooth (frame_biform k hk) V W).log (by simp [(frame_positive V hv k).1.ne'])
  have h := laplacian_min (hp.sub hh.1) (frame_min k hk V W hv)
  change 0 ≤ Δ (potential (frameKernel k) V W - fun z => Real.log (‖f z‖^2)) 0 at h
  rw [hp.laplacian_sub hh.1, hh.2.eq_of_nhds, Pi.zero_apply, sub_zero] at h
  exact h

end Bergman
