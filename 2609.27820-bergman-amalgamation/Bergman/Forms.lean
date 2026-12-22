module
public import Bergman.Minors
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! §2.2. Products of sesquilinear forms in Plücker coordinates. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix Plucker InnerProductSpace
open scoped Matrix ComplexOrder InnerProductSpace
variable {m : ℕ}

lemma frame_biform (k : ℕ) (hk : k ≠ 0) : Biform k (frameKernel (m := m) k) := by
  have h (s : Multiset ℂ) :
      Biform s.card (fun V W : Frame m => (s.map fun r => factor r V W).prod) := by
    induction s using Multiset.induction_on with
    | empty => simpa using (Biform.one (m := m))
    | @cons r s ih =>
      have hf : Biform 1 (factor (m := m) r) := by
        rw [show factor (m := m) r = _ from funext fun V => funext (factor_minors r V)]
        exact Biform.linear _
      simpa only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, add_comm 1] using hf.mul ih
  unfold frameKernel pencil
  simpa only [factors_card, factor, ite_eq_right hk] using h (factors k)

def pluckerVector (V : Frame m) : EuclideanSpace ℂ (Minor m) := WithLp.toLp 2 (minor V)

lemma plucker_inner (V W : Frame m) :
    frameKernel 1 V W = ⟪pluckerVector W, pluckerVector V⟫_ℂ := by
  rw [plucker, EuclideanSpace.inner_eq_star_dotProduct]
  have h := cauchy_binet (wide V) (wide W)
  conv_lhs at h => rw [wide, wide, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact h

lemma plucker_diag (V : Frame m) :
    (frameKernel 1 V V).re = ‖pluckerVector V‖^2 := by
  rw [plucker_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Injectivity of the classical Plücker embedding. -/
def PluckerEmbedding (m : ℕ) : Prop :=
  ∀ (V W : Frame m), FullFrame V → FullFrame W → ∀ r : ℂ, r ≠ 0 →
    pluckerVector V = r • pluckerVector W → SamePlane V W

lemma plucker_equality (emb : PluckerEmbedding m) (V W : Frame m)
    (hv : FullFrame V) (hw : FullFrame W)
    (h : ‖frameKernel 1 V W‖^2 = (frameKernel 1 V V).re * (frameKernel 1 W W).re) :
    SamePlane V W := by
  have hn (X : Frame m) (hx : FullFrame X) : pluckerVector X ≠ 0 := by
    have hp := (frame_positive X hx 1).1
    rw [plucker_diag] at hp
    intro he
    simp [he] at hp
  rw [plucker_inner, plucker_diag, plucker_diag, mul_comm, ← mul_pow] at h
  obtain ⟨r, hr, he⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) (hn W hw) (hn V hv)).mp
    ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h)
  exact emb V W hv hw r hr he

@[simp] lemma shift_zero (V W : Frame m) : shift V W 0 = V := by simp [shift]

lemma minor_analytic (V W : Frame m) (t : Minor m) :
    AnalyticAt ℂ (fun z => minor (shift V W z) t) 0 := by
  simp only [minor, wide, submatrix_apply, det_apply', rows]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  cases finSumFinEquiv.symm (Set.powersetCard.ofFinEmbEquiv.symm t i) <;> simp [shift] <;> fun_prop

lemma biform_polar {K : Kernel m} {k} (h : Biform k K) (V W : Frame m) :
    AnalyticAt ℂ (fun z => K (shift V W z) V) 0 := by
  induction h with
  | one => exact analyticAt_const
  | linear a =>
    exact Finset.analyticAt_fun_sum _ fun t _ =>
      (analyticAt_const.mul (minor_analytic V W t)).mul analyticAt_const
  | mul _ _ h g => exact h.mul g

lemma biform_smooth {K : Kernel m} {k} (h : Biform k K) (V W : Frame m) :
    ContDiffAt ℝ 2 (fun z => (K (shift V W z) (shift V W z)).re) 0 := by
  apply Complex.reCLM.contDiff.contDiffAt.comp (f := fun z => K (shift V W z) (shift V W z))
  induction h with
  | one => exact contDiffAt_const
  | linear a =>
    apply ContDiffAt.sum
    intro t _
    have ht : ContDiffAt ℝ 2 (fun z => minor (shift V W z) t) 0 :=
      ((minor_analytic V W t).contDiffAt).restrict_scalars ℝ
    exact (contDiffAt_const.mul ht).mul (Complex.conjCLE.contDiff.contDiffAt.comp _ ht)
  | mul _ _ h g => exact h.mul g

end Bergman
