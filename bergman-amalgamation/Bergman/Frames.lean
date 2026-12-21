module

public import Bergman.Bounds
public import Mathlib.Analysis.Matrix.PosDef

/-! §2.2. The frame polynomial, change of basis and global diagonal.
Writing the pencil as Q − rP, with r^k = −1, avoids a choice of ordering
of roots. Each factor is −r times P − r⁻¹Q and the product of those
scalars is 1. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Polynomial
open scoped Matrix ComplexOrder

variable {m k : ℕ}

def factors (k : ℕ) := (X ^ k + C (1 : ℂ)).roots

lemma factors_card (k : ℕ) : (factors k).card = k := by
  have h := Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (X ^ k + C (1 : ℂ)))
  exact h.symm.trans (Polynomial.natDegree_X_pow_add_C (n := k) (r := (1 : ℂ)))

lemma scalar_pencil (hk : k ≠ 0) (a b : ℂ) :
    ((factors k).map fun r => b - r*a).prod = a^k + b^k := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hk, Multiset.map_const', factors_card]
  have h (r : ℂ) : b - r*a = (b/a - r)*a := by rw [sub_mul, div_mul_cancel₀ _ ha]
  simp_rw [h]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, factors_card]
  unfold factors
  rw [← Splits.eval_eq_prod_roots_of_monic (IsAlgClosed.splits _) (monic_X_pow_add_C 1 hk) _, eval_add, eval_pow, eval_X, eval_C,
    div_pow, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ ha), one_mul, add_comm]

lemma polynomial_pencil (hk : k ≠ 0) (a b : ℂ[X]) :
    ((factors k).map fun r => b - C r * a).prod = a^k + b^k := by
  apply Polynomial.funext
  intro z
  simpa only [eval_multiset_prod, Multiset.map_map, Function.comp_def,
    eval_sub, eval_mul, eval_C, eval_add, eval_pow] using
    scalar_pencil hk (eval z a) (eval z b)

/-- Frame formula with P = AC* and Q = BD*. -/
def pencil (k : ℕ) (P Q : Mat m) : ℂ :=
  if k = 0 then ((1 : Mat m) + 1).det
  else ((factors k).map fun r => (Q - r • P).det).prod

/-- Both the graph case and the normalized diagonal are polynomials
in a single matrix. Evaluation is followed by the determinant, so the
target of the multiplicative map is commutative. -/
theorem pencil_eval (k : ℕ) (Y : Mat m) (a b : ℂ[X]) :
    pencil k (aeval Y a) (aeval Y b) = ((aeval Y a)^k + (aeval Y b)^k).det := by
  by_cases hk : k = 0
  · simp [hk, pencil]
  let F : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval Y).toMonoidHom
  have he := congrArg F (polynomial_pencil hk a b)
  rw [map_multiset_prod, Multiset.map_map] at he
  change ((factors k).map fun r => (aeval Y (b - C r * a)).det).prod =
    (aeval Y (a^k + b^k)).det at he
  simpa only [pencil, ite_eq_right hk, map_sub, map_mul, map_add, map_pow, aeval_C,
    Algebra.smul_def] using he

def chartKernel (k : ℕ) (z w : Mat m) := (1 + (z * wᴴ)^k).det

structure Frame (m : ℕ) where
  A : Mat m
  B : Mat m

def graphFrame (Z : Mat m) : Frame m := ⟨1,Z⟩
def changeFrame (E : Mat m) (V : Frame m) : Frame m := ⟨E * V.A, E * V.B⟩
def frameKernel (k : ℕ) (V W : Frame m) :=
  pencil k (V.A * W.Aᴴ) (V.B * W.Bᴴ)

theorem graph_formula (k : ℕ) (z w : Mat m) :
    frameKernel k (graphFrame z) (graphFrame w) = chartKernel k z w := by
  simpa [frameKernel, graphFrame, chartKernel] using
    pencil_eval k (z * wᴴ) (1 : ℂ[X]) X

theorem change_formula (k : ℕ) (E F : Mat m) (V W : Frame m) :
    frameKernel k (changeFrame E V) (changeFrame F W) =
      (E.det * star F.det)^k * frameKernel k V W := by
  by_cases hk : k = 0
  · simp [frameKernel, pencil, hk]
  have h (r : ℂ) :
      ((E * V.B) * (F * W.B)ᴴ - r • ((E * V.A) * (F * W.A)ᴴ)).det =
      E.det * star F.det * (V.B * W.Bᴴ - r • (V.A * W.Aᴴ)).det := by
    have eq : (E * V.B) * (F * W.B)ᴴ - r • ((E * V.A) * (F * W.A)ᴴ) =
        E * (V.B * W.Bᴴ - r • (V.A * W.Aᴴ)) * Fᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [eq, det_mul, det_mul, det_conjTranspose]
    ring
  simp only [frameKernel, changeFrame, pencil, ite_eq_right hk, h]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, factors_card]

/-- Valid on the entire real line, so no eigenvalue upper bound is needed. -/
lemma scalar_diagonal_pos (t : ℝ) (k : ℕ) : 0 < (1-t)^k + t^k := by
  rcases Nat.even_or_odd k with he | ho
  · by_cases ht : 0 < t
    · exact add_pos_of_nonneg_of_pos (he.pow_nonneg _) (pow_pos ht _)
    · exact add_pos_of_pos_of_nonneg (pow_pos (by linarith : 0 < 1-t) _) (he.pow_nonneg _)
  · have h : (-t)^k < (1-t)^k := ho.strictMono_pow (by linarith : -t < 1-t)
    rw [ho.neg_pow] at h
    linarith

open scoped Matrix.Norms.L2Operator in
lemma normalized_pos (P Q : Mat m) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (h : P + Q = 1) (k : ℕ) : 0 < pencil k P Q := by
  have he : pencil k P Q = (P^k + Q^k).det := by
    have e := pencil_eval k Q (1-X : ℂ[X]) X
    simpa only [map_sub, map_one, aeval_X, show 1 - Q = P from sub_eq_iff_eq_add.mpr h.symm]
      using e
  rw [he]
  apply lt_of_le_of_ne ((hp.pow k).add (hq.pow k)).det_nonneg
  symm
  cases m with
  | zero => simp
  | succ m =>
    apply IsUnit.ne_zero
    rw [← Matrix.isUnit_iff_isUnit_det, ← spectrum.zero_notMem_iff ℂ]
    have eval : P^k + Q^k = aeval Q ((1-X)^k + X^k : ℂ[X]) := by
      simp only [map_add, map_pow, map_sub, map_one, aeval_X,
        show 1 - Q = P from sub_eq_iff_eq_add.mpr h.symm]
    rw [eval, spectrum.map_polynomial_aeval, hq.isHermitian.spectrum_eq_image_range]
    rintro ⟨_,⟨t,_,rfl⟩,ht⟩
    simp only [RCLike.ofReal_eq_complex_ofReal, eval_add, eval_pow, eval_sub, eval_one,
      eval_X] at ht
    have bad : (((1-t)^k + t^k : ℝ) : ℂ) = 0 := by push_cast; exact ht
    exact (scalar_diagonal_pos t k).ne' (Complex.ofReal_eq_zero.mp bad)

def Normalized (V : Frame m) := V.A * V.Aᴴ + V.B * V.Bᴴ = 1
def FullFrame (V : Frame m) :=
  ∃ E : Mat m, E.det ≠ 0 ∧ Normalized (changeFrame E V)

theorem frame_positive (V : Frame m) (hv : FullFrame V) (k : ℕ) :
    0 < (frameKernel k V V).re ∧ (frameKernel k V V).im = 0 := by
  obtain ⟨E,he,h⟩ := hv
  have hp : 0 < frameKernel k (changeFrame E V) (changeFrame E V) :=
    normalized_pos _ _ (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _) h k
  rw [change_formula, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow,
    Complex.pos_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hp
  have hd := pow_pos (Complex.normSq_pos.mpr he) k
  exact ⟨pos_of_mul_pos_right hp.1 hd.le, (mul_eq_zero.mp hp.2.symm).resolve_left hd.ne'⟩

end Bergman
