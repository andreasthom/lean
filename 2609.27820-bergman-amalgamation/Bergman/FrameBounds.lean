module

public import Bergman.Plucker
public import Bergman.Schatten
public import Bergman.Exterior
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! Extend the graph estimate to arbitrary pairs of frames, including
singular ones, by perturbing each first block by a scalar matrix. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix
open scoped Matrix ComplexOrder

variable {m : ℕ}

lemma chart_cs (k : ℕ) (z w : Mat m) :
    ‖chartKernel k z w‖^2 ≤ (chartKernel k z z).re * (chartKernel k w w).re := by
  let ext := totalExterior m
  have eval (a b : Mat m) :
      chartKernel k a b = ((ext.E a * (ext.E b)ᴴ)^k).trace := by
    rw [chartKernel, ← ext.trace, map_pow, map_mul, ext.adj]
  rw [eval, eval, eval]
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h, pow_two]
  · exact schatten_holder _ _ k h

namespace Perturb

def move (V : Frame m) (t : ℂ) : Frame m :=
  ⟨algebraMap ℂ (Mat m) t - (-V.A), V.B⟩

lemma zero (V : Frame m) : move V 0 = V := by simp [move]

lemma graph (V : Frame m) (h : IsUnit V.A) :
    ∃ z, V = changeFrame V.A (graphFrame z) := by
  refine ⟨V.A⁻¹ * V.B, ?_⟩
  simp [changeFrame, graphFrame, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv V.A ((Matrix.isUnit_iff_isUnit_det V.A).mp h)]

lemma dense (V : Frame m) (p : Frame m → Prop)
    (hc : IsClosed {t : ℂ | p (move V t)}) (hp : ∀ X, IsUnit X.A → p X) : p V := by
  have hd := (-V.A).finite_spectrum.countable.dense_compl ℂ
  have hx : (spectrum ℂ (-V.A))ᶜ ⊆ {t : ℂ | p (move V t)} :=
    fun t ht => hp _ (spectrum.notMem_iff.mp ht)
  have hz : p (move V 0) := closure_minimal hx hc (hd 0)
  rwa [zero] at hz

lemma cont {Y : Type} [TopologicalSpace Y] (k : ℕ) (V W : Frame m)
    {u v : Y → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => frameKernel k (move V (u t)) (move W (v t))) := by
  have c (A : Mat m) {f : Y → ℂ} (hf : Continuous f) :
      Continuous fun t => algebraMap ℂ (Mat m) (f t) - (-A) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (hf.smul continuous_const).sub continuous_const
  unfold frameKernel pencil move
  split
  · exact continuous_const
  · apply continuous_multiset_prod
    intro r _
    exact ((continuous_const (y := V.B * W.Bᴴ)).sub ((continuous_const (y := r)).smul
      ((c V.A hu).matrix_mul (c W.A hv).matrix_conjTranspose))).matrix_det

lemma diag (k : ℕ) (A z : Mat m) :
    frameKernel k (changeFrame A (graphFrame z)) (changeFrame A (graphFrame z)) =
    ((‖A.det‖^2 : ℝ) : ℂ)^k * chartKernel k z z := by
  rw [change_formula, graph_formula, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

lemma bound (k : ℕ) (A B z w : Mat m) :
    ‖frameKernel k (changeFrame A (graphFrame z)) (changeFrame B (graphFrame w))‖^2 ≤
    (frameKernel k (changeFrame A (graphFrame z)) (changeFrame A (graphFrame z))).re *
    (frameKernel k (changeFrame B (graphFrame w)) (changeFrame B (graphFrame w))).re := by
  rw [diag, diag, change_formula, graph_formula, norm_mul, norm_pow, norm_mul, norm_star,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  calc
    _ ≤ (‖A.det‖^2)^k * (‖B.det‖^2)^k *
        ((chartKernel k z z).re * (chartKernel k w w).re) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (chart_cs k z w) (by positivity))
      exact le_of_eq (by ring)
    _ = _ := by ring

end Perturb

open Perturb in
theorem frame_cs (k : ℕ) (V W : Frame m) :
    ‖frameKernel k V W‖^2 ≤ (frameKernel k V V).re * (frameKernel k W W).re := by
  refine Perturb.dense V (fun X => ‖frameKernel k X W‖^2 ≤
    (frameKernel k X X).re * (frameKernel k W W).re) ?_ ?_
  · have h := cont k V W continuous_id (continuous_const (y := (0 : ℂ)))
    simp only [id_eq, zero] at h
    exact isClosed_le (h.norm.pow 2) ((cont k V V continuous_id continuous_id).re.mul
      continuous_const)
  intro X hx
  refine Perturb.dense W (fun Y => ‖frameKernel k X Y‖^2 ≤
    (frameKernel k X X).re * (frameKernel k Y Y).re) ?_ ?_
  · have h := cont k X W (continuous_const (y := (0 : ℂ))) continuous_id
    simp only [id_eq, zero] at h
    exact isClosed_le (h.norm.pow 2) (continuous_const.mul
      (cont k W W continuous_id continuous_id).re)
  intro Y hy
  obtain ⟨z,hz⟩ := Perturb.graph X hx
  obtain ⟨w,hw⟩ := Perturb.graph Y hy
  rw [hz,hw]
  exact Perturb.bound _ _ _ _ _

theorem frame_nonneg (k : ℕ) (V : Frame m) : 0 ≤ frameKernel k V V := by
  refine Perturb.dense V (fun X => 0 ≤ frameKernel k X X) ?_ ?_
  · exact isClosed_le continuous_const (Perturb.cont k V V continuous_id continuous_id)
  intro X hx
  obtain ⟨z,hz⟩ := Perturb.graph X hx
  rw [hz, Perturb.diag]
  exact mul_nonneg (pow_nonneg (by simp [Complex.nonneg_iff]) _)
    (Matrix.PosSemidef.one.add ((posSemidef_self_mul_conjTranspose z).pow k)).det_nonneg

end Bergman
