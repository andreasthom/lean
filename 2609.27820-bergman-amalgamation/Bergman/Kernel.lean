module

public import CatlinDAngelo.Grassmannian
public import Bergman.Curvature

/-! Product estimates and the positive-type conclusion of §2. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix
open scoped Matrix ComplexOrder

variable {m s : ℕ}

def PositiveType (f : U m → ℂ) : Prop :=
  ∀ (r : ℕ) (g : Fin r → U m),
    (Matrix.of fun i j => f (g i * (g j)⁻¹)).PosSemidef

lemma positive_of_squares {X : Type} (K : X → X → ℂ) (h : Squares K)
    (graph : U m → X) (f : U m → ℂ)
    (hf : ∀ u v, f (u * v⁻¹) = K (graph u) (graph v)) : PositiveType f := by
  obtain ⟨d,a,ha⟩ := h
  intro r g
  let M : Matrix (Fin r) (Fin d) ℂ := Matrix.of fun i l => a (graph (g i)) l
  have he : (Matrix.of fun i j => f (g i * (g j)⁻¹)) = M * Mᴴ := by
    ext i j
    simp only [Matrix.of_apply, hf, ha, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose M

def productKernel (k : Fin s → ℕ) (V W : Frame m) := ∏ j, frameKernel (k j) V W

lemma product_diag (k : Fin s → ℕ) (V : Frame m) :
    (productKernel k V V).re = ∏ j, (frameKernel (k j) V V).re := by
  have h (j : Fin s) : frameKernel (k j) V V = ((frameKernel (k j) V V).re : ℂ) := by
    apply Complex.ext
    · simp
    · exact (Complex.nonneg_iff.mp (frame_nonneg _ _)).2.symm
  unfold productKernel
  rw [Finset.prod_congr rfl (fun j _ => h j), ← Complex.ofReal_prod, Complex.ofReal_re]

lemma strict_product {I : Type} [Fintype I] (f : I → ℝ)
    (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) (j : I) (hj : f j < 1) :
    (∏ i, f i) < 1 := by
  classical
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (h₀ j)
    (Finset.prod_le_one₀ (fun i _ => h₀ i) (fun i _ => h₁ i))) hj

lemma product_strict (emb : PluckerEmbedding m) (k : Fin s → ℕ) (hk : ∃ j, k j = 1) (V W : Frame m)
    (hv : FullFrame V) (hw : FullFrame W) (hne : ¬ SamePlane V W) :
    ‖productKernel k V W‖^2 < (productKernel k V V).re * (productKernel k W W).re := by
  let f (i : Fin s) := ‖frameKernel (k i) V W‖^2
  let g (i : Fin s) := (frameKernel (k i) V V).re * (frameKernel (k i) W W).re
  have hg (i) : 0 < g i := mul_pos (frame_positive V hv _).1 (frame_positive W hw _).1
  obtain ⟨j,hj⟩ := hk
  have hs : f j < g j := by
    refine lt_of_le_of_ne (frame_cs _ _ _) ?_
    unfold f g
    rw [hj]
    exact fun h => hne (plucker_equality emb V W hv hw h)
  have he := strict_product (fun i => f i / g i)
    (fun i => div_nonneg (sq_nonneg _) (hg i).le)
    (fun i => (div_le_one (hg i)).mpr (frame_cs _ _ _)) j ((div_lt_one (hg j)).mpr hs)
  rw [Finset.prod_div_distrib, div_lt_one (Finset.prod_pos fun i _ => hg i)] at he
  rw [product_diag, product_diag, productKernel, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact he

open InnerProductSpace Laplacian Filter Topology

/-- The Fubini–Study form pulled back by the Plücker embedding is positive. -/
def FubiniStudy (m : ℕ) : Prop :=
  ∀ (V W : Frame m), Normalized V → rows W * (rows V)ᴴ = 0 → rows W ≠ 0 →
    0 < Δ (fun z => Real.log (‖pluckerVector (shift V W z)‖^2)) 0

lemma plucker_curvature (fs : FubiniStudy m) : PositiveCurvature (frameKernel (m := m) 1) := by
  intro V W hv hw hn
  unfold curvature potential
  simp only [plucker_diag]
  exact fs V W hv hw hn

lemma product_biform (k : Fin s → ℕ) (hp : ∀ i, k i ≠ 0) :
    Biform (∑ i, k i) (productKernel (m := m) k) := by
  have h (t : Finset (Fin s)) :
      Biform (∑ i ∈ t, k i) (fun V W : Frame m => ∏ i ∈ t, frameKernel (k i) V W) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Biform.one (m := m))
    | @insert a t ha ih =>
      simpa only [Finset.sum_insert ha, Finset.prod_insert ha] using
        (frame_biform (k a) (hp a)).mul ih
  exact h Finset.univ

lemma product_change (k : Fin s → ℕ) (E F : Mat m) (V W : Frame m) :
    productKernel k (changeFrame E V) (changeFrame F W) =
      (E.det * star F.det)^(∑ i, k i) * productKernel k V W := by
  simp only [productKernel, change_formula, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma laplacian_sum {ι : Type} (t : Finset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) : Δ (∑ i ∈ t, f i) 0 = ∑ i ∈ t, Δ (f i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  | @insert a t ha ih =>
    have h : ContDiffAt ℝ 2 (∑ i ∈ t, f i) 0 := by
      convert (ContDiffAt.sum (s := t) (f := f) fun i _ => hf i) using 1
      ext z
      simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (hf a).laplacian_add h, ih]

lemma product_curvature (k : Fin s → ℕ) (hp : ∀ i, k i ≠ 0) (V W : Frame m)
    (hv : FullFrame V) : curvature (productKernel k) V W =
      ∑ i, curvature (frameKernel (k i)) V W := by
  let f (i : Fin s) := potential (frameKernel (k i)) V W
  have hs (i) := biform_smooth (frame_biform (k i) (hp i)) V W
  have hn (i) : (frameKernel (k i) (shift V W 0) (shift V W 0)).re ≠ 0 := by
    rw [shift_zero]
    exact (frame_positive V hv _).1.ne'
  have he : potential (productKernel k) V W =ᶠ[𝓝 0] ∑ i, f i := by
    have hu : ∀ᶠ z : ℂ in 𝓝 0, ∀ i, (frameKernel (k i) (shift V W z) (shift V W z)).re ≠ 0 :=
      eventually_all.mpr fun i => (hs i).continuousAt.eventually_ne (hn i)
    filter_upwards [hu] with z hz
    rw [potential, product_diag, Real.log_prod (fun i _ => hz i), Finset.sum_apply]
    rfl
  exact (laplacian_congr_nhds he).eq_of_nhds.trans (laplacian_sum _ f (fun i => (hs i).log (hn i)))

lemma product_positive (fs : FubiniStudy m) (k : Fin s → ℕ)
    (hp : ∀ i, k i ≠ 0) (hk : ∃ i, k i = 1) :
    PositiveCurvature (productKernel (m := m) k) := by
  intro V W hv hw hn
  have h : FullFrame V := ⟨1,by simp,by simpa [changeFrame] using hv⟩
  rw [product_curvature k hp V W h]
  obtain ⟨i,hi⟩ := hk
  apply Finset.sum_pos' (fun j _ => semipositive _ (hp j) V W h)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [hi]
  exact plucker_curvature fs V W hv hw hn

/-- Apply the Grassmannian case of Catlin–D’Angelo to the product kernel
and restrict the resulting square decomposition to unitary graphs. -/
theorem eventual_positive_type (emb : PluckerEmbedding m) (fs : FubiniStudy m)
    (cd : CatlinDAngelo.Grassmannian.eventualHermitianSquares m)
    (k : Fin s → ℕ) (hp : ∀ i, k i ≠ 0) (hk : ∃ j, k j = 1) :
    ∃ N : ℕ, ∀ n ≥ N, PositiveType (fun u : U m => Q k u ^ n) := by
  have diag (V : Frame m) (hv : FullFrame V) : 0 < (productKernel k V V).re := by
    rw [product_diag]
    exact Finset.prod_pos fun i _ => (frame_positive _ hv _).1
  have herm (V W : Frame m) : star (productKernel k V W) = productKernel k W V := by
    change (starRingEnd ℂ) (∏ j, frameKernel (k j) V W) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => frame_hermitian _ (hp j) V W
  obtain ⟨N,hN⟩ := cd _ _ (product_biform k hp) herm (product_change k) diag
    (product_strict emb k hk) (product_positive fs k hp hk)
  refine ⟨N, fun n hn => positive_of_squares _ (hN n hn) (fun u => u.val) _ ?_⟩
  intro u v
  simp only [Q, productKernel, graph_formula, chartKernel, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose]

end Bergman
