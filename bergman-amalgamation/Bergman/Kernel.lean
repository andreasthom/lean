module

public import Bergman.Quadratic

/-! Product estimates and the positive-type conclusion of §2. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix
open scoped Matrix ComplexOrder

variable {m s : ℕ}

def PositiveType (f : U m → ℂ) : Prop :=
  ∀ (r : ℕ) (g : Fin r → U m),
    (Matrix.of fun i j => f (g i * (g j)⁻¹)).PosSemidef

def Squares {X : Type} (K : X → X → ℂ) : Prop :=
  ∃ r : ℕ, ∃ a : X → Fin r → ℂ, ∀ x y, K x y = ∑ l, a x l * star (a y l)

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

lemma product_quadratic (k : Fin s → ℕ) (hk : ∃ j, k j = 1) :
    QuadraticSeparation (productKernel (m := m) k) := by
  intro V W hv hw hn
  obtain ⟨j,hj⟩ := hk
  obtain ⟨c,hc,h⟩ := plucker_quadratic V W hv hw hn
  refine ⟨c,hc,fun t => ?_⟩
  let Y := shift V W t
  let f (i : Fin s) := ‖frameKernel (k i) V Y‖^2
  let g (i : Fin s) := (frameKernel (k i) V V).re * (frameKernel (k i) Y Y).re
  have h0 (i) : 0 ≤ f i := sq_nonneg _
  have h1 (i) : f i ≤ g i := frame_cs _ _ _
  have h2 : (1 + ‖t‖^2 * c) * f j ≤ g j := by
    unfold f g
    rw [hj]
    exact h t
  rw [product_diag, product_diag, productKernel, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  change _ * (∏ i, f i) ≤ ∏ i, g i
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ j), ← mul_assoc]
  exact mul_le_mul h2 (Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => h1 i))
    (Finset.prod_nonneg (fun i _ => h0 i)) ((h0 j).trans (h1 j))

lemma product_strict (k : Fin s → ℕ) (hk : ∃ j, k j = 1) (V W : Frame m)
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
    exact fun h => hne (plucker_equality V W hv hw h)
  have he := strict_product (fun i => f i / g i)
    (fun i => div_nonneg (sq_nonneg _) (hg i).le)
    (fun i => (div_le_one (hg i)).mpr (frame_cs _ _ _)) j ((div_lt_one (hg j)).mpr hs)
  rw [Finset.prod_div_distrib, div_lt_one (Finset.prod_pos fun i _ => hg i)] at he
  rw [product_diag, product_diag, productKernel, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact he

/-- The remaining analytic input in frame coordinates. The third condition
uses a quantitative bound along every nonzero horizontal complex line.
Only the restriction of the resulting Hermitian squares to graphs is needed. -/
def CatlinDAngelo (m : ℕ) : Prop :=
  ∀ {s : ℕ} (k : Fin s → ℕ),
    (∀ V : Frame m, FullFrame V → 0 < (productKernel k V V).re) →
    (∀ V W : Frame m, FullFrame V → FullFrame W → ¬ SamePlane V W →
      ‖productKernel k V W‖^2 < (productKernel k V V).re * (productKernel k W W).re) →
    QuadraticSeparation (productKernel (m := m) k) →
    ∃ N : ℕ, ∀ n ≥ N, Squares (fun z w : Mat m =>
      productKernel k (graphFrame z) (graphFrame w) ^ n)

/-- All three conditions of the analytic implication follow from the
binomial list having a weight-one factor. -/
theorem eventual_positive_type (cd : CatlinDAngelo m) (k : Fin s → ℕ) (hk : ∃ j, k j = 1) :
    ∃ N : ℕ, ∀ n ≥ N, PositiveType (fun u : U m => Q k u ^ n) := by
  have diag (V : Frame m) (hv : FullFrame V) : 0 < (productKernel k V V).re := by
    rw [product_diag]
    exact Finset.prod_pos fun i _ => (frame_positive _ hv _).1
  obtain ⟨N,hN⟩ := cd k diag (product_strict k hk) (product_quadratic k hk)
  refine ⟨N, fun n hn => positive_of_squares _ (hN n hn) (fun u => u.val) _ ?_⟩
  intro u v
  simp only [Q, productKernel, graph_formula, chartKernel, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose]

end Bergman
