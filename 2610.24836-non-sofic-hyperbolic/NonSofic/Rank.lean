/-
Adapted from OpenAI, family 252, MatrixRank.lean (Apache-2.0).
Selected and ported to the module system for Sandhu–Thom. See NOTICE.
-/
module
public import Mathlib
@[expose] public section
namespace OAI

namespace Release075

universe u v

open scoped BigOperators

theorem det_abs_le_prod_row_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
  have hmat : b.toBasis.toMatrix v = A.transpose := by
    ext i j
    simp [Module.Basis.toMatrix_apply, b, v, Matrix.transpose_apply]
  simpa [Module.Basis.det_apply, hmat, Matrix.det_transpose, v] using h

/-- A matrix has a spanning independent subset of its rows, with the expected size. -/
theorem exists_row_basis {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (M : Matrix ι κ K) :
    ∃ S : Finset ι, S.card = M.rank ∧
      LinearIndependent K (fun i : S => M i.val) ∧
      ∀ i, ∃ c : S → K, M i = ∑ j : S, c j • M j.val := by
  classical
  obtain ⟨T, _, _, hspan, hlin⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K M.row) (Set.empty_subset (Set.univ : Set ι))
  let S := T.toFinset
  have hS : (S : Set ι) = T := Set.coe_toFinset T
  have hlinS : LinearIndepOn K M.row (S : Set ι) := by rw [hS]; exact hlin
  have hrange : Set.range (fun i : S => M.row i.val) = M.row '' (S : Set ι) := by
    ext x
    simp
  have hsp : Submodule.span K (Set.range (fun i : S => M.row i.val)) =
      Submodule.span K (Set.range M.row) := by
    rw [hrange]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr
      rw [hS]
      simpa only [Set.image_univ] using hspan
  refine ⟨S, ?_, hlinS, ?_⟩
  · rw [← M.finrank_span_range_row, ← hsp]
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using (finrank_span_eq_card hlinS).symm
  · intro i
    have hi : M.row i ∈ Submodule.span K (Set.range (fun j : S => M.row j.val)) := by
      rw [hsp]
      exact Submodule.subset_span (Set.mem_range_self i)
    rcases (Submodule.mem_span_range_iff_exists_fun K).mp hi with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

/-- Factoring a common divisor from all rows outside a specified set. -/
theorem pow_sub_card_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (S : Finset ι) (q : ℤ)
    (h : ∀ i, i ∉ S → ∀ j, q ∣ A i j) :
    q ^ (Fintype.card ι - S.card) ∣ A.det := by
  classical
  have hd : ∀ i j, (if i ∈ S then (1 : ℤ) else q) ∣ A i j := by
    intro i j
    split_ifs with hi
    · exact one_dvd _
    · exact h i hi j
  choose B hB using hd
  have hA : A = Matrix.of (fun i j => (if i ∈ S then (1 : ℤ) else q) * B i j) := by
    ext i j
    exact hB i j
  have hprod : (∏ i : ι, if i ∈ S then (1 : ℤ) else q) =
      q ^ (Fintype.card ι - S.card) := by
    simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ S)
    have hfilter : Finset.univ.filter (· ∈ S) = S := by ext; simp
    rw [hfilter, Finset.card_univ] at hcard
    omega
  refine ⟨Matrix.det (Matrix.of B), ?_⟩
  rw [hA]
  simpa only [hprod, Matrix.of_apply] using Matrix.det_mul_column (fun i => if i ∈ S then (1 : ℤ) else q) (Matrix.of B)

/-- The integral determinant detects the rank lost in reduction modulo a prime. -/
theorem pow_card_sub_rank_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (q : ℕ) [Fact q.Prime] :
    (q : ℤ) ^ (Fintype.card ι - (A.map (Int.cast : ℤ → ZMod q)).rank) ∣ A.det := by
  classical
  let M : Matrix ι ι (ZMod q) := A.map Int.cast
  obtain ⟨S, hScard, _, hspan⟩ := exists_row_basis M
  choose c hc using hspan
  let C : Matrix ι ι ℤ := fun i j =>
    if i ∈ S then 0 else if hj : j ∈ S then (c i ⟨j, hj⟩).cast else 0
  have hCC : C * C = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ S
    · simp [C, hk]
    · by_cases hi : i ∈ S <;> simp [C, hi, hk]
  have hunit : IsUnit (1 - C).det := by
    apply isUnit_iff_dvd_one.mpr
    refine ⟨(1 + C).det, ?_⟩
    rw [← Matrix.det_mul]
    have hinv : (1 - C) * (1 + C) = 1 := by
      simp [mul_add, sub_mul, hCC]
    rw [hinv, Matrix.det_one]
  have hdiv : ∀ i, i ∉ S → ∀ j, (q : ℤ) ∣ ((1 - C) * A) i j := by
    intro i hi j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [sub_mul, one_mul]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    apply sub_eq_zero.mpr
    have hrestrict : (∑ k : ι, (C i k : ZMod q) * (A k j : ZMod q)) =
        ∑ k ∈ S, (C i k : ZMod q) * (A k j : ZMod q) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro k _ hk
      simp [C, hi, hk]
    rw [hrestrict, ← Finset.sum_coe_sort]
    have heval := congrArg (fun v : ι → ZMod q => v j) (hc i)
    simpa [C, hi, M, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
  have hd := pow_sub_card_dvd_det ((1 - C) * A) S (q : ℤ) hdiv
  rw [Matrix.det_mul] at hd
  rw [← hScard]
  exact hunit.dvd_mul_left.mp hd

/-- A full-rank minor exists over a field; both index maps are injective. -/
theorem exists_full_rank_minor {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (M : Matrix ι κ K) :
    ∃ (f : Fin M.rank → ι) (g : Fin M.rank → κ),
      Function.Injective f ∧ Function.Injective g ∧ (M.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨S, hScard, hSlin, _⟩ := exists_row_basis M
  have hScard' : Fintype.card S = M.rank := by simpa using hScard
  let eS : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq hScard').symm
  let f : Fin M.rank → ι := fun i => (eS i).val
  let R : Matrix (Fin M.rank) κ K := M.submatrix f id
  have hRlin : LinearIndependent K R.row := hSlin.comp eS eS.injective
  have hRrank : R.rank = M.rank := by
    simpa only [Fintype.card_fin] using hRlin.rank_matrix
  obtain ⟨T, hTcard, hTlin, _⟩ := exists_row_basis R.transpose
  have hTcard' : Fintype.card T = M.rank := by
    simpa only [Fintype.card_coe, Matrix.rank_transpose, hRrank] using hTcard
  let eT : Fin M.rank ≃ T := (Fintype.equivFinOfCardEq hTcard').symm
  let g : Fin M.rank → κ := fun i => (eT i).val
  have hBlin : LinearIndependent K (M.submatrix f g).col := hTlin.comp eT eT.injective
  refine ⟨f, g, Subtype.val_injective.comp eS.injective,
    Subtype.val_injective.comp eT.injective, ?_⟩
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hBlin)

/-- The squared form of Hadamard's inequality avoids fractional exponents. -/
theorem det_sq_le_pow_of_row_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (hrow : ∀ i, ∑ j, A i j ^ 2 ≤ r) : A.det ^ 2 ≤ r ^ n := by
  have h := det_abs_le_prod_row_norm A
  have hsquare : A.det ^ 2 ≤
      (∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg A.det) h 2
  rw [← Finset.prod_pow] at hsquare
  apply hsquare.trans
  calc
    (∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖ ^ 2)
        ≤ ∏ _i : Fin n, r := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _
        simpa only [EuclideanSpace.real_norm_sq_eq] using hrow i
    _ = r ^ n := by simp

/-- A nonsingular integer matrix loses less than half its rank modulo a prime
larger than the common squared row-norm bound. -/
theorem nonsingular_rank_reduction_half {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hdet : A.det ≠ 0) (r : ℝ) (hr : 1 ≤ r)
    (hrow : ∀ i, ∑ j, (A i j : ℝ) ^ 2 ≤ r)
    (q : ℕ) [Fact q.Prime] (hqr : r < q) :
    n ≤ 2 * (A.map (Int.cast : ℤ → ZMod q)).rank := by
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map Int.cast
  let d := (A.map (Int.cast : ℤ → ZMod q)).rank
  have hcastdet : AR.det = (A.det : ℝ) := by
    simpa [AR] using (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have hbound : AR.det ^ 2 ≤ r ^ n := det_sq_le_pow_of_row_sq_le AR r hrow
  have hdiv : (q : ℤ) ^ (n - d) ∣ A.det := by
    simpa only [Fintype.card_fin] using pow_card_sub_rank_dvd_det A q
  have hleI : (q : ℤ) ^ (n - d) ≤ |A.det| :=
    Int.le_of_dvd (abs_pos.mpr hdet) ((dvd_abs _ _).mpr hdiv)
  have hleR : (q : ℝ) ^ (n - d) ≤ |AR.det| := by
    rw [hcastdet]
    exact_mod_cast hleI
  have hsq := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg q) (n - d)) hleR 2
  rw [sq_abs, ← pow_mul] at hsq
  by_cases hn : n = 0
  · simp [hn]
  have hrnonneg : 0 ≤ r := le_trans zero_le_one hr
  have hstrict : (q : ℝ) ^ ((n - d) * 2) < (q : ℝ) ^ n :=
    (hsq.trans hbound).trans_lt (pow_lt_pow_left₀ hqr hrnonneg hn)
  have hexp : (n - d) * 2 < n :=
    (pow_lt_pow_iff_right₀ (lt_of_le_of_lt hr hqr)).mp hstrict
  change n ≤ 2 * d
  omega

theorem rank_reduction_half {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℤ) (r : ℝ) (hr : 1 ≤ r)
    (hrow : ∀ i, ∑ j, (M i j : ℝ) ^ 2 ≤ r)
    (q : ℕ) [Fact q.Prime] (hqr : r < q) :
    (M.map (Int.cast : ℤ → ℝ)).rank ≤
      2 * (M.map (Int.cast : ℤ → ZMod q)).rank := by
  classical
  let MR := M.map (Int.cast : ℤ → ℝ)
  obtain ⟨f, g, _, hg, hdet⟩ := exists_full_rank_minor MR
  let B := M.submatrix f g
  have hBR : B.map (Int.cast : ℤ → ℝ) = MR.submatrix f g := by
    rw [Matrix.submatrix_map]
  have hBdet : B.det ≠ 0 := by
    intro h
    apply hdet
    have hcast : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) B).symm
    rw [← hBR, hcast, h]
    simp
  have hBrow : ∀ i, ∑ j, (B i j : ℝ) ^ 2 ≤ r := by
    intro i
    apply le_trans _ (hrow (f i))
    change (∑ j, (M (f i) (g j) : ℝ) ^ 2) ≤ _
    rw [← Finset.sum_image (f := fun j => (M (f i) j : ℝ) ^ 2)
      (s := Finset.univ) hg.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro j _ _; positivity)
  have hh := nonsingular_rank_reduction_half B hBdet r hr hBrow q hqr
  apply hh.trans
  apply Nat.mul_le_mul_left
  change ((M.submatrix f g).map (Int.cast : ℤ → ZMod q)).rank ≤ _
  rw [← Matrix.submatrix_map]
  exact Matrix.rank_submatrix_le _ _ _


/-- Subadditivity of matrix rank over a field. -/
theorem rank_add_le {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (A B : Matrix ι κ K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin A,
    ← Matrix.finrank_range_mulVecLin B, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le {ι κ τ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (s : Finset τ) (A : τ → Matrix ι κ K) : (∑ t ∈ s, A t).rank ≤ ∑ t ∈ s, (A t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)


/-- Flatten a rectangular matrix of blocks, with the block index first. -/
def flattenMatrix {ι κ α β R : Type*} (A : Matrix ι κ (Matrix α β R)) :
    Matrix (ι × α) (κ × β) R := fun i j => A i.1 j.1 i.2 j.2

@[simp] theorem flattenMatrix_apply {ι κ α β R : Type*}
    (A : Matrix ι κ (Matrix α β R)) (i : ι × α) (j : κ × β) :
    flattenMatrix A i j = A i.1 j.1 i.2 j.2 := rfl

theorem flattenMatrix_mul {ι κ τ F R : Type*} [Fintype κ] [Fintype F]
    [DecidableEq F] [Semiring R] (A : Matrix ι κ (Matrix F F R))
    (B : Matrix κ τ (Matrix F F R)) :
    flattenMatrix (A * B) = flattenMatrix A * flattenMatrix B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [flattenMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem flattenMatrix_transpose {ι κ α β R : Type*}
    (A : Matrix ι κ (Matrix α β R)) :
    (flattenMatrix A).transpose = flattenMatrix (Matrix.of fun i j => (A j i).transpose) := rfl

theorem flattenMatrix_trace {ι F R : Type*} [Fintype ι] [Fintype F]
    [AddCommMonoid R] (A : Matrix ι ι (Matrix F F R)) :
    (flattenMatrix A).trace = ∑ i, (A i i).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, flattenMatrix]


/-- Block direct sum with the line-label index first. -/
def diagonalBlocks {I ι κ K : Type*} [DecidableEq I] [Zero K]
    (Y : I → Matrix ι κ K) : Matrix (I × ι) (I × κ) K :=
    Matrix.of fun x y => if x.1 = y.1 then Y x.1 x.2 y.2 else 0

/-- The lower rank bound for a direct sum, proved by its full-rank block minors. -/
theorem sum_rank_le_rank_diagonalBlocks {I ι κ K : Type*} [Fintype I]
    [Fintype ι] [Fintype κ] [DecidableEq I] [Field K]
    (Y : I → Matrix ι κ K) : (∑ i, (Y i).rank) ≤ (diagonalBlocks Y).rank := by
  classical
  choose f g hf hg hdet using fun i => exists_full_rank_minor (Y i)
  let B : ∀ i, Matrix (Fin (Y i).rank) (Fin (Y i).rank) K :=
    fun i => (Y i).submatrix (f i) (g i)
  let rows : (Σ i, Fin (Y i).rank) → I × ι := fun x => (x.1, f x.1 x.2)
  let cols : (Σ i, Fin (Y i).rank) → I × κ := fun x => (x.1, g x.1 x.2)
  have hminor : (diagonalBlocks Y).submatrix rows cols = Matrix.blockDiagonal' B := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i = j
    · subst j
      simp [diagonalBlocks, rows, cols, B]
    · simp [diagonalBlocks, rows, cols, Matrix.blockDiagonal'_apply_ne _ _ _ hij, hij]
  have hBunit : IsUnit B := Pi.isUnit_iff.mpr (fun i =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet i)))
  have hunit : IsUnit (Matrix.blockDiagonal' B) :=
    hBunit.map (Matrix.blockDiagonal'RingHom (fun i => Fin (Y i).rank) K)
  have hrank := Matrix.rank_of_isUnit (Matrix.blockDiagonal' B) hunit
  calc
    (∑ i, (Y i).rank) = Fintype.card (Σ i, Fin (Y i).rank) := by simp
    _ = (Matrix.blockDiagonal' B).rank := hrank.symm
    _ ≤ (diagonalBlocks Y).rank := by
      rw [← hminor]
      exact Matrix.rank_submatrix_le _ _ _

theorem rank_neg {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (A : Matrix ι κ K) : (-A).rank = A.rank := by
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors A
    (mem_nonZeroDivisors_of_ne_zero (show (-1 : K) ≠ 0 by simp))

/-- The rank-one scalar matrix `f fᵀ` tensored with a matrix. -/
def weightedMatrix {I ι κ K : Type*} [Mul K] (f : I → K) (Z : Matrix ι κ K) :
    Matrix (I × ι) (I × κ) K := Matrix.of fun x y => f x.1 * f y.1 * Z x.2 y.2

/-- A rank-one tensor weight never increases rank. -/
theorem weightedMatrix_rank_le {I ι κ K : Type*} [Fintype I] [Fintype ι]
    [Fintype κ] [Field K] (f : I → K) (Z : Matrix ι κ K) :
    (weightedMatrix f Z).rank ≤ Z.rank := by
  classical
  let L : Matrix (I × ι) ι K := Matrix.of fun x a => if x.2 = a then f x.1 else 0
  let R : Matrix κ (I × κ) K := Matrix.of fun b y => if b = y.2 then f y.1 else 0
  have hfactor : weightedMatrix f Z = L * Z * R := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [weightedMatrix, L, R, Matrix.mul_apply, mul_ite, ite_mul]
    ring
  rw [hfactor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)


/-- A polynomial below the finite-field power-sum threshold has zero total sum. -/
theorem polynomial_sum_eq_zero {K : Type*} [Field K] [Fintype K]
    (p : Polynomial K) (hdeg : p.natDegree < Fintype.card K - 1) :
    ∑ x, p.eval x = 0 := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one K i
    (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hdeg), mul_zero]

def gridLagrange {T K : Type*} [Fintype T] [Field K] [DecidableEq K]
    (S : Finset K) (a x : T → K) : K :=
    ∏ t, ∏ w ∈ S.erase (a t), (x t - w) / (a t - w)

@[simp] theorem gridLagrange_self {T K : Type*} [Fintype T] [Field K]
    [DecidableEq K] (S : Finset K) (a : T → K) : gridLagrange S a a = 1 := by
  apply Finset.prod_eq_one
  intro t _
  apply Finset.prod_eq_one
  intro w hw
  exact div_self (sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm)

theorem gridLagrange_other {T K : Type*} [Fintype T] [Field K]
    [DecidableEq K] (S : Finset K) (a x : T → K) (hx : ∀ t, x t ∈ S)
    (hax : a ≠ x) : gridLagrange S a x = 0 := by
  classical
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hax
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ht.symm, hx t⟩)
  simp

/-- Restriction of the grid Lagrange basis along the parametrized affine line. -/
noncomputable def gridLagrangeLine {T K : Type*} [Fintype T] [Field K] [DecidableEq K]
    (S : Finset K) (a b v : T → K) : Polynomial K :=
    ∏ t, ∏ w ∈ S.erase (a t),
      (Polynomial.C (b t - w) + Polynomial.X * Polynomial.C (v t)) *
        Polynomial.C ((a t - w)⁻¹)

@[simp] theorem gridLagrangeLine_eval {T K : Type*} [Fintype T] [Field K]
    [DecidableEq K] (S : Finset K) (a b v : T → K) (x : K) :
    (gridLagrangeLine S a b v).eval x = gridLagrange S a (fun t => b t + x * v t) := by
  simp only [gridLagrangeLine, gridLagrange, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    div_eq_mul_inv]
  apply Finset.prod_congr rfl
  intro t _
  apply Finset.prod_congr rfl
  intro w _
  ring

theorem gridLagrangeLine_natDegree_le {T K : Type*} [Fintype T] [Field K]
    [DecidableEq K] (S : Finset K) (a b v : T → K) (ha : ∀ t, a t ∈ S) :
    (gridLagrangeLine S a b v).natDegree ≤ Fintype.card T * (S.card - 1) := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ t : T, (S.card - 1) := by
      apply Finset.sum_le_sum
      intro t _
      apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _w ∈ S.erase (a t), 1 := by
          apply Finset.sum_le_sum
          intro w _
          apply Polynomial.natDegree_mul_le.trans
          simp only [Polynomial.natDegree_C, add_zero]
          apply (Polynomial.natDegree_add_le _ _).trans
          apply max_le
          · simp
          · exact Polynomial.natDegree_mul_le.trans (by simp)
        _ = S.card - 1 := by simp [Finset.card_erase_of_mem (ha t)]
    _ = _ := by simp

/-- Every entry of the rank-one weight matrix has zero sum over a full line. -/
theorem polygon_weight_line_sum {T K : Type*} [Fintype T] [Field K] [Fintype K]
    [DecidableEq K] (S : Finset K) (a a' b v : T → K)
    (ha : ∀ t, a t ∈ S) (ha' : ∀ t, a' t ∈ S)
    (hdeg : 2 * (Fintype.card T * (S.card - 1)) < Fintype.card K - 1) :
    (∑ x : K, gridLagrange S a (fun t => b t + x * v t) *
      gridLagrange S a' (fun t => b t + x * v t)) = 0 := by
  have h := polynomial_sum_eq_zero (gridLagrangeLine S a b v * gridLagrangeLine S a' b v)
    (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (gridLagrangeLine_natDegree_le S a b v ha)
      (gridLagrangeLine_natDegree_le S a' b v ha'))) (by omega))
  simpa only [Polynomial.eval_mul, gridLagrangeLine_eval] using h


structure CartesianBlock (I : Type*) (r : ℕ) where
  s : ℕ
  t : ℕ
  hs : r ≤ s
  ht : r ≤ t
  spos : 0 < s
  tpos : 0 < t
  labels : Finset I
  coordinates : labels ≃ ZMod s × ZMod t

instance {I : Type*} {r : ℕ} (b : CartesianBlock I r) : NeZero b.s := ⟨b.spos.ne'⟩
instance {I : Type*} {r : ℕ} (b : CartesianBlock I r) : NeZero b.t := ⟨b.tpos.ne'⟩

/-- Opposite-index shifts are bijections of the block coordinates. -/
def CartesianBlock.shifted {I : Type*} {r : ℕ} (b : CartesianBlock I r)
    (u v : Fin r) : b.labels ≃ ZMod b.s × ZMod b.t :=
  b.coordinates.trans (Equiv.prodCongr (Equiv.addRight (v.val : ZMod b.s))
    (Equiv.addRight (u.val : ZMod b.t)))


end Release075

end OAI
