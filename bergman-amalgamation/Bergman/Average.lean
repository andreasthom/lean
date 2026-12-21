module

public import Bergman.Supported

/-! A positive difference of two characters forces common summands.
Finite Gram tests apply even to a weighted Haar average because the
joint span lives in a finite-dimensional space. -/
@[expose] public noncomputable section
namespace Bergman.Supported
open Matrix MeasureTheory Module Rigidity
open scoped Matrix ComplexOrder

variable {m d : ℕ} (L R : Supported m d)

def diff (g : U m) := (L.op g).trace - (R.op g).trace

lemma test_op {r : ℕ} (g : Fin r → U m) (c : Fin r → ℂ) :
    test g (fun i => star (c i)) (fun u => (L.op u).trace) =
      let X := ∑ i, c i • L.op (g i)
      (X * Xᴴ).trace := by
  simp only [test, star_star, L.mul, L.inv, conjTranspose_sum, conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma transfer (h : PositiveType (L.diff R)) (p : Mat d × Mat d)
    (hp : p ∈ Submodule.span ℂ (Set.range fun g => (L.op g, R.op g))) (hz : p.1 = 0) :
    p.2 = 0 := by
  classical
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let e := (Fintype.equivFin a.support).symm
  let g (i) := (e i).val
  let c (i) := a (g i)
  have he : (∑ i, c i • (L.op (g i), R.op (g i))) = p := by
    rw [← ha, Finsupp.sum, Finset.sum_subtype a.support (p := fun y => y ∈ a.support)
      (fun _ => Iff.rfl)]
    exact e.sum_comp (fun j => a j.val • (L.op j.val, R.op j.val))
  have hl : ∑ i, c i • L.op (g i) = 0 := by
    simpa [Prod.fst_sum, hz] using congrArg Prod.fst he
  have hr : ∑ i, c i • R.op (g i) = p.2 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd he
  have ht := test_nonneg h g (fun i => star (c i))
  have ht' (v) : test g v (L.diff R) =
      test g v (fun u => (L.op u).trace) - test g v (fun u => (R.op u).trace) := by
    simp only [diff, test, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [ht', L.test_op, R.test_op] at ht
  simp only [hl, hr, Matrix.zero_mul, trace_zero, zero_sub, Complex.neg_re, neg_nonneg] at ht
  have hs := posSemidef_self_mul_conjTranspose p.2
  have hn := Complex.nonneg_iff.mp hs.trace_nonneg
  exact self_mul_conjTranspose_eq_zero.mp (hs.trace_eq_zero_iff.mp
    (Complex.ext (le_antisymm ht hn.1) hn.2.symm))

lemma some_entry {X : Mat d} (h : X ≠ 0) : ∃ i j, X i j ≠ 0 := by
  by_contra! h'
  exact h (Matrix.ext h')

open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 1200000 in
lemma average (h : PositiveType (L.diff R)) (hne : R.op 1 ≠ 0) :
    ∃ B : Mat d, B ≠ 0 ∧ L.op 1 * B = B ∧ B * R.op 1 = B ∧
      ∀ g, L.op g * B = B * R.op g := by
  let : MeasurableSpace (U m) := borel (U m)
  let : BorelSpace (U m) := ⟨rfl⟩
  let μ : Measure (U m) := Measure.haar
  obtain ⟨k,l,hkl⟩ := some_entry hne
  let z (g) := R.op g k l
  have hz : Continuous z := R.cont.matrix_elem k l
  let S := Submodule.span ℂ (Set.range fun g => (L.op g, R.op g))
  let v (g) : S := ⟨star (z g) • (L.op g,R.op g),
    S.smul_mem _ (Submodule.subset_span (Set.mem_range_self g))⟩
  have hv : Continuous v :=
    (hz.star.smul (L.cont.prodMk R.cont)).subtype_mk _
  have hi : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let p := ∫ g, v g ∂μ
  have hr : p.val.2 ≠ 0 := by
    intro he
    let a := (Matrix.entryLinearMap ℂ ℂ k l).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℂ (Mat d) (Mat d)).comp S.subtypeL)
    have ha : a p = 0 := by change p.val.2 k l = 0; rw [he]; rfl
    have hc : Continuous (fun g => ‖z g‖^2) := hz.norm.pow 2
    have ht : 0 < ∫ g, ‖z g‖^2 ∂μ :=
      integral_pos_of_integrable_nonneg_ne_zero hc
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun _ => sq_nonneg _) (x := 1) (by simpa [z] using hkl)
    have eq (g) : a (v g) = ((‖z g‖^2 : ℝ) : ℂ) := by
      change star (z g) * z g = _
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    unfold p at ha
    rw [← a.integral_comp_comm hi] at ha
    simp_rw [eq] at ha
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at ha
    exact ht.ne' ha
  obtain ⟨i,j,hij⟩ := some_entry (mt (transfer L R h p.val p.property) hr)
  let F (g) := L.op g * (Matrix.single j l 1 : Mat d) * (R.op g)ᴴ
  have hf : Continuous F := (L.cont.mul continuous_const).mul R.cont.matrix_conjTranspose
  have hfi : Integrable F μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := ∫ g, F g ∂μ
  have hB : B ≠ 0 := by
    intro hb
    let b := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℂ (Mat d) (Mat d)).comp S.subtypeL)
    let a := (Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap
    have eq (g) : b (v g) = a (F g) := by
      change star (R.op g k l) * L.op g i j = (L.op g * (Matrix.single j l 1 : Mat d) * (R.op g)ᴴ) i k
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [Matrix.single_mul_apply_same,mul_comm]
      · intro t _ ht
        simp [Matrix.single_mul_apply_of_ne, ht]
      · simp
    apply hij
    change b (∫ g, v g ∂μ) = 0
    rw [← b.integral_comp_comm hi]
    simp_rw [eq]
    rw [a.integral_comp_comm hfi]
    exact (congrArg a hb).trans (map_zero a)
  refine ⟨B,hB,?_,?_,?_⟩
  · unfold B
    rw [← integral_const_mul_of_integrable hfi]
    simp only [F, ← Matrix.mul_assoc, L.left]
  · unfold B
    rw [← integral_mul_const_of_integrable hfi]
    have eq (g) : (R.op g)ᴴ * R.op 1 = (R.op g)ᴴ := by rw [← R.inv, R.right]
    simp only [F, Matrix.mul_assoc, eq]
  · intro x
    have eq (g) : L.op x * F g = F (x*g) * R.op x := by
      have hh : (R.op (x*g))ᴴ * R.op x = (R.op g)ᴴ := by
        rw [← R.inv, ← R.mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, R.inv]
      unfold F
      rw [Matrix.mul_assoc _ (R.op (x*g))ᴴ _, hh, L.mul]
      simp only [Matrix.mul_assoc]
    unfold B
    rw [← integral_const_mul_of_integrable hfi]
    simp_rw [eq]
    exact (integral_mul_left_eq_self (μ := μ) (fun g => F g * R.op x) x).trans
      (integral_mul_const_of_integrable hfi)

end Bergman.Supported
