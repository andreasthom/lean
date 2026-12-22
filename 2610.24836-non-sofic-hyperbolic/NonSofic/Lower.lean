module
public import NonSofic.TraceRank
public import NonSofic.Parameters

@[expose] public noncomputable section
namespace NonSofic
open OAI.Release075

def rect {G : Type} [Group G] (A : U → U → G) (a b c d : U) :=
  A a c * (A b c)⁻¹ * A b d * (A a d)⁻¹

variable {n : ℕ}

def total (A : ArrayPerm n) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if a ≠ b ∧ c ≠ d then (fixCount (rect A a b c d) : ℝ) else 0
def avg (A : ArrayPerm n) : ℝ :=
  total A / (n * (r:ℝ)^2 * ((r:ℝ)-1)^2)

theorem r_gt : (1:ℝ) < r := by norm_num [r_val]
theorem avg_nonneg (A : ArrayPerm n) : 0 ≤ avg A := by
  unfold avg total
  positivity

theorem rectangles_count (B : ℝ) :
    (∑ a : U, ∑ b : U, ∑ c : U, ∑ d : U, if a ≠ b ∧ c ≠ d then B else 0)
      = (r:ℝ)^2 * ((r:ℝ)-1)^2 * B := by
  have off (a : U) (x : ℝ) :
      (∑ b : U, if a ≠ b then x else 0) = ((r:ℝ)-1)*x := by
    have hu : (Finset.univ.filter fun b => a ≠ b) = Finset.univ.erase a := by
      ext b; simp [ne_comm]
    rw [← Finset.sum_filter,hu,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ r from r_pos),Nat.cast_one]
  have col (a b : U) :
      (∑ c : U, ∑ d : U, if a ≠ b ∧ c ≠ d then B else 0) =
      if a ≠ b then (r:ℝ)*(((r:ℝ)-1)*B) else 0 := by
    by_cases hab : a ≠ b
    · simp only [ite_and,ite_eq_left hab,off]
      simp [U]
    · simp only [ite_and,ite_eq_right hab,Finset.sum_const_zero]
  simp_rw [col,off]
  simp [U]
  ring

theorem avg_le (A : ArrayPerm n) (hn : 0 < n) (B : ℝ)
    (hB : ∀ a b c d, a ≠ b → c ≠ d → (fixCount (rect A a b c d) : ℝ) ≤ B*n) :
    avg A ≤ B := by
  have hr := r_gt
  rw [avg,div_le_iff₀ (by positivity)]
  conv_rhs => rw [show B * (n * (r:ℝ)^2 * ((r:ℝ)-1)^2) =
    (r:ℝ)^2 * ((r:ℝ)-1)^2 * (B*n) by ring, ← rectangles_count]
  unfold total
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  split
  · rename_i h; exact hB a b c d h.1 h.2
  · exact le_rfl

/-- Ordered four-cycles are counted four times. Repeated row or column
blocks give identity products and account for exactly 2r³−r² terms. -/
theorem fourWalks (A : ArrayPerm n) :
    (∑ a, ∑ b, ∑ c, ∑ d, (fixCount (rect A a b c d) : ℝ)) =
    (2*(r:ℝ)^3-(r:ℝ)^2)*n + total A := by
  have decompose (a b c d : U) :
      (fixCount (rect A a b c d) : ℝ) =
      ((n : ℝ) - (if a ≠ b ∧ c ≠ d then (n : ℝ) else 0)) +
      (if a ≠ b ∧ c ≠ d then (fixCount (rect A a b c d) : ℝ) else 0) := by
    split
    · simp
    · rename_i h
      have hw : rect A a b c d = 1 := by
        by_cases hab : a = b
        · subst b; unfold rect; group
        · have e := not_not.mp (fun hcd => h ⟨hab,hcd⟩)
          subst d; unfold rect; group
      rw [hw,fixed_identity]; ring
  conv_lhs =>
    enter [2,a,2,b,2,c,2,d]
    rw [decompose]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold total
  rw [add_left_inj,rectangles_count]
  simp [U]
  ring

def denom (z : ℝ) := 2*(r:ℝ)-1 + ((r:ℝ)-1)^2*z

theorem denom_pos {z : ℝ} (hz : 0 ≤ z) : 0 < denom z := by
  have hr := r_gt
  exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)

/-- Theorem 6 in Gram trace form, followed by Lemma 3.2. -/
theorem lower_fraction (A : ArrayPerm n) (hn : 0 < n) :
    (r:ℝ)^2*n / (2 * denom (avg A)) ≤ (modelMatrix (R := K) A).rank := by
  let Y := modelMatrix (R := ℝ) A
  have hA : (Y * Y.transpose).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Y
  have hArank : (Y * Y.transpose).rank = Y.rank := Matrix.rank_self_mul_conjTranspose Y
  have ht := trace_sq_le_rank_mul_trace_sq _ hA
  rw [hArank] at ht
  dsimp only [Y] at ht
  rw [modelMatrix_gram_trace, modelMatrix_gram_sq_trace] at ht

  have hr := r_gt
  have hcnt : total A = avg A * (n * (r:ℝ)^2 * ((r:ℝ)-1)^2) :=
    (div_mul_cancel₀ _ (by positivity)).symm
  have hwalk := fourWalks A
  rw [hcnt] at hwalk
  unfold rect at hwalk
  rw [hwalk] at ht
  have hred := rank_reduction_half (modelMatrix (R := ℤ) A) r hr.le
    (fun i => (modelMatrix_row_sq A i).le) q (by exact_mod_cast rq)
  rw [modelMatrix_map,modelMatrix_map] at hred
  have hred' : ((modelMatrix (R := ℝ) A).rank : ℝ) ≤ 2 * (modelMatrix (R := K) A).rank :=
    by exact_mod_cast hred
  have hd := denom_pos (avg_nonneg A)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (r:ℝ)^2*n by positivity)
  calc
    _ = ((r:ℝ)^2*n)^2 := by ring
    _ ≤ _ := ht
    _ = ((modelMatrix (R := ℝ) A).rank : ℝ) * (denom (avg A) * ((r:ℝ)^2*n)) := by
      unfold denom; ring
    _ ≤ 2 * (modelMatrix (R := K) A).rank * (denom (avg A) * ((r:ℝ)^2*n)) :=
      mul_le_mul_of_nonneg_right hred' (by positivity)
    _ = _ := by ring

theorem tangent {z : ℝ} (hz : 0 ≤ z) :
    (r:ℝ)/4 - (r:ℝ)^2*z/8 ≤ (r:ℝ)^2 / (2 * denom z) := by
  have hr := r_gt
  have hp := denom_pos hz
  calc
    _ ≤ (r:ℝ) / (4 * (1 + (r:ℝ)*z/2)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [show 0 ≤ (r:ℝ)^3*z^2 by positivity]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh : ((r:ℝ)-1)^2*z ≤ (r:ℝ)^2*z := by gcongr; nlinarith
      unfold denom
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (r:ℝ) by positivity)]

theorem lower (A : ArrayPerm n) (hn : 0 < n) :
    n * ((r:ℝ)/4 - (r:ℝ)^2*avg A/8) ≤ ((modelMatrix (R := K) A).rank : ℝ) := by
  apply le_trans (mul_le_mul_of_nonneg_left (tangent (avg_nonneg A)) (Nat.cast_nonneg n))
  rw [← mul_div_assoc, mul_comm (n : ℝ)]
  exact lower_fraction A hn
end NonSofic
