module
public import NonSofic.Lower
public import NonSofic.Upper

@[expose] public noncomputable section
namespace NonSofic

variable {n : ℕ} (A : Middle (Sym n)) (L : Left (Sym n)) (R : Right (Sym n))
def defect : ℝ :=
  ∑ x, ∑ i : inc x, ∑ u, ∑ v, dH (tri A L R x i u v) 1
def lambdaSum : ℝ := ∑ i : I, avg (A i.val)

theorem defect_scale :
    defect A L R * n = ∑ x, ∑ i : inc x, (loss A L R x i : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [loss,errors]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [defect,loss,dH,Finset.sum_mul,div_mul_cancel₀ _ hn',Nat.cast_sum]

theorem sum_lower (hn : 0 < n) :
    (n:ℝ) * ((s:ℝ)^5*(r:ℝ)/4 - (r:ℝ)^2/8*lambdaSum A) ≤
      ((∑ i : I, (Y A i.val).rank : ℕ) : ℝ) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => lower (A i.val) hn)
  rw [Nat.cast_sum]
  refine le_trans (le_of_eq ?_) ht
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,card_I,nsmul_eq_mul,Nat.cast_pow,lambdaSum]
  ring

theorem sum_upper :
    ((∑ x, (Z (Y A) x).rank : ℕ) : ℝ) ≤ (q:ℝ)^5*n + defect A L R*n := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => upper A L R x)
  rw [defect_scale]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card_P,smul_eq_mul] at ht
  exact_mod_cast ht

theorem gap : (q:ℝ)^5/5 ≤ (s:ℝ)^5*(r:ℝ)/4 - (q:ℝ)^5 := by
  norm_num [s,q_val,r_val]

/-- Theorem 3.1 for arbitrary edge assignments. The unused values of A
outside J are arbitrary. Only the retained incidences and I are read. -/
theorem obstruction (hn : 0 < n) :
    (q:ℝ)^5/5 ≤ defect A L R + (r:ℝ)^2/8 * lambdaSum A := by
  have h := (sum_lower A hn).trans ((Nat.cast_le.mpr (budget (Y A))).trans (sum_upper A L R))
  refine gap.trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [h]

end NonSofic
