module
public import NonSofic.Lines

@[expose] public noncomputable section
namespace NonSofic
open OAI.Release075

def weight (x : P) (j : I) := gridLagrange S j.val x

theorem marked (x : P) (hx : x ∈ I) (j : I) :
    weight x j = if j.val = x then 1 else 0 := by
  unfold weight
  split
  · rename_i h; rw [h,gridLagrange_self]
  · rename_i h; exact gridLagrange_other S _ _ (mem_I.mp hx) h

theorem full_line (i : P) (j k : I) :
    (∑ x : P, if through x (i 0) = i then weight x j * weight x k else 0) = 0 := by
  have hd : 2 * (Fintype.card (Fin 5) * (S.card-1)) < Fintype.card K - 1 := by
    rw [card_S, Fintype.card_fin, ZMod.card]; norm_num [s,q_val]
  rw [← Finset.sum_filter]
  symm
  refine (polygon_weight_line_sum S j.val k.val (line i 0) (dir (matching i))
    (mem_I.mp j.property) (mem_I.mp k.property) hd).symm.trans ?_
  apply Finset.sum_bij (fun t _ => line i t)
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(on_iff _ _).mpr ⟨t,rfl⟩⟩
  · exact fun _ _ _ _ he => line_inj i he
  · intro x hx
    obtain ⟨t,ht⟩ := (on_iff x i).mp (Finset.mem_filter.mp hx).2
    exact ⟨t,Finset.mem_univ _,ht⟩
  · intro t _; unfold weight; rw [affine i t]

theorem punctured_sum {X : Type} [Fintype X] [DecidableEq X] (D : Finset X)
    (i : X) (p : X → Prop) [DecidablePred p] (hp : p i) (f : X → K)
    (hs : (∑ x, if p x then f x else 0) = 0) :
    (∑ x, if p x ∧ (i ∈ D → x ≠ i) then f x else 0) =
      -(if i ∈ D then f i else 0) := by
  by_cases hi : i ∈ D
  · have key (x : X) : (if p x ∧ (i ∈ D → x ≠ i) then f x else 0) =
        (if p x then f x else 0) - (if x = i then f i else 0) := by
      by_cases he : x = i
      · subst x; simp [hi,hp]
      · simp [he]
    simp_rw [key]
    rw [Finset.sum_sub_distrib, hs]; simp [hi]
  · simpa [hi] using hs

/-- Lemma 2.1, entrywise. Indexing the line family by all points extends
the sum by zero to the excluded first coordinate. -/
theorem certificate (i : P) (j k : I) :
    (∑ x : P, if i ∈ inc x then weight x j * weight x k else 0) =
      -(if j.val = i ∧ k.val = i then 1 else 0) := by
  simp_rw [mem_inc]
  by_cases hi : i ∈ J
  · simp only [hi,true_and]
    rw [punctured_sum I i (fun x => through x (i 0) = i) (through_mark i)
      (fun x => weight x j * weight x k) (full_line i j k)]
    by_cases h : i ∈ I
    · rw [ite_eq_left h,marked i h,marked i h]
      by_cases hj : j.val = i <;> simp [hj]
    · have hne : j.val ≠ i := fun he => h (he ▸ j.property)
      simp [h,hne]
  · have hne : j.val ≠ i := fun he => hi (he ▸ retained j.val j.property)
    simp [hi,hne]

def H (x : P) : Matrix I I K := Matrix.vecMulVec (weight x) (weight x)
theorem rank_H (x : P) : (H x).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _

section Tensor
variable {B : Type} [Fintype B] (Y : P → Matrix B B K)
def Z (x : P) := ∑ i ∈ inc x, Y i

omit [Fintype B] in
theorem tensor :
    (∑ x, weightedMatrix (weight x) (Z Y x)) =
    -diagonalBlocks (fun i : I => Y i.val) := by
  ext ⟨j,a⟩ ⟨k,b⟩
  simp only [Matrix.sum_apply, weightedMatrix, Matrix.of_apply, Matrix.neg_apply,
    diagonalBlocks, Z, Finset.mul_sum]
  have hsum (x : P) : (∑ i ∈ inc x, weight x j * weight x k * Y i a b) =
      ∑ i, (if i ∈ inc x then weight x j * weight x k else 0) * Y i a b := by
    simp [ite_mul]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, certificate, neg_mul, ite_mul, one_mul, zero_mul]
  by_cases hjk : j = k
  · subst k; simp
  · have hn (i : P) : ¬(j.val = i ∧ k.val = i) :=
      fun h => hjk (Subtype.ext (h.1.trans h.2.symm))
    simp [hn,hjk]

theorem budget : (∑ i : I, (Y i.val).rank) ≤ ∑ x, (Z Y x).rank := by
  calc
    _ ≤ (diagonalBlocks (fun i : I => Y i.val)).rank := sum_rank_le_rank_diagonalBlocks _
    _ = (-diagonalBlocks (fun i : I => Y i.val)).rank := (rank_neg _).symm
    _ = (∑ x, weightedMatrix (weight x) (Z Y x)).rank := by rw [tensor]
    _ ≤ ∑ x, (weightedMatrix (weight x) (Z Y x)).rank := rank_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun x _ => weightedMatrix_rank_le _ _)
end Tensor
end NonSofic
