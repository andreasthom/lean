module
public import NonSofic.Blocks
public import NonSofic.Interpolation

@[expose] public noncomputable section
namespace NonSofic
open OAI.Release075

abbrev Left (G : Type) := ∀ x : P, U → ZMod (sx x) → G
abbrev Right (G : Type) := ∀ x : P, U → ZMod (tx x) → G
abbrev Middle (G : Type) := P → U → U → G
def jl (x : P) (i : inc x) (v : U) : ZMod (sx x) :=
  (show ZMod (sx x) from ((block x).coordinates i).1) + (v.val : ZMod (sx x))
def kr (x : P) (i : inc x) (u : U) : ZMod (tx x) :=
  (show ZMod (tx x) from ((block x).coordinates i).2) + (u.val : ZMod (tx x))

def tri {G : Type} [Group G] (A : Middle G) (L : Left G) (R : Right G)
    (x : P) (i : inc x) (u v : U) :=
  L x u (jl x i v) * A i.val u v * (R x v (kr x i u))⁻¹

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (U × Fin n) (U × Fin n) K

def changeBlock (u v : U) (l a b : Sym n) : Mat n :=
  Matrix.of fun z w => if z.1 = u ∧ w.1 = v then
    pm (R := K) a z.2 w.2 - pm (l⁻¹ * b) z.2 w.2 else 0

/-- Only columns corresponding to moved points can be nonzero. -/
theorem rank_change (u v : U) (l a b : Sym n) :
    (changeBlock u v l a b).rank ≤ (errors (l*a*b⁻¹) 1).card := by
  let T := errors (l*a*b⁻¹) 1
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset _
    (T.image (fun z => (v,b⁻¹ z))) ?_).trans Finset.card_image_le
  rw [Function.support_subset_iff']
  rintro ⟨v',j⟩ hj
  funext z
  change changeBlock u v l a b z (v',j) = 0
  by_cases hv : v' = v
  · subst v'
    have hb : b j ∉ T := fun h => hj (Finset.mem_image.mpr ⟨b j,h,by simp⟩)
    have he : l (a j) = b j := by
      by_contra h
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using h⟩)
    have he' : (l⁻¹ * b) j = a j := by rw [Equiv.Perm.mul_apply,← he]; simp
    simp only [changeBlock, Matrix.of_apply, pm,he',sub_self,ite_self]
  · simp [changeBlock,hv]

variable (A : Middle (Sym n)) (L : Left (Sym n)) (R : Right (Sym n)) (x : P)
def ideal (i : inc x) : ArrayPerm n :=
  fun u v => (L x u (jl x i v))⁻¹ * R x v (kr x i u)
def colFactor : Matrix (U × Fin n) (Fin n) K :=
  Matrix.of fun z b => (∑ j, pm ((L x z.1 j)⁻¹)) z.2 b
def rowFactor : Matrix (Fin n) (U × Fin n) K :=
  Matrix.of fun a w => (∑ k, pm (R x w.1 k)) a w.2

theorem factor :
    (∑ i : inc x, modelMatrix (R := K) (ideal L R x i)) = colFactor L x * rowFactor R x := by
  ext ⟨u,a⟩ ⟨v,b⟩
  let g (p : ZMod (sx x) × ZMod (tx x)) :=
    pm (R := K) ((L x u p.1)⁻¹ * R x v p.2) a b
  simp only [Matrix.sum_apply,modelMatrix,flattenMatrix_apply,Matrix.of_apply]
  refine (Equiv.sum_comp ((block x).shifted u v) g).trans ?_
  rw [Fintype.sum_prod_type]
  change _ = ((∑ j, pm (R := K) (L x u j)⁻¹) * (∑ k, pm (R := K) (R x v k))) a b
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_apply,pm_mul]
  exact Finset.sum_comm

def loss (i : inc x) := ∑ u, ∑ v, (errors (tri A L R x i u v) 1).card

theorem rank_diff (i : inc x) :
    (modelMatrix (R := K) (A i.val) - modelMatrix (ideal L R x i)).rank ≤ loss A L R x i := by
  let D (u v : U) := changeBlock u v (L x u (jl x i v)) (A i.val u v) (R x v (kr x i u))
  have hd : modelMatrix (R := K) (A i.val) - modelMatrix (ideal L R x i) =
      ∑ u, ∑ v, D u v := by
    ext ⟨u,a⟩ ⟨v,b⟩
    simp [D,changeBlock,Matrix.sum_apply,ite_and,modelMatrix,ideal]
  rw [hd]
  exact (rank_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
    (rank_sum_le _ _).trans (Finset.sum_le_sum fun v _ => rank_change u v _ _ _))

def Y (i : P) : Mat n := modelMatrix (A i)

/-- Lemma 3.4, before division by n. -/
theorem upper :
    (Z (Y A) x).rank ≤ n + ∑ i : inc x, loss A L R x i := by
  let D (i : inc x) := Y A i.val - modelMatrix (R := K) (ideal L R x i)
  have he : Z (Y A) x = colFactor L x * rowFactor R x + ∑ i : inc x, D i := by
    rw [← factor, Z, ← Finset.sum_coe_sort (inc x) (Y A)]
    simp [D,Finset.sum_sub_distrib]
  rw [he]
  refine (rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans (Fintype.card_fin n).le)
  · exact (rank_sum_le _ _).trans (Finset.sum_le_sum fun i _ => rank_diff A L R x i)

end NonSofic
