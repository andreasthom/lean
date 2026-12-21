module

public import Bergman.Amalgamation
public import Bergman.Decomposition
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Character rigidity on the circle from weight decomposition. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix
open scoped Matrix

variable {d : ℕ}

/-- Distinct one-dimensional characters are linearly independent. Hence
two lists with the same sum agree up to a single permutation. -/
theorem match_multiplicities {G : Type} [Group G]
    (a b : Fin d → G →* ℂ) (h : ∀ x, ∑ i, a i x = ∑ i, b i x) :
    ∃ e : Equiv.Perm (Fin d), ∀ i, b (e i) = a i := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  let count (f : Fin d → G →* ℂ) (χ : G →* ℂ) :=
    (Finset.univ.filter fun i => f i = χ).card
  have regroup (f : Fin d → G →* ℂ) (hf : ∀ i, f i ∈ S) :
      ∑ χ ∈ S, (count f χ : ℂ) • (χ : G → ℂ) = ∑ i, (f i : G → ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S) (fun i _ => hf i)]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_congr (s₂ := Finset.univ.filter fun i => f i = χ)
      (g := fun _ => (χ : G → ℂ)) rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
    simp [count, Nat.cast_smul_eq_nsmul]
  have zero : ∑ χ ∈ S, ((count a χ : ℂ) - count b χ) • (χ : G → ℂ) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [regroup a (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        regroup b (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    apply sub_eq_zero.mpr
    funext x
    simpa only [Finset.sum_apply] using h x
  have counts (χ : G →* ℂ) : count a χ = count b χ := by
    by_cases hχ : χ ∈ S
    · have eq := linearIndependent_iff'.mp (linearIndependent_monoidHom G ℂ) S _ zero χ hχ
      exact_mod_cast sub_eq_zero.mp eq
    · have ha (i) : a i ≠ χ := fun hi =>
        hχ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩))
      have hb (i) : b i ≠ χ := fun hi =>
        hχ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩))
      simp [count, ha, hb]
  let e (χ : G →* ℂ) : {i // a i = χ} ≃ {i // b i = χ} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact counts χ)
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv b)), ?_⟩
  intro i
  exact (e (a i) ⟨i,rfl⟩).property

def permutation (e : Equiv.Perm (Fin d)) : U d :=
  ⟨(1 : Mat d).submatrix e (Equiv.refl _), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, one_mul, submatrix_one_equiv]⟩

lemma permute (e : Equiv.Perm (Fin d)) (u : U d) :
    (permutation e * u * (permutation e)⁻¹).val = u.val.submatrix e e := by
  change ((1 : Mat d).submatrix e (Equiv.refl _) * u.val) *
    ((1 : Mat d).submatrix e (Equiv.refl _))ᴴ = _
  rw [conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul, mul_submatrix_one]
  rfl

def weight (a : ℤ) : Circle →* ℂ :=
  (zpowGroupHom a).comp Circle.coeHom

lemma circle_rigidity : Rigid Circle := by
  intro d π τ h
  obtain ⟨v,a,ha⟩ := circle_splits π
  obtain ⟨w,b,hb⟩ := circle_splits τ
  have sums (z : Circle) : ∑ i, weight (a i) z = ∑ i, weight (b i) z := by
    have hh : tr (v * π z * v⁻¹) = tr (w * τ z * w⁻¹) := by
      rw [trace_conj, trace_conj, h]
    unfold tr at hh
    rw [ha, hb, trace_diagonal, trace_diagonal] at hh
    exact hh
  obtain ⟨e,he⟩ := match_multiplicities (fun i => weight (a i)) (fun i => weight (b i)) sums
  refine ⟨v⁻¹ * permutation e * w, fun z => ?_⟩
  have eq : v * π z * v⁻¹ =
      permutation e * (w * τ z * w⁻¹) * (permutation e)⁻¹ := by
    apply Subtype.ext
    rw [ha, permute, hb, submatrix_diagonal_equiv]
    congr 1
    funext i
    exact (DFunLike.congr_fun (he i) z).symm
  calc
    π z = v⁻¹ * (v * π z * v⁻¹) * v := by group
    _ = _ := by rw [eq]; group

end Bergman
