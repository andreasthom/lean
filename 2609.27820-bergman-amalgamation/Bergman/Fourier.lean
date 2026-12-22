module
public import Bergman.Models
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin

/-! §2.3. Apply positivity of the compact group Fourier transform to the
class function and recover each signed multiplicity by Schur orthogonality. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix MeasureTheory TauCeti
open scoped Matrix ComplexOrder InnerProductSpace
variable {m l : ℕ}

local instance borelU : MeasurableSpace (U m) := borel (U m)
local instance : BorelSpace (U m) := ⟨rfl⟩

lemma positive_type (f : U m → ℂ) (hp : PositiveType f) : Group.IsPositiveType f := by
  apply (Group.isPositiveType_iff_posSemidef f).mpr
  intro r g
  rw [Group.posTypeMatrix_def]
  simpa only [inv_inv] using hp r (fun i => (g i)⁻¹)

abbrev DualIndex (m : ℕ) := TauCeti.IrrepClass ℂ (U m)
def standard (j : DualIndex m) : Model m := j.model

lemma in_skeleton (M : Model m) : ∃ j : DualIndex m, chi (standard j) = chi M := by
  obtain ⟨j,e,h⟩ := (isIrrepSkeleton_model ℂ (U m)).exists_congr_eq _
    M.rep M.continuous_rep M.isUnitary M.isIrreducible
  refine ⟨j, ?_⟩
  have hc := e.toContinuousLinearEquiv.continuous_congr M.continuous_rep
  have ht := e.toContinuousLinearEquiv.character_congr hc
  unfold chi standard
  rw [←ht]
  congr 1
  exact h.symm

def cLp (j : DualIndex m) := (standard j).rep.characterLp (standard j).continuous_rep

lemma orthog (m : ℕ) : Orthonormal ℂ (cLp (m:=m)) :=
  ContRepresentation.orthonormal_characterLp (fun j : DualIndex m => (standard j).rep)
    (fun j => (standard j).continuous_rep) (fun j => (standard j).isIrreducible)
    (isIrrepSkeleton_model ℂ (U m)).pairwise_isEmpty_equiv

lemma fourier_coefficient (j : DualIndex m) (f : C(U m,ℂ)) :
    characterFourierCoeff (standard j) f = ⟪cLp j, ContinuousMap.toLp 2 (haarProb (U m)) ℂ f⟫_ℂ := by
  rw [characterFourierCoeff_def,cLp,ContRepresentation.characterLp_def,ContinuousMap.inner_toLp]

theorem coefficients_nonnegative (a : Fin l → Part m) (ha : Function.Injective a) (c : Fin l → ℤ)
    (f : U m → ℂ) (h : ∀ u, f u = ∑ i, (c i : ℂ) * chi (schurModel (a i)) u)
    (hpos : PositiveType f) (j : Fin l) : 0 ≤ c j := by
  choose b hb using fun i => in_skeleton (schurModel (a i))
  have hi : Function.Injective b := by
    intro i j e
    apply ha
    apply distinct_characters
    change chi (schurModel (a i)) = chi (schurModel (a j))
    rw [← hb i, ← hb j, e]
  let F : C(U m,ℂ) := ∑ i, (c i : ℂ) • chi (standard (b i))
  have he : ⇑F = f := by
    funext u
    rw [h]
    simp [F, hb, smul_eq_mul]
  have hc : TauCeti.IsClassFunction (⇑F) := by
    rw [TauCeti.isClassFunction_iff]
    intro g x
    simp only [F,_root_.sum_apply,_root_.smul_apply,chi,ContRepresentation.character_conj]
  have hp : Group.IsPositiveType (⇑F) := by rw [he]; exact positive_type _ hpos
  have hv := ((TauCeti.isPositiveType_iff_characterFourierCoeff_of_isClassFunction
    (isIrrepSkeleton_model ℂ (U m)) (φ := F) hc).mp hp (b j)).2
  change 0 ≤ (characterFourierCoeff (standard (b j)) F).re at hv
  have hL : ContinuousMap.toLp 2 (haarProb (U m)) ℂ F = ∑ i, (c i : ℂ) • cLp (b i) := by
    simp only [F,map_sum,map_smul,cLp,ContRepresentation.characterLp_def,chi]
  have orth : Orthonormal ℂ (fun i => cLp (b i)) := (orthog m).comp b hi
  rw [fourier_coefficient,hL,orth.inner_right_fintype (fun i => (c i : ℂ)) j] at hv
  simpa using hv

end Bergman
