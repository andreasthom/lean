module
public import Bergman.Forms
public import TauCeti.LinearAlgebra.Projectivization.Plucker

/-! §2.3. Apply the projective Plücker embedding to the rows of a frame. -/
@[expose] public noncomputable section
namespace Bergman
open CatlinDAngelo.Grassmannian hiding Mat
open Matrix Plucker
open scoped Matrix ComplexOrder
variable {m : ℕ}

lemma plucker_coordinates (V : Frame m) :
    TauCeti.plucker (wide V) = (pluckerVector V).ofLp := by
  funext s
  exact TauCeti.plucker_apply (fun i j => wide V i j) s

lemma rows_independent (V : Frame m) (hv : FullFrame V) : LinearIndependent ℂ (wide V) := by
  apply (TauCeti.plucker_ne_zero_iff _).mp
  rw [plucker_coordinates]
  intro h
  have he : pluckerVector V = 0 := by ext i; exact congrFun h i
  have hp := (frame_positive V hv 1).1
  rw [plucker_diag, he, norm_zero] at hp
  norm_num at hp

theorem pluckerEmbedding (m : ℕ) : PluckerEmbedding m := by
  intro V W hv hw r _ hr
  have hs := (TauCeti.mk_plucker_eq_mk_plucker_iff
    (rows_independent V hv) (rows_independent W hw)).mp
    ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨r, by
      rw [plucker_coordinates, plucker_coordinates, hr]
      rfl⟩)
  have hc (i : Fin m) : ∃ c : Fin m → ℂ, ∑ j, c j • wide W j = wide V i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c h using hc
  let E : Mat m := Matrix.of c
  have he : E * rows W = rows V := by
    ext i j
    have hh := congrFun (h i) (finSumFinEquiv j)
    simpa [Matrix.mul_apply, E, Finset.sum_apply, wide] using hh
  have hd : E.det ≠ 0 := by
    intro hz
    have hp := (frame_positive V hv 1).1
    rw [plucker, ← he, Matrix.mul_assoc, Matrix.det_mul, hz, zero_mul] at hp
    exact lt_irrefl _ hp
  exact ⟨1, E, by simp, hd, by rw [he, Matrix.one_mul]⟩

end Bergman
