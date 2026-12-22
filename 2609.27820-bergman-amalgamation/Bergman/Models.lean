module
public import Bergman.Schur
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
public import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
public import TauCeti.RepresentationTheory.Compact.Orthonormal
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RepresentationTheory.Continuous.Unitary.Hom
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.FDRep.Continuous
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import Mathlib.Algebra.MvPolynomial.Funext
public import TauCeti.Analysis.Complex.Circle.Basic

/-! §2.3. Restrict polynomial Weyl modules to the compact group and
choose a unitary basis. Use this same model in the Fourier transform. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix
open TauCeti (IrrepModel)
open scoped Matrix
variable {m : ℕ}

abbrev Model (m : ℕ) := IrrepModel ℂ (U m)

def matrices (M : Model m) : U m →ₜ* U M.dim :=
  M.isUnitary.toMatrixUnitaryGroupHom M.continuous_rep

def chi (M : Model m) : C(U m, ℂ) := M.rep.character M.continuous_rep

lemma matrices_apply (M : Model m) (g : U m) :
    (matrices M g).val =
      LinearMap.toMatrix M.basis.toBasis M.basis.toBasis (M.rep g).toLinearMap := by
  apply Matrix.toEuclideanLin.injective
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, matrices,
    ContRepresentation.IsUnitary.toEuclideanCLM_toMatrixUnitaryGroupHom_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, TauCeti.IrrepModel.basis_def,
    Matrix.toLin_toMatrix]

lemma trace_matrices (M : Model m) (g : U m) : tr (matrices M g) = chi M g := by
  rw [tr, matrices_apply, chi, ContRepresentation.character_apply,
    LinearMap.trace_eq_matrix_trace ℂ M.basis.toBasis]

lemma unitary_model {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (GL (Fin m) ℂ) W)
    (hp : TauCeti.IsPolynomialRep ρ) (hi : ρ.IsIrreducible) :
    ∃ M : Model m, PolynomialRep (matrices M) ∧ ∀ g, chi M g = ρ.character (Unitary.toUnits g) := by
  let σ : Representation ℂ (U m) W := ρ.comp Unitary.toUnits
  let π := σ.toContRepresentation
  have hc : Continuous π := by
    rw [← ContRepresentation.isContinuous_ofShrink_iff_continuous, FDRep.isContinuous_ofShrink_iff]
    intro f v
    simpa only [π, Representation.toContRepresentation_toRepresentation] using
      (show Continuous (fun g => f (σ g v)) from hp.isRationalRep.continuous_dual_apply_toUnits f v)
  have hir : π.toRepresentation.IsIrreducible := by
    rw [show π = σ.toContRepresentation from rfl, Representation.toContRepresentation_toRepresentation]
    exact hp.isRationalRep.isIrreducible_comp_toUnits_iff.mpr hi
  obtain ⟨e,he⟩ := π.exists_isUnitary_congr_euclideanSpace hc
  let M : Model m := ⟨_, e.congr π, e.continuous_congr hc, he, e.isIrreducible_congr hir⟩
  refine ⟨M,?_,?_⟩
  · let b := M.basis.toBasis.map e.symm.toLinearEquiv
    have ent (g : U m) (i j : Fin M.dim) :
        (matrices M g).val i j = LinearMap.toMatrix b b (ρ (Unitary.toUnits g)) i j := by
      rw [matrices_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      simp only [b, Module.Basis.map_repr, Module.Basis.map_apply, LinearEquiv.trans_apply]
      change M.basis.toBasis.repr ((e.congr π) g (M.basis.toBasis j)) i =
        M.basis.toBasis.repr (e (σ g (e.symm (M.basis.toBasis j)))) i
      rw [ContinuousLinearEquiv.congr_apply, show π = σ.toContRepresentation from rfl,
        Representation.toContRepresentation_apply]
    intro i j
    obtain ⟨p,hp'⟩ := TauCeti.Matrix.GeneralLinearGroup.mem_polynomialFunctions.mp
      ((TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions b).mp hp i j)
    refine ⟨p,fun g => ?_⟩
    rw [ent, MvPolynomial.aeval_eq_eval]
    exact hp' (Unitary.toUnits g)
  · intro g
    change ((e.congr π).character (e.continuous_congr hc)) g = _
    rw [ContinuousLinearEquiv.character_congr, ContRepresentation.coe_character,
      show π = σ.toContRepresentation from rfl, Representation.toContRepresentation_toRepresentation]
    rfl

lemma algebraic_model {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GL (Fin m) ℂ) W)
    (hp : TauCeti.IsPolynomialRep ρ) (hi : ρ.IsIrreducible) :
    ∃ M : Model m, PolynomialRep (matrices M) ∧ ∀ g, chi M g = ρ.character (Unitary.toUnits g) := by
  let : FiniteDimensional ℂ W := hp.finite
  let b := (Module.finBasis ℂ W).equivFun
  let : NormedAddCommGroup W := NormedAddCommGroup.induced W _ b b.injective
  let : NormedSpace ℂ W := NormedSpace.induced ℂ W _ b
  exact unitary_model ρ hp hi

/-- Restrict a Weyl module to U(m), preserving its matrix coefficients
as polynomials in the entries. -/
theorem weyl_model (a : Part m) :
    ∃ M : Model m, PolynomialRep (matrices M) ∧ ∀ z : Fin m → Circle,
      chi M (TauCeti.unitaryTorusHom (Fin m) z) =
        MvPolynomial.eval (fun i => (z i : ℂ)) (TauCeti.diagramSchurPoly m ℂ a.val) := by
  let ρ := TauCeti.weylRepOfShape ℂ m a.val
  have hp := TauCeti.isPolynomialRep_weylRepOfShape m a.val
  have hi := (TauCeti.isIrreducible_weylRepOfShape_iff (k := ℂ) (n := m) a.val).mpr a.property
  obtain ⟨M,hM,hc⟩ := algebraic_model (m := m) (W := (TauCeti.weylModuleOfShape ℂ m a.val).toSubmodule) ρ hp hi
  refine ⟨M,hM,fun z => ?_⟩
  rw [hc, TauCeti.toUnits_unitaryTorusHom]
  exact TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly ℂ m a.val
    (fun i => Circle.toUnits (z i))

def schurModel (a : Part m) : Model m := (weyl_model a).choose

lemma polynomial_model (a : Part m) : PolynomialRep (matrices (schurModel a)) :=
  (weyl_model a).choose_spec.1

lemma weyl_diagonal (a : Part m) (z : Fin m → Circle) :
    chi (schurModel a) (TauCeti.unitaryTorusHom (Fin m) z) =
      MvPolynomial.eval (fun i => (z i : ℂ)) (TauCeti.diagramSchurPoly m ℂ a.val) :=
  (weyl_model a).choose_spec.2 z

lemma distinct_characters : Function.Injective (fun a : Part m => chi (schurModel a)) := by
  intro a b hab
  apply (TauCeti.linearIndependent_diagramSchurPoly (N := m) (R := ℂ)).injective
  let s := Set.range (fun z : Circle => (z : ℂ))
  have hs : s.Infinite := Set.infinite_range_of_injective Subtype.val_injective
  apply MvPolynomial.funext_set (fun _ => s) (fun _ => hs)
  intro x hx
  choose z hz using (fun i => show ∃ z : Circle, (z : ℂ) = x i from hx i (Set.mem_univ _))
  have he := DFunLike.congr_fun hab (TauCeti.unitaryTorusHom (Fin m) z)
  simpa only [weyl_diagonal, hz] using he

lemma diagonal_character (a : Part m) (z : Fin m → Circle) :
    chi (schurModel a) (TauCeti.unitaryTorusHom (Fin m) z) =
      evalSymm (fun i => (z i : ℂ)) ((schurBasis m).basis a) := by
  rw [weyl_diagonal, schurBasis, integralBasis_apply]
  change _ = MvPolynomial.aeval (fun i => (z i : ℂ)) (TauCeti.symmetricDiagramSchurPoly m ℤ a.val).val
  rw [TauCeti.coe_symmetricDiagramSchurPoly,
    ← TauCeti.map_diagramSchurPoly (R := ℤ) (algebraMap ℤ ℂ), MvPolynomial.eval_map]
  rfl

/-- The diagonal polynomials determine the characters on all of U(m). -/
lemma evaluate_on_torus (u : U m) :
    ∃ x : Fin m → ℂ, u.val.charpoly = (diagonal x).charpoly ∧
      ∀ a : Part m, chi (schurModel a) u = evalSymm x ((schurBasis m).basis a) := by
  obtain ⟨z,hz⟩ := TauCeti.exists_isConj_unitaryTorusHom u
  obtain ⟨c,hc⟩ := isConj_iff.mp hz
  refine ⟨fun i => (z i : ℂ),?_,fun a => ?_⟩
  · rw [← TauCeti.coe_unitaryTorusHom, ← hc]
    simp only [Matrix.UnitaryGroup.mul_val]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      show (c⁻¹).val * c.val = 1 from c.property.1, Matrix.one_mul]
  · rw [← diagonal_character a z, ← hc, chi, ContRepresentation.character_conj]

lemma character_coordinates {s l : ℕ} (k : Fin s → ℕ) (n : ℕ) (a : Fin l → Part m)
    (c : Fin l → ℤ) (h : ∀ x, evalSymm x (torusPolynomial m k n) =
      ∑ i, (c i : ℂ) * evalSymm x ((schurBasis m).basis (a i))) (u : U m) :
    Q k u ^ n = ∑ i, (c i : ℂ) * chi (schurModel (a i)) u := by
  obtain ⟨x,hx,hχ⟩ := evaluate_on_torus u
  rw [restrict_Q k n u x hx, h]
  simp_rw [hχ]

end Bergman
