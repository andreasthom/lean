module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Data.Multiset.Fintype
public import Bergman.Kernel
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import Bergman.DirectSum

/-! The Fourier step and Proposition C. Schur positivity is expressed by the
alternant identity after multiplying by the Vandermonde determinant. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Polynomial
open scoped Matrix ComplexOrder

variable {m s r : ℕ}

def binomials (k : Fin s → ℕ) : ℤ[X] := ∏ j, (1 + X ^ k j)
def detEval (p : ℤ[X]) (u : U m) := (aeval u.val p).det

lemma det_binomials (k : Fin s → ℕ) (n : ℕ) (u : U m) :
    detEval (binomials k ^ n) u = Q k u ^ n := by
  let F : ℤ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval u.val).toMonoidHom
  change F (binomials k ^ n) = _
  rw [map_pow, binomials, map_prod]
  simp [F, Q]

/-- δ = (m-1, ..., 0). -/
def delta (m : ℕ) (i : Fin m) : ℕ := m - 1 - i.val

def alternant (e : Fin m → ℕ) (x : Fin m → ℂ) : ℂ :=
  (Matrix.of fun i j => x i ^ e j).det

/-- The numerators of Schur polynomials have strictly decreasing
exponents, equivalently e = λ + δ for a partition λ. -/
def SchurPositive (m : ℕ) (p : ℤ[X]) : Prop :=
  ∃ (l : ℕ) (e : Fin l → Fin m → ℕ) (c : Fin l → ℕ), (∀ i, StrictAnti (e i)) ∧
    ∀ x : Fin m → ℂ, (∏ j, aeval (x j) p) * alternant (delta m) x =
      ∑ i, (c i : ℂ) * alternant (e i) x

lemma same_charpoly (A B : Mat m) (he : A.charpoly = B.charpoly) (k : ℕ) :
    (1 + A^k).det = (1 + B^k).det := by
  have hh (r : ℂ) : (A - r • (1 : Mat m)).det = (B - r • (1 : Mat m)).det := by
    have e := congrArg (Polynomial.eval r) he
    simp only [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at e
    rw [← neg_sub, det_neg, e, ← det_neg, neg_sub]
  have h (M : Mat m) : (1 + M^k).det = pencil k 1 M := by
    simpa using (pencil_eval k M (1 : Polynomial ℂ) Polynomial.X).symm
  rw [h A,h B]
  simp only [pencil,hh]

abbrev Part (m : ℕ) := {μ : YoungDiagram // μ.colLen 0 ≤ m}
abbrev SymmZ (m : ℕ) := ↥(MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

def evalSymm (x : Fin m → ℂ) : SymmZ m →ₐ[ℤ] ℂ :=
  (MvPolynomial.aeval x).comp (MvPolynomial.symmetricSubalgebra (Fin m) ℤ).val

def shifted (a : Part m) (j : Fin m) := a.val.betaNumber m j

/-- Macdonald I §3 (3.2), indexed by Young diagrams with at most m rows. -/
structure SchurBasis (m : ℕ) where
  basis : Module.Basis (Part m) ℤ (SymmZ m)
  alternants : ∀ (a : Part m) x,
    evalSymm x (basis a) * alternant (delta m) x = alternant (shifted a) x

def schurZ (a : Part m) : SymmZ m := TauCeti.symmetricDiagramSchurPoly m ℤ a.val

lemma independent_schurZ : LinearIndependent ℤ (schurZ (m := m)) := by
  apply LinearIndependent.of_comp
    (MvPolynomial.symmetricSubalgebra (Fin m) ℤ).val.toLinearMap
  change LinearIndependent ℤ (fun a : Part m => (TauCeti.symmetricDiagramSchurPoly m ℤ a.val).val)
  simp only [TauCeti.coe_symmetricDiagramSchurPoly]
  exact TauCeti.linearIndependent_diagramSchurPoly (R := ℤ) (N := m)

lemma span_schurZ : ⊤ ≤ Submodule.span ℤ (Set.range (schurZ (m := m))) := by
  rw [← TauCeti.span_symmetricDiagramSchurPoly_eq_top (N := m) (R := ℤ)]
  apply Submodule.span_le.mpr
  rintro _ ⟨μ,rfl⟩
  by_cases h : μ.colLen 0 ≤ m
  · exact Submodule.subset_span ⟨⟨μ,h⟩,rfl⟩
  · rw [TauCeti.symmetricDiagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp h)]
    exact Submodule.zero_mem _

def integralBasis (m : ℕ) : Module.Basis (Part m) ℤ (SymmZ m) :=
  Module.Basis.mk independent_schurZ span_schurZ

lemma integralBasis_apply (a : Part m) : integralBasis m a = schurZ a :=
  Module.Basis.mk_apply _ _ _

lemma eval_alternant (x : Fin m → ℂ) (e : Fin m → ℕ) :
    MvPolynomial.aeval x (TauCeti.alternant (Fin m) ℤ e) = alternant e x := by
  rw [TauCeti.alternant_def, alternant, AlgHom.map_det]
  congr 1
  ext i j
  simp [AlgHom.mapMatrix_apply]

def schurBasis (m : ℕ) : SchurBasis m where
  basis := integralBasis m
  alternants a x := by
    rw [integralBasis_apply]
    have h := congrArg (MvPolynomial.aeval x)
      (TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) m a.val a.property)
    rw [map_mul, eval_alternant, eval_alternant] at h
    change MvPolynomial.aeval x (TauCeti.symmetricDiagramSchurPoly m ℤ a.val).val * _ = _
    rw [TauCeti.coe_symmetricDiagramSchurPoly]
    exact h

def PolynomialRep {d : ℕ} (ρ : U m →ₜ* U d) : Prop :=
  ∀ i j, ∃ p : MvPolynomial (Fin m × Fin m) ℂ, ∀ u,
    (ρ u).val i j = MvPolynomial.aeval (fun a => u.val a.1 a.2) p

/-- The integral symmetric polynomial on the maximal torus. -/
def torusPolynomial (m : ℕ) (k : Fin s → ℕ) (n : ℕ) : SymmZ m :=
  ⟨(∏ i : Fin m, ∏ j, (1 + MvPolynomial.X i ^ k j)) ^ n, by
    intro e
    simp only [map_pow, map_prod, map_add, map_one, MvPolynomial.rename_X]
    exact congrArg (· ^ n) (Equiv.prod_comp e (fun i =>
      ∏ j, (1 + (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ k j)))⟩

lemma torus_eval (k : Fin s → ℕ) (n : ℕ) (x : Fin m → ℂ) :
    evalSymm x (torusPolynomial m k n) = ∏ i, aeval (x i) (binomials k ^ n) := by
  simp [evalSymm, torusPolynomial, binomials, map_prod, Finset.prod_pow]

lemma restrict_Q (k : Fin s → ℕ) (n : ℕ) (u : U m) (x : Fin m → ℂ)
    (hx : u.val.charpoly = (diagonal x).charpoly) :
    Q k u ^ n = evalSymm x (torusPolynomial m k n) := by
  have hd (j : Fin s) : (1 + u.val ^ k j).det = ∏ i, (1 + x i ^ k j) := by
    rw [same_charpoly _ _ hx, diagonal_pow, ← diagonal_one, diagonal_add, det_diagonal]
    rfl
  simp only [Q, hd, torus_eval, binomials, map_pow, map_prod, map_add, map_one, aeval_X,
    Finset.prod_pow]
  rw [Finset.prod_comm]

/-- Integral coordinates are obtained by applying the basis inverse. -/
lemma schur_coordinates (S : SchurBasis m) (P : SymmZ m) :
    ∃ (l : ℕ) (a : Fin l → Part m) (c : Fin l → ℤ), Function.Injective a ∧
      ∀ x, evalSymm x P = ∑ i, (c i : ℂ) * evalSymm x (S.basis (a i)) := by
  classical
  let c := S.basis.repr P
  let t := c.support
  let e := (Fintype.equivFin t).symm
  refine ⟨_, fun i => (e i).val, fun i => c (e i), Subtype.val_injective.comp e.injective, ?_⟩
  intro x
  have h := S.basis.linearCombination_repr P
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  have ha := congrArg (evalSymm x) h.symm
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at ha
  rw [ha]
  let g (i : Part m) := (c i : ℂ) * evalSymm x (S.basis i)
  exact (Finset.sum_attach t g).symm.trans (e.sum_comp (fun i => g i.val)).symm

end Bergman
