module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Bergman.Kernel
public import Bergman.DirectSum
public import Bergman.Amalgamation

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

/-- A finite quadratic form test of a function on U(m). -/
def test (g : Fin r → U m) (v : Fin r → ℂ) (f : U m → ℂ) : ℂ :=
  ∑ i, star (v i) * ∑ j, f (g i * (g j)⁻¹) * v j

lemma test_nonneg {f : U m → ℂ} (h : PositiveType f) (g : Fin r → U m)
    (v : Fin r → ℂ) : 0 ≤ (test g v f).re :=
  (h r g).re_dotProduct_nonneg v

lemma test_linear {l : ℕ} (g : Fin r → U m) (v : Fin r → ℂ)
    (c : Fin l → ℂ) (f : Fin l → U m → ℂ) :
    test g v (fun u => ∑ i, c i * f i u) = ∑ i, c i * test g v (f i) := by
  unfold test
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i a =>
    ∑ b, c i * (star (v a) * (f i (g a * (g b)⁻¹) * v b)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A finite form of matrix-coefficient orthogonality. For each member
of a finite inequivalent family a finite combination of evaluations
can isolate a single matrix unit, with all the other blocks zero.
Only the resulting quadratic test values are needed here. -/
def Isolated {l : ℕ} (χ : Fin l → U m → ℂ) : Prop :=
  ∀ i, ∃ (r : ℕ) (g : Fin r → U m) (v : Fin r → ℂ),
    ∀ j, test g v (χ j) = if j = i then 1 else 0

/-- The entries of all the blocks, indexed without identifying rows
belonging to distinct representations. -/
abbrev Entries {l : ℕ} (d : Fin l → ℕ) := Σ i, Fin (d i) × Fin (d i)

def coefficients {l : ℕ} {d : Fin l → ℕ} (ρ : ∀ i, U m →ₜ* U (d i))
    (p : Entries d) (u : U m) := (ρ p.1 u).val p.2.1 p.2.2

/-- Finite interpolation follows from independence of the functions.
This uses no Haar integration. -/
lemma interpolate {I Y : Type} [Finite I] {f : I → Y → ℂ}
    (h : LinearIndependent ℂ f) (w : I → ℂ) :
    ∃ (r : ℕ) (g : Fin r → Y) (c : Fin r → ℂ), ∀ i, (∑ j, c j * f i (g j)) = w i := by
  classical
  have hw : w ∈ Submodule.span ℂ (Set.range (flip f)) := by
    rw [span_flip_eq_top_iff_linearIndependent.mpr h]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  let e := (Fintype.equivFin a.support).symm
  refine ⟨_, fun j => (e j).val, fun j => a (e j).val, fun i => ?_⟩
  have hi := congrFun ha i
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, flip] at hi
  rw [← hi, Finset.sum_subtype a.support (p := fun y => y ∈ a.support) (fun _ => Iff.rfl)]
  exact e.sum_comp (fun j => a j.val * f i j.val)

/-- A character test is the squared Hilbert–Schmidt norm of a matrix sum. -/
lemma test_trace {d : ℕ} (ρ : U m →ₜ* U d) (g : Fin r → U m) (c : Fin r → ℂ) :
    test g (fun i => star (c i)) (fun u => tr (ρ u)) =
      let L := ∑ i, c i • (ρ (g i)).val
      (L * Lᴴ).trace := by
  simp only [test, star_star, tr, map_mul, map_inv, Matrix.UnitaryGroup.mul_val,
    Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_sum, conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Isolate the (0,0) matrix unit of one block and zero out all others. -/
theorem isolate_of_independent {l : ℕ} {d : Fin l → ℕ} (ρ : ∀ i, U m →ₜ* U (d i))
    (hd : ∀ i, 0 < d i) (h : LinearIndependent ℂ (coefficients ρ)) :
    Isolated (fun i u => tr (ρ i u)) := by
  intro i
  let w (a : Entries d) : ℂ :=
    if a.1 = i ∧ a.2.1.val = 0 ∧ a.2.2.val = 0 then 1 else 0
  obtain ⟨r,g,c,hc⟩ := interpolate h w
  refine ⟨r,g,fun a => star (c a), fun j => ?_⟩
  rw [test_trace]
  let L := ∑ a, c a • (ρ j (g a)).val
  have entry (a b : Fin (d j)) :
      L a b = if j = i ∧ a.val = 0 ∧ b.val = 0 then 1 else 0 := by
    simpa only [L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coefficients, w]
      using hc ⟨j,a,b⟩
  change (L * Lᴴ).trace = _
  by_cases hj : j = i
  · have : NeZero (d j) := ⟨(hd j).ne'⟩
    have e (a : Fin (d j)) : a.val = 0 ↔ a = 0 := by
      constructor
      · intro ha; exact Fin.ext ha
      · intro ha; simp [ha]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      entry, hj, e, ite_and, apply_ite]
  · have hz : L = 0 := by ext a b; simp [entry, hj]
    simp [hz, hj]

/-- No sign assumption on the integers. -/
theorem fourier_nonnegative {l : ℕ} {χ : Fin l → U m → ℂ} (sep : Isolated χ)
    (c : Fin l → ℤ) (hp : PositiveType (fun u => ∑ i, (c i : ℂ) * χ i u)) :
    ∀ i, 0 ≤ c i := by
  intro i
  obtain ⟨r,g,v,h⟩ := sep i
  have he := test_nonneg hp g v
  rw [test_linear g v (fun i => (c i : ℂ)) χ] at he
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Complex.intCast_re] at he
  exact_mod_cast he

/-- The external integral Schur basis and irreducible-character facts.
The same *signed* coefficients occur in both expansions. -/
structure Expansion (m : ℕ) (p : ℤ[X]) where
  l : ℕ
  e : Fin l → Fin m → ℕ
  decreasing : ∀ i, StrictAnti (e i)
  c : Fin l → ℤ
  d : Fin l → ℕ
  ρ : ∀ i, U m →ₜ* U (d i)
  polynomial : ∀ x : Fin m → ℂ, (∏ j, aeval (x j) p) * alternant (delta m) x =
    ∑ i, (c i : ℂ) * alternant (e i) x
  character : ∀ u : U m, detEval p u = ∑ i, (c i : ℂ) * tr (ρ i u)
  nonzero : ∀ i, 0 < d i
  independent : LinearIndependent ℂ (coefficients ρ)

def Realizable (m : ℕ) (p : ℤ[X]) : Prop :=
  ∃ d : ℕ, ∃ ρ : U m →ₜ* U d, ∀ u, tr (ρ u) = detEval p u

theorem schur_of_positive {p : ℤ[X]} (D : Expansion m p)
    (h : PositiveType (m := m) (detEval p)) :
    SchurPositive m p ∧ Realizable m p := by
  have sep := isolate_of_independent D.ρ D.nonzero D.independent
  have hp := fourier_nonnegative sep D.c (by
    convert h using 1
    exact funext fun u => (D.character u).symm)
  let c (i : Fin D.l) := (D.c i).toNat
  have hc (i : Fin D.l) : (c i : ℂ) = (D.c i : ℂ) := by
    rw [← Int.cast_natCast, show (c i : ℤ) = D.c i from Int.toNat_of_nonneg (hp i)]
  constructor
  · refine ⟨D.l, D.e, c, D.decreasing, fun x => ?_⟩
    simp only [hc, D.polynomial]
  · obtain ⟨d,ρ,hρ⟩ := sum_characters D.ρ c
    exact ⟨d,ρ,fun u => by simp only [hρ, hc, D.character]⟩

/-- The extra signed-expansion hypothesis is confined to the Schur
coefficient assertion. Only the prescribed list and sufficiently large
powers occur in this hypothesis. -/
theorem propositionC (cd : CatlinDAngelo m) (k : Fin s → ℕ) (hk : ∃ j, k j = 1)
    (expansion : ∃ M : ℕ, ∀ n ≥ M, Nonempty (Expansion m (binomials k ^ n))) :
    ∃ N : ℕ, ∀ n ≥ N, SchurPositive m (binomials k ^ n) ∧
      Realizable m (binomials k ^ n) := by
  obtain ⟨N,hN⟩ := eventual_positive_type cd k hk
  obtain ⟨M,hM⟩ := expansion
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨E⟩ := hM n ((le_max_right _ _).trans hn)
  apply schur_of_positive E
  have he : (detEval (binomials k ^ n) : U m → ℂ) = fun u => Q k u ^ n :=
    funext (det_binomials k n)
  rw [he]
  exact hN n ((le_max_left _ _).trans hn)

end Bergman
