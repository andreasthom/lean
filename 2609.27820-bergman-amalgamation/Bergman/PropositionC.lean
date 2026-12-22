module
public import Bergman.Fourier
public import Bergman.Embedding
public import Bergman.Pullback

/-! Proposition C. First omit exponents zero, then restore their integer factor. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Polynomial
open scoped Matrix ComplexOrder
variable {m s l : ℕ}

lemma polynomial_directSum {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (ρ : ∀ i, U m →ₜ* U (d i)) (hp : ∀ i, PolynomialRep (ρ i)) :
    PolynomialRep (directSum (d := d) ρ) := by
  intro i j
  let e := (Fintype.equivFin (Slots d)).symm
  have h (x y : Slots d) : ∃ p : MvPolynomial (Fin m × Fin m) ℂ, ∀ u : U m,
      blocks (d := d) ρ u x y = MvPolynomial.aeval (fun a => u.val a.1 a.2) p := by
    obtain ⟨a,b⟩ := x
    obtain ⟨c,f⟩ := y
    by_cases hac : a = c
    · subst c
      obtain ⟨p,hp'⟩ := hp a b f
      exact ⟨p,fun u => by rw [blocks, blockDiagonal'_apply_eq, hp']⟩
    · exact ⟨0,fun u => by rw [blocks, blockDiagonal'_apply_ne _ _ _ hac, map_zero]⟩
  exact h (e i) (e j)

def PolynomialCharacter (m : ℕ) (p : ℤ[X]) : Prop :=
  ∃ d : ℕ, ∃ ρ : U m →ₜ* U d, PolynomialRep ρ ∧ ∀ u, tr (ρ u) = detEval p u

lemma omit_zero (k : Fin s → ℕ) (hk : ∃ j, k j = 1) :
    ∃ (r : ℕ) (b : Fin r → ℕ) (C : ℕ), 0 < C ∧ (∀ j, b j ≠ 0) ∧ (∃ j, b j = 1) ∧
      binomials k = (C : ℤ[X]) * binomials b := by
  let J := {i : Fin s // ¬ k i = 0}
  let e := (Fintype.equivFin J).symm
  let t := Finset.univ.filter (fun i => k i = 0)
  let f (i) := (1 + X ^ k i : ℤ[X])
  refine ⟨_, fun j => k (e j), 2^t.card, by positivity, fun j => (e j).property, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hk
    let x : J := ⟨i, by simp [hi]⟩
    exact ⟨e.symm x,by simp only [e.apply_symm_apply]; exact hi⟩
  · have hz : ∏ i ∈ t, f i = ((2^t.card : ℕ) : ℤ[X]) := by
      rw [Finset.prod_congr (s₂ := t) (g := fun _ => (2 : ℤ[X])) rfl
        (fun i hi => by simp [f, (Finset.mem_filter.mp hi).2]; norm_num)]
      simp
    have hn := Finset.prod_subtype (F := inferInstanceAs (Fintype J)) (Finset.univ.filter (fun i => ¬ k i = 0))
      (p := fun i => ¬ k i = 0) (by simp) f
    change (∏ i, f i) = _ * (∏ j, f (e j))
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => k i = 0) f, hz,
      hn, e.prod_comp (fun i => f i.val)]

lemma reinsert_zero (m : ℕ) (k : Fin s → ℕ) {r} (b : Fin r → ℕ) (C n : ℕ)
    (h : binomials k = (C : ℤ[X]) * binomials b) (x : Fin m → ℂ) :
    evalSymm x (torusPolynomial m k n) = ((C^n)^m : ℕ) * evalSymm x (torusPolynomial m b n) := by
  rw [torus_eval, torus_eval, h]
  simp [mul_pow, map_pow, Finset.prod_mul_distrib]

lemma realize_expansion
    (k : Fin s → ℕ) (n : ℕ) (a : Fin l → Part m) (c : Fin l → ℕ)
    (h : ∀ x, evalSymm x (torusPolynomial m k n) =
      ∑ i, (c i : ℂ) * evalSymm x ((schurBasis m).basis (a i))) :
    SchurPositive m (binomials k ^ n) ∧ PolynomialCharacter m (binomials k ^ n) := by
  constructor
  · refine ⟨l, fun j => shifted (a j), c, fun j => (a j).val.strictAnti_betaNumber m, fun x => ?_⟩
    rw [← torus_eval, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, (schurBasis m).alternants]
  · let d (b : Slots c) := (schurModel (a b.1)).dim
    let ρ : ∀ b : Slots c, U m →ₜ* U (d b) := fun b => matrices (schurModel (a b.1))
    refine ⟨_, directSum (d := d) ρ, polynomial_directSum (d := d) ρ
      (fun b => polynomial_model (a b.1)), fun u => ?_⟩
    obtain ⟨x,hx,hχ⟩ := evaluate_on_torus u
    rw [det_binomials, restrict_Q _ _ _ x hx, h, directSum_trace, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ _ : Fin (c i), tr (matrices (schurModel (a i)) u)) = _
    simp [trace_matrices, hχ, nsmul_eq_mul]

/-- Proposition C as stated, including polynomiality of the representation. -/
def PropositionC (m : ℕ) : Prop :=
  ∀ {s : ℕ} (k : Fin s → ℕ), (∃ j, k j = 1) →
    ∃ N : ℕ, ∀ n ≥ N, SchurPositive m (binomials k ^ n) ∧
      PolynomialCharacter m (binomials k ^ n)

theorem propositionC (hSquares : Grassmannian.eventualHermitianSquares m) : PropositionC m := by
  intro s k hk
  obtain ⟨r,b,C,_,hb,h1,hk'⟩ := omit_zero k hk
  obtain ⟨N,hN⟩ := eventual_positive_type (pluckerEmbedding m) (FS.fubiniStudy m) hSquares b hb h1
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨l,a,c,ha,he⟩ := schur_coordinates (schurBasis m) (torusPolynomial m b n)
  have hc := coefficients_nonnegative a ha c _ (character_coordinates b n a c he) (hN n hn)
  apply realize_expansion k n a (fun i => (C^n)^m * (c i).toNat)
  intro x
  rw [reinsert_zero m k b C n hk' x, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul, ← mul_assoc, ← Int.cast_natCast (R := ℂ) (c i).toNat, Int.toNat_of_nonneg (hc i)]

end Bergman
