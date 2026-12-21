module

public import Bergman.Schur
public import Bergman.Weights
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Data.Multiset.Fintype

/-! Virtuality needs only elementary symmetric functions and exterior powers.
No classification of irreducible representations is used here. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix
open scoped Matrix Kronecker

variable {m : ℕ}

def Genuine (f : U m → ℂ) : Prop :=
  ∃ d : ℕ, ∃ ρ : U m →ₜ* U d, f = fun u => tr (ρ u)

namespace Genuine

theorem const (d : ℕ) : Genuine (m := m) (fun _ => (d : ℂ)) := by
  let ρ : U m →ₜ* U d := 1
  refine ⟨d, ρ, funext fun _ => ?_⟩
  change _ = (1 : Mat d).trace
  simp

theorem add {f g : U m → ℂ} (hf : Genuine f) (hg : Genuine g) : Genuine (f+g) := by
  obtain ⟨r,ρ,rfl⟩ := hf
  obtain ⟨s,σ,rfl⟩ := hg
  let d : Bool → ℕ := fun b => Bool.rec (motive := fun _ => ℕ) r s b
  let F : ∀ b, U m →ₜ* U (d b) := Bool.rec (motive := fun b => U m →ₜ* U (d b)) ρ σ
  refine ⟨_,directSum (d := d) F,funext fun u => ?_⟩
  rw [directSum_trace, Fintype.sum_bool]
  exact add_comm _ _

theorem mul {f g : U m → ℂ} (hf : Genuine f) (hg : Genuine g) : Genuine (f*g) := by
  obtain ⟨r,ρ,rfl⟩ := hf
  obtain ⟨s,σ,rfl⟩ := hg
  refine ⟨_,tensorRep ρ σ,funext fun u => ?_⟩
  let A := (ρ u).val ⊗ₖ (σ u).val
  calc
    _ = A.trace := (Matrix.trace_kronecker _ _).symm
    _ = _ := (finProdFinEquiv.symm.sum_comp (fun i => A i i)).symm

end Genuine

def virtualRing (m : ℕ) : Subring (U m → ℂ) where
  carrier := {f | ∃ g h, Genuine g ∧ Genuine h ∧ f = g - h}
  zero_mem' := ⟨0,0,by simpa [Pi.zero_def] using Genuine.const (m := m) 0,
    by simpa [Pi.zero_def] using Genuine.const (m := m) 0, (sub_zero _).symm⟩
  one_mem' := ⟨1,0,by simpa [Pi.one_def] using Genuine.const (m := m) 1,
    by simpa [Pi.zero_def] using Genuine.const (m := m) 0, (sub_zero _).symm⟩
  neg_mem' := by
    rintro f ⟨a,b,ha,hb,rfl⟩
    exact ⟨b,a,hb,ha,neg_sub _ _⟩
  add_mem' := by
    rintro f g ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact ⟨a+c,b+d,ha.add hc,hb.add hd,by ring⟩
  mul_mem' := by
    rintro f g ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact ⟨a*c+b*d,a*d+b*c,(ha.mul hc).add (hb.mul hd),(ha.mul hd).add (hb.mul hc),by ring⟩

lemma Genuine.virtual {f : U m → ℂ} (hf : Genuine f) : f ∈ virtualRing m :=
  ⟨f,0,hf,by simpa [Pi.zero_def] using Genuine.const (m := m) 0,(sub_zero _).symm⟩

namespace Virtual
open Wedge

lemma exterior_character (m k : ℕ) :
    Genuine (fun u : U m => (compound k u.val).trace) := by
  let e := (Fintype.equivFin (Idx m k)).symm
  let d := Fintype.card (Idx m k)
  let ρ : U m →ₜ* U d := {
    toFun := fun u => ⟨(compound k u.val).submatrix e e, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
        submatrix_mul_equiv, ← compound_adj, ← compound_mul,
        show u.val * u.valᴴ = 1 from u.property.2, compound_one, submatrix_one_equiv]⟩
    map_one' := by
      apply Subtype.ext
      change (compound k (1 : Mat m)).submatrix e e = 1
      rw [compound_one, submatrix_one_equiv]
    map_mul' := by
      intro u v
      apply Subtype.ext
      change (compound k (u.val * v.val)).submatrix e e =
        (compound k u.val).submatrix e e * (compound k v.val).submatrix e e
      rw [compound_mul, submatrix_mul_equiv]
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      simp only [submatrix_apply, entry]
      exact (continuous_subtypeVal.matrix_submatrix _ _).matrix_det }
  exact ⟨d,ρ,funext fun u => (e.sum_comp (fun i => compound k u.val i i)).symm⟩

lemma elementary (k : ℕ) (hk : k ≤ m) (A : Mat m) :
    A.charpoly.roots.esymm k = (compound k A).trace := by
  have hc : k ≤ Fintype.card (Fin m) := by simpa using hk
  have h := Polynomial.coeff_eq_esymm_roots_of_card
    (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm
    (k := Fintype.card (Fin m) - k) (by rw [A.charpoly_natDegree_eq_dim]; omega)
  rw [A.charpoly_natDegree_eq_dim, Nat.sub_sub_self hc, A.charpoly_monic.leadingCoeff,
    one_mul, charpoly_coeff_eq_sum_minors A k hc] at h
  rw [trace_compound, generating, coeff_det_one_add_X_smul_eq_sum_minors]
  exact (mul_left_cancel₀ (by simp : (-1 : ℂ)^k ≠ 0) h).symm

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

lemma list_roots (A : Mat m) :
    ∃ x : Fin m → ℂ, Finset.univ.val.map x = A.charpoly.roots := by
  classical
  let s := A.charpoly.roots
  have hc : Fintype.card (Fin m) = Fintype.card s.ToType := by
    rw [Multiset.card_coe]
    exact A.charpoly_natDegree_eq_dim.symm.trans (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots
  let e := Fintype.equivOfCardEq hc
  refine ⟨(fun i : s.ToType => i.fst) ∘ e, ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

open MvPolynomial in
lemma symmetric_eval (p : MvPolynomial (Fin m) ℤ) (hp : IsSymmetric p) :
    (fun u : U m => symmetricSubalgebra.aevalMultiset (Fin m) ℤ u.val.charpoly.roots
      ⟨p,hp⟩) ∈ virtualRing m := by
  let q := (esymmAlgEquiv (Fin m) ℤ rfl).symm ⟨p,hp⟩
  let y (u : U m) (i : Fin (Fintype.card (Fin m))) := u.val.charpoly.roots.esymm (i.val+1)
  change (fun u => aeval (y u) q) ∈ virtualRing m
  generalize q = Q
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simpa only [Pi.intCast_def, eq_intCast, map_intCast] using intCast_mem (virtualRing m) a
  | add a b ha hb =>
    simp only [map_add]
    exact (virtualRing m).add_mem ha hb
  | mul_X p i h =>
    simp only [map_mul, aeval_X]
    have hi : i.val + 1 ≤ m := by simpa using i.isLt
    have hy : (fun u => y u i) ∈ virtualRing m := by
      simp only [y, elementary _ hi]
      exact (exterior_character _ _).virtual
    exact (virtualRing m).mul_mem h hy

open MvPolynomial in
theorem factor (m k : ℕ) :
    (fun u : U m => (1 + u.val^k).det) ∈ virtualRing m := by
  let p : MvPolynomial (Fin m) ℤ := ∏ i, (1 + X i^k)
  have hp : IsSymmetric p := by
    intro e
    simp only [p, map_prod, map_add, map_one, map_pow, rename_X]
    exact Equiv.prod_comp e (fun i => 1 + (X i : MvPolynomial (Fin m) ℤ)^k)
  convert symmetric_eval p hp using 1
  funext u
  obtain ⟨x,hx⟩ := list_roots u.val
  have he : u.val.charpoly = (diagonal x).charpoly := by
    rw [charpoly_diagonal]
    conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic u.val.charpoly_monic,
      ← hx, Multiset.map_map]
    rfl
  rw [same_charpoly _ _ he, ← hx, symmetricSubalgebra.aevalMultiset_map,
    diagonal_pow, ← diagonal_one, diagonal_add, det_diagonal]
  simp [p]

end Virtual

theorem virtual_Q {s : ℕ} (k : Fin s → ℕ) (n : ℕ) :
    (fun u : U m => Q k u ^ n) ∈ virtualRing m := by
  have h := (virtualRing m).prod_mem (t := Finset.univ)
    (f := fun i => fun u : U m => (1 + u.val ^ k i).det) (fun i _ => Virtual.factor m (k i))
  convert (virtualRing m).pow_mem h n using 1
  funext u
  simp only [Q, Pi.pow_apply, Finset.prod_apply]

end Bergman
