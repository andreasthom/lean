module

public import Bergman.Virtual
public import Bergman.Rigidity

/-! A representation on a subspace, expressed on the ambient space
by letting each operator vanish on its orthogonal complement. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Module
open scoped Matrix ComplexOrder

structure Supported (m d : ℕ) where
  op : U m → Mat d
  cont : Continuous op
  mul : ∀ x y, op (x*y) = op x * op y
  inv : ∀ x, op x⁻¹ = (op x)ᴴ

namespace Supported
variable {m d n : ℕ}

lemma left (L : Supported m d) (x) : L.op 1 * L.op x = L.op x := by rw [← L.mul, one_mul]
lemma right (L : Supported m d) (x) : L.op x * L.op 1 = L.op x := by rw [← L.mul, mul_one]
lemma self (L : Supported m d) : (L.op 1)ᴴ = L.op 1 := by rw [← L.inv, inv_one]

def pad (n : ℕ) (ρ : U m →ₜ* U d) : Supported m (d+n) :=
  let e := (finSumFinEquiv (m := d) (n := n)).symm
  { op := fun g => (Matrix.fromBlocks (ρ g).val 0 0 (0 : Mat n)).submatrix e e
    cont := ((continuous_subtypeVal.comp (map_continuous ρ)).matrix_fromBlocks
      continuous_const continuous_const continuous_const).matrix_submatrix _ _
    mul := fun x y => by
      simp only [map_mul, Matrix.UnitaryGroup.mul_val, submatrix_mul_equiv,
        fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    inv := fun x => by
      simp only [map_inv, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose,
        conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero] }

lemma pad_trace (n : ℕ) (ρ : U m →ₜ* U d) (x : U m) :
    ((pad n ρ).op x).trace = tr (ρ x) := by
  let M := Matrix.fromBlocks (ρ x).val 0 0 (0 : Mat n)
  calc
    _ = M.trace := finSumFinEquiv.symm.sum_comp (fun i => M i i)
    _ = _ := by simp [M, tr]

lemma compress {P : Mat d} (hs : Pᴴ = P) (hh : P * P = P) :
    ∃ n : ℕ, ∃ V : Matrix (Fin d) (Fin n) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  classical
  have hp : P.IsHermitian := hs
  let a (i) := (hp.eigenvalues i : ℂ)
  let U := hp.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Mat d) U
  have he : P = e (diagonal a) := hp.spectral_theorem
  have idem : diagonal a * diagonal a = diagonal a := by
    have h := hh
    rw [he, ← map_mul e] at h
    exact e.injective h
  have ha (i) : a i = 0 ∨ a i = 1 := by
    have h := congrArg (fun M => M i i) idem
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
    exact mul_eq_zero.mp (show a i * (a i - 1) = 0 by rw [mul_sub,h,mul_one,sub_self]) |>.imp_right
      sub_eq_zero.mp
  let s := Finset.univ.filter (fun i => a i = 1)
  let t : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let j (i) := (t i).val
  let V := U.val.submatrix (Equiv.refl _) j
  refine ⟨_,V,?_,?_⟩
  · unfold V
    rw [conjTranspose_submatrix, submatrix_mul_equiv,
      show U.valᴴ * U.val = 1 from U.property.1]
    exact submatrix_one j (Subtype.val_injective.comp t.injective)
  · rw [he, show e (diagonal a) = U.val * diagonal a * U.valᴴ by rfl]
    ext r c
    let f (i : Fin d) := U.val r i * star (U.val c i)
    calc
      _ = ∑ i : s, f i.val := t.sum_comp (fun i => f i.val)
      _ = ∑ i ∈ s, f i := (Finset.sum_subtype s (p := fun i => i ∈ s)
        (fun _ => Iff.rfl) f).symm
      _ = _ := by
        rw [show s = Finset.univ.filter (fun i => a i = 1) by rfl, Finset.sum_filter,
          Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro i _
        rcases ha i with h|h <;> simp [h, f, mul_diagonal]

lemma genuine (L : Supported m d) : Genuine (fun g => (L.op g).trace) := by
  obtain ⟨n,V,hv,hp⟩ := compress L.self (L.left 1)
  let F (x) := Vᴴ * L.op x * V
  have h1 : F 1 = 1 := by
    unfold F
    rw [← hp, ← Matrix.mul_assoc, hv, Matrix.one_mul, hv]
  have hmul (x y) : F (x*y) = F x * F y := by
    unfold F
    rw [L.mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hp, ← Matrix.mul_assoc (L.op 1), L.left]
  have hadj (x) : F x⁻¹ = (F x)ᴴ := by
    simp [F, L.inv, Matrix.mul_assoc]
  let ρ : U m →ₜ* U n := {
    toFun := fun x => ⟨F x, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← hadj, ← hmul, mul_inv_cancel, h1]⟩
    map_one' := Subtype.ext h1
    map_mul' := fun x y => Subtype.ext (hmul x y)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact ((continuous_const (y := Vᴴ)).matrix_mul L.cont).matrix_mul (continuous_const (y := V)) }
  refine ⟨n,ρ,funext fun x => ?_⟩
  change _ = (Vᴴ * L.op x * V).trace
  rw [Matrix.trace_mul_cycle, hp, L.left]

def cut (L : Supported m d) (P : Mat d) (hs : Pᴴ = P) (hi : P * P = P)
    (hc : ∀ g, L.op g * P = P * L.op g) : Supported m d where
  op g := L.op g * (1 - P)
  cont := L.cont.mul continuous_const
  inv g := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hs, ← L.inv,
      Matrix.mul_sub, Matrix.sub_mul, hc, mul_one, one_mul]
  mul g h := by
    have he : (1 - P) * L.op h = L.op h * (1 - P) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hc, one_mul, mul_one]
    have he' : (1-P)*(1-P) = 1-P := by
      rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, hi, sub_self, sub_zero]
    rw [L.mul, Matrix.mul_assoc (L.op g) (1-P), ← Matrix.mul_assoc (1-P), he,
      Matrix.mul_assoc (L.op h), he', Matrix.mul_assoc]

end Supported
end Bergman
