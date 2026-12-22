module

public import Bergman.Circle
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Obtain weight 1 directly from point separation. This variation on
Lemma 4.1 avoids invoking the subgroup restriction theorem. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Function
open scoped Matrix Kronecker

universe u
variable {A : Type u} [Group A] [TopologicalSpace A] {m n : ℕ}

/-- The point-separation conclusion of Peter–Weyl. -/
def PointSeparation (A : Type u) [Group A] [TopologicalSpace A] : Prop :=
  ∀ x y : A, x ≠ y → ∃ d : ℕ, ∃ ρ : A →ₜ* U d, ρ x ≠ ρ y

lemma transpose_unitary (V : U m) : V.valᵀ ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, transpose_conjTranspose,
    ← conjTranspose_transpose, ← transpose_mul, show V.valᴴ * V.val = 1 from V.property.1,
    transpose_one]

/-- Dual unitary representation. -/
def dualRep (ρ : A →ₜ* U m) : A →ₜ* U m where
  toFun x := ⟨((ρ x)⁻¹).valᵀ, transpose_unitary ((ρ x)⁻¹)⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change ((ρ (x*y))⁻¹.val)ᵀ = ((ρ x)⁻¹.val)ᵀ * ((ρ y)⁻¹.val)ᵀ
    rw [map_mul, _root_.mul_inv_rev, Matrix.UnitaryGroup.mul_val, transpose_mul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp (map_continuous ρ).inv).matrix_transpose

/-- Tensor product in the standard basis indexed by Fin (m*n). -/
def tensorRep (ρ : A →ₜ* U m) (σ : A →ₜ* U n) : A →ₜ* U (m*n) where
  toFun x := ⟨((ρ x).val ⊗ₖ (σ x).val).submatrix finProdFinEquiv.symm finProdFinEquiv.symm, by
    have hu := kronecker_mem_unitary (ρ x).property (σ x).property
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, show ((ρ x).val ⊗ₖ (σ x).val) * ((ρ x).val ⊗ₖ (σ x).val)ᴴ = 1
        from hu.2, submatrix_one_equiv]⟩
  map_one' := by
    apply Subtype.ext
    simp only [map_one, Matrix.UnitaryGroup.one_val, one_kronecker_one, submatrix_one_equiv]
  map_mul' x y := by
    apply Subtype.ext
    simp only [map_mul, Matrix.UnitaryGroup.mul_val, mul_kronecker_mul, submatrix_mul_equiv]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    let a : Fin m × Fin n := finProdFinEquiv.symm i
    let b : Fin m × Fin n := finProdFinEquiv.symm j
    exact ((continuous_subtypeVal.comp (map_continuous ρ)).matrix_elem a.1 b.1).mul
      ((continuous_subtypeVal.comp (map_continuous σ)).matrix_elem a.2 b.2)

variable (i : Circle →ₜ* A)

def Occurs (a : ℤ) : Prop :=
  ∃ (m : ℕ) (ρ : A →ₜ* U m) (w : Fin m → ℤ),
    (∃ j, w j = a) ∧ ∀ z, (ρ (i z)).val = diagonal (fun j => (z : ℂ)^w j)

lemma occurs_zero : Occurs i 0 := by
  let ρ : A →ₜ* U 1 :=
    { toFun := fun _ => 1, map_one' := rfl, map_mul' := by simp,
      continuous_toFun := continuous_const }
  exact ⟨1,ρ,fun _ => 0,⟨0,rfl⟩,fun z => by change (1 : Mat 1) = _; simp⟩

lemma occurs_neg {a : ℤ} (ha : Occurs i a) : Occurs i (-a) := by
  obtain ⟨m,ρ,w,⟨j,rfl⟩,hw⟩ := ha
  refine ⟨m,dualRep ρ,fun l => -w l,⟨j,rfl⟩,fun z => ?_⟩
  change ((ρ (i z))⁻¹.val)ᵀ = _
  rw [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose, hw, diagonal_conjTranspose,
    diagonal_transpose]
  congr 1
  funext l
  change star ((z : ℂ)^w l) = _
  rw [Complex.star_def, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow,
    _root_.zpow_neg]

lemma occurs_add {a b : ℤ} (ha : Occurs i a) (hb : Occurs i b) : Occurs i (a+b) := by
  obtain ⟨m,ρ,w,⟨j,rfl⟩,hw⟩ := ha
  obtain ⟨n,σ,v,⟨l,rfl⟩,hv⟩ := hb
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  refine ⟨m*n,tensorRep ρ σ,fun p => w (e.symm p).1 + v (e.symm p).2,
    ⟨e (j,l),by simp⟩,fun z => ?_⟩
  change ((ρ (i z)).val ⊗ₖ (σ (i z)).val).submatrix e.symm e.symm = _
  rw [hw, hv, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext p
  exact (zpow_add₀ z.coe_ne_zero _ _).symm

def occurring : AddSubgroup ℤ where
  carrier := {a | Occurs i a}
  zero_mem' := occurs_zero i
  add_mem' := occurs_add i
  neg_mem' := occurs_neg i

/-- The annihilator of the subgroup of occurring weights is trivial. -/
lemma detects_circle (hi : Injective i) (pw : PointSeparation A)
    (z : Circle) (hz : ∀ a ∈ occurring i, (z : ℂ)^a = 1) : z = 1 := by
  by_contra he
  obtain ⟨d,ρ,hρ⟩ := pw (i z) (i 1) (hi.ne he)
  obtain ⟨v,w,hw⟩ := circle_splits (ρ.comp i)
  have hall (j : Fin d) : (z : ℂ)^w j = 1 :=
    hz _ (show Occurs i (w j) from ⟨d,conjugate v ρ,w,⟨j,rfl⟩,hw⟩)
  have e : v * ρ (i z) * v⁻¹ = v * ρ (i 1) * v⁻¹ := by
    apply Subtype.ext
    change (v * (ρ.comp i) z * v⁻¹).val = (v * (ρ.comp i) 1 * v⁻¹).val
    rw [hw, hw]
    simp [hall]
  exact hρ (mul_left_cancel (mul_right_cancel e))

lemma generator_one (S : AddSubgroup ℤ)
    (h : ∀ z : Circle, (∀ a ∈ S, (z : ℂ)^a = 1) → z = 1) : (1 : ℤ) ∈ S := by
  obtain ⟨g,hg⟩ := exists_zsmul_surjective S
  let n := g.val.natAbs
  have hd (a : ℤ) (ha : a ∈ S) : (n : ℤ) ∣ a := by
    rw [show n = g.val.natAbs from rfl, Int.natAbs_dvd]
    obtain ⟨k,hk⟩ := hg ⟨a,ha⟩
    have he := congrArg Subtype.val hk
    simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_id] at he
    exact ⟨k,by rw [mul_comm]; exact he.symm⟩
  have hn : n ≠ 0 := by
    intro e
    apply Circle.exp_pi_ne_one
    apply h
    intro a ha
    have ha' := hd a ha
    simp [e] at ha'
    simp [ha']
  have hn1 : n = 1 := by
    by_contra hn1
    have hp := Complex.isPrimitiveRoot_exp n hn
    let z : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr (hp.norm'_eq_one hn)⟩
    apply hp.ne_one (by omega)
    apply (Circle.coe_eq_one (x := z)).mpr
    apply h
    intro a ha
    obtain ⟨k,rfl⟩ := hd a ha
    rw [_root_.zpow_mul, _root_.zpow_natCast, show (z : ℂ)^n = 1 from hp.pow_eq_one, _root_.one_zpow]
  have hnS : (n : ℤ) ∈ S :=
    (AddSubgroup.zmultiples_le.mpr g.property)
      (Int.mem_zmultiples_iff.mpr (Int.dvd_natAbs.mpr (dvd_refl _)))
  simpa [hn1] using hnS

/-- In particular the weight 1 occurs in a representation of the ambient group. -/
theorem restriction_one (hi : Injective i)
    (pw : PointSeparation A) : Nonempty (Seed i) := by
  have h : Occurs i 1 := generator_one (occurring i) (detects_circle i hi pw)
  obtain ⟨m,ρ,w,hw,diag⟩ := h
  exact ⟨⟨m,ρ,w,hw,diag⟩⟩

end Bergman
