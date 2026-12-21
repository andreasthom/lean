module

public import Bergman.Average

/-! Cancel common subrepresentations until the negative part vanishes.
The remaining representation realizes the desired trace. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix Module Rigidity
open scoped Matrix ComplexOrder

namespace Supported
variable {m d : ℕ} (L R : Supported m d)

lemma dual {B : Mat d} (h : ∀ g, L.op g * B = B * R.op g) (g) :
    R.op g * Bᴴ = Bᴴ * L.op g := by
  simpa only [L.inv, R.inv, conjTranspose_mul, conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (h g⁻¹).symm

lemma piece (h : PositiveType (L.diff R)) (hn : R.op 1 ≠ 0) :
    ∃ C : Mat d, C ≠ 0 ∧ Partial C ∧ C * R.op 1 = C ∧
      ∀ g, L.op g * C = C * R.op g := by
  obtain ⟨B,hb,_,hr,hi⟩ := L.average R h hn
  obtain ⟨H,hn',hs,hh,hc⟩ := inverse_root (posSemidef_conjTranspose_mul_self B)
    (mt conjTranspose_mul_self_eq_zero.mp hb)
  have he : B * H ≠ 0 := by
    intro hz
    apply hn'
    rw [← hh, Matrix.mul_assoc H (Bᴴ * B), Matrix.mul_assoc Bᴴ, hz, mul_zero,
      mul_zero, zero_mul]
  have hg (g) : R.op g * H = H * R.op g := by
    apply hc
    rw [← Matrix.mul_assoc, L.dual R hi g, Matrix.mul_assoc, hi g, Matrix.mul_assoc]
  refine ⟨B*H,he,?_,?_,?_⟩
  · unfold Partial
    rw [conjTranspose_mul,hs]
    calc
      _ = B * (H * (Bᴴ * B) * H * H) := by
        conv_rhs => rw [Matrix.mul_assoc H (Bᴴ * B) H, hc (Bᴴ * B) rfl]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hh]
  · rw [Matrix.mul_assoc, ← hg, ← Matrix.mul_assoc, hr]
  · intro g
    rw [← Matrix.mul_assoc, hi g, Matrix.mul_assoc, hg, Matrix.mul_assoc]

def dimension (R : Supported m d) := finrank ℂ (LinearMap.range (R.op 1).mulVecLin)

lemma shrink {P Q : Mat d} (h : P * Q = Q) (h' : Q * P = Q)
    (hi : Q * Q = Q) (hne : Q ≠ 0) :
    LinearMap.range (P * (1 - Q)).mulVecLin < LinearMap.range P.mulVecLin := by
  constructor
  · rintro _ ⟨v,rfl⟩
    exact ⟨(1-Q) *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, mulVec_mulVec]⟩
  · intro hle
    apply hne
    apply Matrix.mulVec_injective
    funext v
    have mem : Q *ᵥ v ∈ LinearMap.range P.mulVecLin :=
      ⟨Q *ᵥ v, by rw [Matrix.mulVecLin_apply, mulVec_mulVec, h]⟩
    obtain ⟨w,hw⟩ := hle mem
    have e : Q * (P * (1-Q)) = 0 := by
      rw [← Matrix.mul_assoc, h', Matrix.mul_sub, mul_one, hi, sub_self]
    have hh := congrArg (fun x => Q *ᵥ x) hw
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, e, hi, zero_mulVec] at hh
    exact hh.symm.trans (zero_mulVec _).symm

lemma step (h : PositiveType (L.diff R)) (hn : R.op 1 ≠ 0) :
    ∃ L' R' : Supported m d, L'.diff R' = L.diff R ∧ R'.dimension < R.dimension := by
  obtain ⟨C,hc,hp,hr,hi⟩ := L.piece R h hn
  let P := C * Cᴴ
  let Q := Cᴴ * C
  have p1 : P * P = P := by unfold P; rw [← Matrix.mul_assoc, hp]
  have q1 : Q * Q = Q := by
    unfold Q
    rw [Matrix.mul_assoc Cᴴ, ← Matrix.mul_assoc C, hp]
  have p2 (g) : L.op g * P = P * L.op g := by
    unfold P
    rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, L.dual R hi, Matrix.mul_assoc]
  have q2 (g) : R.op g * Q = Q * R.op g := by
    unfold Q
    rw [← Matrix.mul_assoc, L.dual R hi, Matrix.mul_assoc, hi, Matrix.mul_assoc]
  have q3 : Q * R.op 1 = Q := by unfold Q; rw [Matrix.mul_assoc,hr]
  refine ⟨L.cut P (by simp [P]) p1 p2, R.cut Q (by simp [Q]) q1 q2, ?_, ?_⟩
  · funext g
    change (L.op g * (1-P)).trace - (R.op g * (1-Q)).trace =
      (L.op g).trace - (R.op g).trace
    have he : (L.op g * P).trace = (R.op g * Q).trace := by
      unfold P Q
      rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc C, trace_mul_comm C, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.mul_sub, mul_one, mul_one, trace_sub, trace_sub, he]
    ring
  · exact Submodule.finrank_lt_finrank_of_lt
      (shrink ((q2 1).trans q3) q3 q1 (mt conjTranspose_mul_self_eq_zero.mp hc))

lemma realize (h : PositiveType (L.diff R)) : Genuine (L.diff R) := by
  classical
  let ok (n : ℕ) := ∃ X Y : Supported m d, X.diff Y = L.diff R ∧ Y.dimension = n
  have hex : ∃ n, ok n := ⟨_,L,R,rfl,rfl⟩
  obtain ⟨X,Y,he,hd⟩ := Nat.find_spec hex
  have hz : Y.op 1 = 0 := by
    by_contra hn
    obtain ⟨X',Y',he',hd'⟩ := X.step Y (he.symm ▸ h) hn
    exact hd'.not_ge (hd.trans_le (Nat.find_min' hex (m := Y'.dimension)
      ⟨X',Y',he'.trans he,rfl⟩))
  have hy (g) : Y.op g = 0 := by simpa [hz] using (Y.left g).symm
  rw [← he]
  have he' : X.diff Y = (fun g => (X.op g).trace) := by
    funext g
    simp [diff, hy]
  rw [he']
  exact X.genuine

end Supported

theorem positive_virtual {m : ℕ} {f : U m → ℂ} (hv : f ∈ virtualRing m)
    (hp : PositiveType f) : Genuine f := by
  obtain ⟨a,b,⟨r,ρ,rfl⟩,⟨s,σ,rfl⟩,rfl⟩ := hv
  obtain ⟨L,hL⟩ : ∃ L : Supported m (r+s), ∀ g, (L.op g).trace = tr (ρ g) :=
    ⟨Supported.pad s ρ,Supported.pad_trace s ρ⟩
  obtain ⟨R,hR⟩ : ∃ R : Supported m (r+s), ∀ g, (R.op g).trace = tr (σ g) := by
    rw [Nat.add_comm]
    exact ⟨Supported.pad r σ,Supported.pad_trace r σ⟩
  have he : (fun g => tr (ρ g)) - (fun g => tr (σ g)) = L.diff R := by
    funext g
    simp only [Pi.sub_apply, Supported.diff, hL, hR]
  rw [he] at hp ⊢
  exact L.realize R hp

/-- The character assertion in Proposition C uses no signed expansion. -/
theorem propositionC_realizable {m s : ℕ} (cd : CatlinDAngelo m) (k : Fin s → ℕ)
    (hk : ∃ j, k j = 1) :
    ∃ N : ℕ, ∀ n ≥ N, Realizable m (binomials k ^ n) := by
  obtain ⟨N,hN⟩ := eventual_positive_type cd k hk
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨d,ρ,hρ⟩ := positive_virtual (virtual_Q k n) (hN n hn)
  exact ⟨d,ρ,fun u => (congrFun hρ.symm u).trans (det_binomials k n u).symm⟩

theorem characters_of_catlin (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    EventualCharacters := by
  intro m hm s k hk
  obtain ⟨N,hN⟩ := propositionC_realizable (cd m hm) k hk
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨d,ρ,e⟩ := hN n hn
  exact ⟨d,ρ,fun u => (e u).trans (det_binomials k n u)⟩

end Bergman
