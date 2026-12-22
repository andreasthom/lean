module
public import NonSofic.Links

@[expose] public noncomputable section
namespace NonSofic

/-- Finite triangle complexes with vertices O,V,W and ordered faces O→V→W.
Each closed cell is embedded because the three vertices are distinct.
The two tree edges ensure connectivity. -/
structure Diagram where
  A : Type
  L : Type
  R : Type
  T : Type
  [fa : Fintype A]
  [fl : Fintype L]
  [fr : Fintype R]
  [ft : Fintype T]
  a : T → A
  l : T → L
  b : T → R
  cv : L
  cw : R

attribute [instance] Diagram.fa Diagram.fl Diagram.fr Diagram.ft

namespace Diagram
variable (D : Diagram)
abbrev Edge := D.A ⊕ D.L ⊕ D.R
def boundary (t : D.T) : FreeGroup D.Edge :=
  FreeGroup.of (.inr (.inl (D.l t))) * FreeGroup.of (.inl (D.a t)) *
    (FreeGroup.of (.inr (.inr (D.b t))))⁻¹
def relations : Set (FreeGroup D.Edge) :=
  Set.range D.boundary ∪ {FreeGroup.of (.inr (.inl D.cv)), FreeGroup.of (.inr (.inr D.cw))}
abbrev GroupOf := PresentedGroup D.relations
def edge (e : D.Edge) : D.GroupOf := PresentedGroup.of e
def mid (a : D.A) := D.edge (.inl a)
theorem face_relation (t : D.T) :
    D.edge (.inr (.inl (D.l t))) * D.mid (D.a t) *
    (D.edge (.inr (.inr (D.b t))))⁻¹ = 1 := by
  have he := PresentedGroup.one_of_mem (rels := D.relations) (x := D.boundary t)
    (Or.inl ⟨t,rfl⟩)
  rw [boundary,map_mul,map_mul,map_inv] at he
  exact he

theorem tree : D.edge (.inr (.inl D.cv)) = 1 ∧ D.edge (.inr (.inr D.cw)) = 1 :=
  ⟨PresentedGroup.one_of_mem (Or.inr (Or.inl rfl)),PresentedGroup.one_of_mem (Or.inr (Or.inr rfl))⟩
end Diagram

def complex : Diagram where
  A := AE
  L := LE
  R := RE
  T := Face
  a := ea
  l := el
  b := er
  cv := ⟨0,0,0⟩
  cw := ⟨0,0,0⟩

abbrev G := complex.GroupOf
def edgesA : Middle G := fun i u v =>
  if h : i ∈ J then complex.mid ((⟨i,h⟩ : J),u,v) else 1
def edgesL : Left G := fun x u j => complex.edge (.inr (.inl (⟨x,u,j⟩ : LE)))
def edgesR : Right G := fun x v k => complex.edge (.inr (.inr (⟨x,v,k⟩ : RE)))

theorem triangles_hold (x : P) (i : inc x) (u v : U) :
    tri edgesA edgesL edgesR x i u v = 1 := by
  unfold tri edgesA
  rw [dite_eq_left ((mem_inc x i.val).mp i.property).1]
  exact complex.face_relation (⟨x,i,u,v⟩ : Face)

theorem face_count : Fintype.card Face = r^2*((q-1)*q^5-s^5) := by
  have hh := triangles 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul] at hh
  have h : ((Fintype.card Face : ℕ) : ℝ) = (r:ℝ)^2*(((q:ℝ)-1)*q^5-(s:ℝ)^5) := by
    simp only [Face, Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
      Nat.cast_sum,Nat.cast_mul]
    simpa [mul_assoc,mul_comm,mul_left_comm,pow_two] using hh
  have hs : s^5 ≤ (q-1)*q^5 := by norm_num [s,q_val]
  exact_mod_cast (show (Fintype.card Face : ℝ) = ((r^2*((q-1)*q^5-s^5) : ℕ) : ℝ) by
    rw [Nat.cast_mul,Nat.cast_sub hs,Nat.cast_mul,Nat.cast_sub q_prime.pos]
    push_cast; exact h)

theorem edge_count :
    Fintype.card complex.Edge = (q-1)*q^4*r^2 + q^5*r*(2*h) := by
  have h1 (x : P) : sx x + tx x = 2*h := by unfold sx tx; split <;> norm_num [h]
  change Fintype.card (AE ⊕ LE ⊕ RE) = _
  simp only [AE,LE,RE,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,card_J,
    Fintype.card_prod,Fintype.card_fin,ZMod.card]
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add,h1]
  rw [Finset.sum_const,Finset.card_univ,card_P,smul_eq_mul]
  ring

theorem counts :
    Fintype.card complex.Edge - 2 = 10^12*(q-1)*q^4+6*10^17*q^5-2 ∧
    Fintype.card complex.Edge - 2 < 4*10^132 ∧
    Fintype.card Face = 10^12*(q-1)*q^5-10^7*(q-1)^5 ∧
    Fintype.card Face < 6*10^149 := by
  rw [edge_count,face_count]
  norm_num [s,r_val,q_val,h]

end NonSofic
