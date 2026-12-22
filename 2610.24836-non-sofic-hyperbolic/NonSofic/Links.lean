module
public import NonSofic.Walks
public import NonSofic.Contradiction
@[expose] public noncomputable section
namespace NonSofic

abbrev AE := J × U × U
abbrev LE := Σ x : P, U × ZMod (sx x)
abbrev RE := Σ x : P, U × ZMod (tx x)
def kept (x : P) (i : inc x) : J := ⟨i.val,((mem_inc x i.val).mp i.property).1⟩
def ea : Face → AE | ⟨x,i,u,v⟩ => (kept x i,u,v)
def el : Face → LE | ⟨x,i,u,v⟩ => ⟨x,u,jl x i v⟩
def er : Face → RE | ⟨x,i,u,v⟩ => ⟨x,v,kr x i u⟩
def proj (a : AE) : P := matching a.1.val

theorem corner_O (f g : Face) (hl : el f = el g) (hr : er f = er g) : f = g := by
  obtain ⟨x,i,u,v⟩ := f
  obtain ⟨y,j,a,b⟩ := g
  have he : x = y := congrArg Sigma.fst hl
  subst y
  simp only [el,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] at hl
  simp only [er,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] at hr
  obtain ⟨rfl,hj⟩ := hl
  obtain ⟨rfl,hk⟩ := hr
  have hi : i = j := ((block x).shifted u v).injective (Prod.ext hj hk)
  rw [hi]

theorem corner_A (f g : Face) (ha : ea f = ea g) (hx : f.1 = g.1) : f = g := by
  obtain ⟨x,i,u,v⟩ := f
  obtain ⟨y,j,a,b⟩ := g
  change x = y at hx
  subst y
  simp only [ea,Prod.mk.injEq] at ha
  have hi : i = j := Subtype.ext (congrArg (fun z : J => z.val) ha.1)
  rw [hi,ha.2.1,ha.2.2]

theorem cast_inj {m : ℕ} (hm : r ≤ m) (u v : U)
    (he : (u.val : ZMod m) = (v.val : ZMod m)) : u = v := by
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (u.isLt.trans_le hm),
    Nat.mod_eq_of_lt (v.isLt.trans_le hm)] at he
  exact Fin.ext he

theorem corner_L (f g : Face) (hl : el f = el g) (ha : proj (ea f) = proj (ea g)) :
    f = g := by
  obtain ⟨x,i,u,v⟩ := f
  obtain ⟨y,j,a,b⟩ := g
  have he : x = y := congrArg Sigma.fst hl
  subst y
  have hi : i = j := Subtype.ext (matching.injective ha)
  subst j
  simp only [el,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] at hl
  have hv := cast_inj (hsx x) v b (add_left_cancel (show
    (show ZMod (sx x) from ((block x).coordinates i).1) + _ = _ from hl.2))
  rw [hl.1,hv]

theorem corner_R (f g : Face) (hr : er f = er g) (ha : proj (ea f) = proj (ea g)) :
    f = g := by
  obtain ⟨x,i,u,v⟩ := f
  obtain ⟨y,j,a,b⟩ := g
  have he : x = y := congrArg Sigma.fst hr
  subst y
  have hi : i = j := Subtype.ext (matching.injective ha)
  subst j
  simp only [er,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,true_and] at hr
  have hu := cast_inj (htx x) u a (add_left_cancel (show
    (show ZMod (tx x) from ((block x).coordinates i).2) + _ = _ from hr.2))
  rw [hu,hr.1]

def LinksOK {A L R T : Type} (a : T → A) (l : T → L) (b : T → R) :=
  LinkBound l b 4 ∧ LinkBound a l 10 ∧ LinkBound a b 10

/-- Lemma 4.1 in units of π/2 and π/5. -/
theorem links (g : GirthTen K) :
    LinksOK ea el er ∧ ∀ i j : AE, i.1 = j.1 →
      Separated ea el i j ∧ Separated ea er i j := by
  have hL := @immersion AE LE Face ea el proj Sigma.fst
    (by rintro ⟨x,i,u,v⟩; exact retained_incidence x i)
    (by rintro ⟨x,i,u,v⟩ ⟨y,j,a,b⟩ h e; exact corner_A _ _ h e) corner_L g
  have hR := @immersion AE RE Face ea er proj Sigma.fst
    (by rintro ⟨x,i,u,v⟩; exact retained_incidence x i)
    (by rintro ⟨x,i,u,v⟩ ⟨y,j,a,b⟩ h e; exact corner_A _ _ h e) corner_R g
  refine ⟨⟨simple_link corner_O,fun _ _ _ h e => hL h (congrArg _ e),
    fun _ _ _ h e => hR h (congrArg _ e)⟩,?_⟩
  intro i j he
  constructor
  · intro n v t h hi hj; apply hL h; simp [hi,hj,proj,he]
  · intro n v t h hi hj; apply hR h; simp [hi,hj,proj,he]

end NonSofic
