module
public import NonSofic.Walks
@[expose] public noncomputable section
namespace NonSofic.Girth

section Field
variable {k : Type} [Field k]
local notation "V" => Fin 5 → k

def On (x l : V) := label x (l 0) = l

theorem param {x l : V} (h : On x l) : point l (x 0) = x := by
  exact (congrArg (fun m => point m (x 0)) h).symm.trans (point_label x _)

theorem diff_t {x y l : V} (hx : On x l) (hy : On y l) (h : x ≠ y) : y 0 - x 0 ≠ 0 := by
  intro he
  exact h ((param hx).symm.trans ((congrArg (point l) (sub_eq_zero.mp he).symm).trans (param hy)))

theorem diff_a {x l m : V} (hl : On x l) (hm : On x m) (h : l ≠ m) : l 0 - m 0 ≠ 0 := by
  intro he
  exact h (hl.symm.trans ((congrArg (label x) (sub_eq_zero.mp he)).trans hm))

theorem second {x l : V} (hx : On x l) : l 1 = x 1 + l 0 * x 0 :=
  (congrFun hx 1).symm

/-- A linear functional on points. Its increment along a line with first
two label coordinates a,b is Δt (α b + β a + γ) (a − d). -/
def F (α β γ d : k) (x : V) :=
  α * (x 4 + d*x 2) + β * (x 3 + d*x 1) + γ * (-x 1 - d*x 0)

theorem step (α β γ d : k) {x y l : V} (hx : On x l) (hy : On y l) :
    F α β γ d y - F α β γ d x =
    (y 0 - x 0) * (α*l 1 + β*l 0 + γ) * (l 0 - d) := by
  conv_lhs => rw [← param hx,← param hy]
  simp [F,point]
  ring

theorem four {x y a b : V} (h0 : On x a) (h1 : On y a) (h2 : On y b) (h3 : On x b)
    (hxy : x ≠ y) (hab : a ≠ b) : False := by
  have ha := step 0 0 1 (b 0) h0 h1
  have hb := step 0 0 1 (b 0) h2 h3
  have hz : (y 0-x 0)*(a 0-b 0) = 0 := by linear_combination -ha - hb
  exact mul_ne_zero (diff_t h0 h1 hxy) (diff_a h1 h2 hab) hz

theorem six {x y z a b c : V} (h0 : On x a) (h1 : On y a) (h2 : On y b)
    (h3 : On z b) (h4 : On z c) (h5 : On x c) (hab : a ≠ b) (hyz : y ≠ z)
    (hbc : b ≠ c) : False := by
  have ha := step 0 1 (-a 0) (c 0) h0 h1
  have hb := step 0 1 (-a 0) (c 0) h2 h3
  have hc := step 0 1 (-a 0) (c 0) h4 h5
  have hz : (z 0-y 0)*(b 0-a 0)*(b 0-c 0) = 0 := by linear_combination -ha - hb - hc
  exact mul_ne_zero (mul_ne_zero (diff_t h2 h3 hyz) (diff_a h2 h1 hab.symm))
    (diff_a h3 h4 hbc) hz

theorem eight {x y z w a b c d : V} (h0 : On x a) (h1 : On y a) (h2 : On y b)
    (h3 : On z b) (h4 : On z c) (h5 : On w c) (h6 : On w d) (h7 : On x d)
    (hyz : y ≠ z) (hbc : b ≠ c) (hzw : z ≠ w) (hcd : c ≠ d) : False := by
  have ha := step 1 (-y 0) (-y 1) (d 0) h0 h1
  have hb := step 1 (-y 0) (-y 1) (d 0) h2 h3
  have hc := step 1 (-y 0) (-y 1) (d 0) h4 h5
  have hd := step 1 (-y 0) (-y 1) (d 0) h6 h7
  rw [second h1] at ha
  rw [second h2] at hb
  have hmid : c 1 - y 0 * c 0 - y 1 = (c 0-b 0)*(z 0-y 0) := by
    linear_combination second h4 - second h3 + second h2
  have hz : (w 0-z 0)*((c 0-b 0)*(z 0-y 0))*(c 0-d 0) = 0 := by
    rw [← hmid]
    linear_combination -ha - hb - hc - hd
  exact mul_ne_zero (mul_ne_zero (diff_t h4 h5 hzw)
    (mul_ne_zero (diff_a h4 h3 hbc.symm) (diff_t h2 h3 hyz))) (diff_a h5 h6 hcd) hz

/-- Choosing the first coordinate parametrizes each of the two kinds
of neighbourhood. Over a finite field both have cardinality |k|. -/
def labelsAt (x : V) : k ≃ {l : V // On x l} where
  toFun a := ⟨label x a, rfl⟩
  invFun l := l.val 0
  left_inv _ := rfl
  right_inv l := Subtype.ext l.property

def pointsOn (l : V) : k ≃ {x : V // On x l} where
  toFun t := ⟨point l t, label_point l t⟩
  invFun x := x.val 0
  left_inv _ := rfl
  right_inv x := Subtype.ext (param x.property)

theorem regular (x l : V) :
    Nat.card {m : V // On x m} = Nat.card k ∧ Nat.card {y : V // On y l} = Nat.card k :=
  ⟨Nat.card_congr (labelsAt x).symm, Nat.card_congr (pointsOn l).symm⟩

theorem to_line {s t : V ⊕ V} {x : V} (hs : s = .inr x) (h : Incidence s t) :
    ∃ a : V, t = .inl a ∧ On x a := by
  subst s
  obtain ⟨l,y,hl,he⟩ := h
  simp only [Ends,Sum.inr.injEq,Sum.inr_ne_inl,false_and,false_or] at he
  exact ⟨l,he.2,he.1.symm ▸ hl⟩

theorem to_point {s t : V ⊕ V} {a : V} (hs : s = .inl a) (h : Incidence s t) :
    ∃ x : V, t = .inr x ∧ On x a := by
  subst s
  obtain ⟨l,y,hl,he⟩ := h
  simp only [Ends,Sum.inl.injEq,Sum.inl_ne_inr,false_and,or_false] at he
  exact ⟨y,he.2,he.1.symm ▸ hl⟩

omit [Field k] in
theorem next_ne {n : ℕ} {v : ℕ → V ⊕ V}
    (h : ∀ j, j+2 < n → v j ≠ v (j+2)) {j : ℕ} (hj : j+2 < n)
    {f : V → V ⊕ V} {x y : V} (hx : v j = f x) (hy : v (j+2) = f y) : x ≠ y :=
  fun he => h j hj (hx.trans ((congrArg f he).trans hy.symm))

theorem from_point (n : ℕ) (v : ℕ → V ⊕ V) (hn : 3 ≤ n) (he : v 0 = v n)
    (hc : ∀ j, j < n → Incidence (v j) (v (j+1)))
    (hr : ∀ j, j+2 < n → v j ≠ v (j+2)) (x : V) (e0 : v 0 = .inr x) : 10 ≤ n := by
  have oddEnd {j : ℕ} {l : V} (h : v j = .inl l) : n ≠ j := by
    rintro rfl
    have := e0.symm.trans (he.trans h)
    cases this
  have evenEnd {j : ℕ} {y : V} (h : v j = .inr y) (hj : n = j) : y = x := by
    subst j; exact Sum.inr.inj (h.symm.trans (he.symm.trans e0))
  obtain ⟨a,e1,h0⟩ := to_line e0 (hc 0 (by omega))
  obtain ⟨y,e2,h1⟩ := to_point e1 (hc 1 (by omega))
  obtain ⟨b,e3,h2⟩ := to_line e2 (hc 2 (by omega))
  have h3' := oddEnd e3
  obtain ⟨z,e4,h3⟩ := to_point e3 (hc 3 (by omega))
  have hab := next_ne hr (j := 1) (by omega) e1 e3
  by_cases hn4 : n = 4
  · have := evenEnd e4 hn4
    subst z
    exact (four h0 h1 h2 h3 (next_ne hr (j := 0) (by omega) e0 e2) hab).elim
  obtain ⟨c,e5,h4⟩ := to_line e4 (hc 4 (by omega))
  have h5' := oddEnd e5
  obtain ⟨w,e6,h5⟩ := to_point e5 (hc 5 (by omega))
  have hyz := next_ne hr (j := 2) (by omega) e2 e4
  have hbc := next_ne hr (j := 3) (by omega) e3 e5
  by_cases hn6 : n = 6
  · have := evenEnd e6 hn6
    subst w
    exact (six h0 h1 h2 h3 h4 h5 hab hyz hbc).elim
  obtain ⟨d,e7,h6⟩ := to_line e6 (hc 6 (by omega))
  have h7' := oddEnd e7
  obtain ⟨x',e8,h7⟩ := to_point e7 (hc 7 (by omega))
  by_cases hn8 : n = 8
  · have := evenEnd e8 hn8
    subst x'
    exact (eight h0 h1 h2 h3 h4 h5 h6 h7 hyz hbc
      (next_ne hr (j := 4) (by omega) e4 e6) (next_ne hr (j := 5) (by omega) e5 e7)).elim
  obtain ⟨_,e9,_⟩ := to_line e8 (hc 8 (by omega))
  have := oddEnd e9
  omega

end Field

/-- Direct proof for D(5,q). Rotating a walk based at a label can introduce
a reversal at the final internal vertex. The preceding lemma never uses it. -/
theorem ten (k : Type) [Field k] : GirthTen k := by
  intro n v hn he hc hr
  have hn3 : 3 ≤ n := by
    by_contra! h
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · obtain ⟨l,x,_,h⟩ := hc 0 hn
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂] at he
    · exact hr 0 (by decide) he
  cases h : v 0 with
  | inr x => exact from_point n v hn3 he hc (fun j hj => hr j hj.le) x h
  | inl l =>
    obtain ⟨x,hx,_⟩ := to_point h (hc 0 hn)
    let w : ℕ → (Fin 5 → k) ⊕ (Fin 5 → k) := fun j => if j < n then v (j+1) else v 1
    apply from_point n w hn3 (by simp [w]) _ _ x (by simpa [w,hn] using hx)
    · intro j hj
      dsimp [w]
      rw [ite_eq_left hj]
      split
      · exact hc _ ‹_›
      · have ej : j+1 = n := by omega
        rw [ej,← he]; exact hc 0 hn
    · intro j hj
      simp only [w,ite_eq_left hj,ite_eq_left (show j < n by omega)]
      exact hr (j+1) (by omega)

end NonSofic.Girth
