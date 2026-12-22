module
public import NonSofic.Lines

@[expose] public noncomputable section
namespace NonSofic

def Ends {V : Type} (u v a b : V) := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def Incidence {k : Type} [Field k] (u v : (Fin 5 → k) ⊕ (Fin 5 → k)) : Prop :=
  ∃ l x : Fin 5 → k, label x (l ⟨0, by decide⟩) = l ∧ Ends u v (.inl l) (.inr x)

/-- Lazebnik, Ustimenko and Woldar, Bull. AMS 32 (1995), Proposition
2.1(iii), k = 5. Girth in the equivalent form excluding short closed
walks with no internal reversal. No condition at the base point. -/
def GirthTen (k : Type) [Field k] : Prop :=
  ∀ (n : ℕ) (v : ℕ → (Fin 5 → k) ⊕ (Fin 5 → k)), 0 < n → v 0 = v n →
  (∀ j, j < n → Incidence (v j) (v (j+1))) →
  (∀ j, j + 2 ≤ n → v j ≠ v (j+2)) → 10 ≤ n

theorem retained_incidence (x : P) (i : inc x) :
    label x (matching i.val 0) = matching i.val := by
  have he := ((mem_inc x i.val).mp i.property).2.1
  exact (matching.apply_symm_apply _).symm.trans (congrArg matching he)

variable {A B T : Type}
def Corner (a : T → A) (b : T → B) (t : T) (u v : A ⊕ B) :=
  Ends u v (.inl (a t)) (.inr (b t))

def Reduced (a : T → A) (b : T → B) (n : ℕ) (v : ℕ → A ⊕ B) (t : ℕ → T) :=
  0 < n ∧ (∀ j, j < n → Corner a b (t j) (v j) (v (j+1))) ∧
  ∀ j, j+2 ≤ n → t j ≠ t (j+1)

def LinkBound (a : T → A) (b : T → B) (m : ℕ) :=
  ∀ n v t, Reduced a b n v t → v 0 = v n → m ≤ n

def Separated (a : T → A) (b : T → B) (i j : A) :=
  ∀ n v t, Reduced a b n v t → v 0 = .inl i → v n = .inl j → 10 ≤ n

theorem simple_link {a : T → A} {b : T → B}
    (hu : ∀ s t, a s = a t → b s = b t → s = t) : LinkBound a b 4 := by
  intro n v t h he
  obtain ⟨hn,hc,hr⟩ := h
  by_contra! hsmall
  have h0 := hc 0 hn
  have h13 : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h13 with rfl | rfl | rfl
  · rcases h0 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2] at he
  · have h1 := hc 1 (by decide)
    apply hr 0 (by decide)
    rcases h0 with ⟨p,q⟩ | ⟨p,q⟩ <;> rcases h1 with ⟨s,u⟩ | ⟨s,u⟩ <;>
      simp only [Nat.reduceAdd] at * <;> grind
  · have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    unfold Corner Ends at h0 h1 h2
    grind

theorem immersion {a : T → A} {b : T → B} (pa : A → P) (pb : B → P)
    (hi : ∀ t, label (pb (b t)) (pa (a t) 0) = pa (a t))
    (ha : ∀ s t, a s = a t → pb (b s) = pb (b t) → s = t)
    (hb : ∀ s t, b s = b t → pa (a s) = pa (a t) → s = t)
    (g : GirthTen K) {n v t} (hr : Reduced a b n v t)
    (hclose : Sum.map pa pb (v 0) = Sum.map pa pb (v n)) : 10 ≤ n := by
  obtain ⟨hn,hc,ht⟩ := hr
  apply g n (fun j => Sum.map pa pb (v j)) hn hclose
  · intro j hj
    refine ⟨pa (a (t j)), pb (b (t j)), hi _, ?_⟩
    rcases hc j hj with ⟨p,q⟩ | ⟨p,q⟩ <;> simp [p,q,Ends]
  · intro j hj he
    apply ht j hj
    have e₁ := hc j (by omega)
    have e₂ := hc (j+1) (by omega)
    rcases e₁ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases e₂ with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
    · cases h₂.symm.trans h₃
    · rw [h₁,h₄] at he
      exact hb _ _ (Sum.inr.inj (h₂.symm.trans h₃)) (Sum.inl.inj he)
    · rw [h₁,h₄] at he
      exact ha _ _ (Sum.inl.inj (h₂.symm.trans h₃)) (Sum.inr.inj he)
    · cases h₂.symm.trans h₃

end NonSofic
