module
public import NonSofic.Blocks

@[expose] public noncomputable section
namespace NonSofic

variable {n : ℕ}

def err (σ τ : Sym n) : ℝ := (errors σ τ).card

theorem errTriangle (σ τ υ : Sym n) : err σ υ ≤ err σ τ + err τ υ := by
  have hs : errors σ υ ⊆ errors σ τ ∪ errors τ υ := by
    intro a ha
    simp only [errors,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and] at *
    by_cases h : σ a = τ a
    · exact Or.inr (fun he => ha (h.trans he))
    exact Or.inl h
  unfold err
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem leftErr (σ τ υ : Sym n) : err (σ * τ) (σ * υ) = err τ υ := by
  simp [err,errors,Equiv.Perm.mul_apply]

theorem rightErr (σ τ υ : Sym n) : err (σ * υ) (τ * υ) = err σ τ := by
  unfold err
  congr 1
  apply Finset.card_bij (fun a _ => υ a)
  · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ h => υ.injective h
  · intro b hb
    refine ⟨υ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp⟩
    simpa using (Finset.mem_filter.mp hb).2

theorem fixed_transfer (σ τ : Sym n) : (fixCount σ : ℝ) ≤ fixCount τ + err σ τ := by
  have hs : (Finset.univ.filter fun a => σ a = a) ⊆
      (Finset.univ.filter fun a => τ a = a) ∪ errors σ τ := by
    intro a ha
    simp only [errors,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and] at *
    by_cases he : σ a = τ a
    · exact Or.inl (he.symm.trans ha)
    exact Or.inr he
  unfold err fixCount
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

variable {G : Type} [Group G]

/-- §1. Values outside F are unconstrained. A map on F can be extended by 1. -/
def Sofic (H : Type) [Group H] : Prop :=
  ∀ F : Finset H, 1 ∈ F → ∀ ε : ℝ, 0 < ε →
  ∃ (m : ℕ) (_ : 0 < m) (φ : H → Sym m), φ 1 = 1 ∧
    (∀ a ∈ F, ∀ b ∈ F, a*b ∈ F → dH (φ a * φ b) (φ (a*b)) < ε) ∧
    ∀ a ∈ F, a ≠ 1 → (fixCount (φ a) : ℝ) / m < ε

/-- Lists in reverse path order make prefixes tails. True denotes inversion. -/
abbrev Word (G : Type) := List (G × Bool)
def letter {H : Type} [Group H] (f : G → H) (a : G × Bool) :=
  if a.2 then (f a.1)⁻¹ else f a.1
def readWord {H : Type} [Group H] (f : G → H) : Word G → H
  | [] => 1
  | a :: w => readWord f w * letter f a

def signs (w : Word G) := w.countP Prod.snd
def cost (w : Word G) := (w.length - 1) + signs w
open scoped Classical in
def needed : Word G → Finset G
  | [] => {1}
  | a :: w => {1,a.1,a.1⁻¹,readWord id w,readWord id (a :: w)} ∪ needed w

theorem last_mem (w : Word G) : readWord id w ∈ needed w := by
  classical
  cases w <;> simp [needed,readWord]

/-- §5. The error budget is (length − 1 + number of inverse letters) ε n. -/
theorem prefix_error (φ : G → Sym n) (h1 : φ 1 = 1) (F : Finset G) (B : ℝ)
    (hm : ∀ a ∈ F, ∀ b ∈ F, a*b ∈ F → err (φ a * φ b) (φ (a*b)) ≤ B)
    (w : Word G) (hw : needed w ⊆ F) :
    err (readWord φ w) (φ (readWord id w)) ≤ (cost w : ℝ)*B := by
  classical
  induction w with
  | nil => simp [readWord,h1,cost,signs,err,errors]
  | cons a w ih =>
    have hp : readWord id w ∈ F := hw (by simp [needed])
    have ha : a.1 ∈ F := hw (by simp [needed])
    have hi : a.1⁻¹ ∈ F := hw (by simp [needed])
    have ho : (1:G) ∈ F := hw (by simp [needed])
    have hl : letter id a ∈ F := by unfold letter; split <;> assumption
    have hh : err (letter φ a) (φ (letter id a)) ≤ (if a.2 then B else 0) := by
      unfold letter
      split
      · rw [← leftErr (φ a.1),mul_inv_cancel]
        have h := hm a.1 ha a.1⁻¹ hi (by simpa using ho)
        rw [mul_inv_cancel,h1] at h
        have hc (z : Sym n) : err 1 z = err z 1 := by
          unfold err
          have he : errors 1 z = errors z 1 := by
            ext a
            simp only [errors,Finset.mem_filter,Finset.mem_univ,true_and]
            exact ne_comm
          rw [he]
        exact (hc _).trans_le h
      · simp [err,errors]
    have hsub : needed w ⊆ F := fun _ h => hw (Finset.mem_union_right _ h)
    specialize ih hsub
    have hs := hm (readWord id w) hp (letter id a) hl (hw (last_mem (a :: w)))
    change err (readWord φ w * letter φ a) (φ (readWord id w * letter id a)) ≤ _
    cases w with
    | nil =>
      simp only [readWord,one_mul]
      simpa [cost,signs,List.countP_cons,apply_ite] using hh
    | cons b w =>
      refine (errTriangle _ (φ (readWord id (b :: w)) * φ (letter id a)) _).trans
        ((add_le_add ((errTriangle _ (φ (readWord id (b :: w)) * letter φ a) _).trans
          (add_le_add ((rightErr _ _ _).trans_le ih) ((leftErr _ _ _).trans_le hh))) hs).trans ?_)
      cases he : a.2 <;> simp [cost,signs,List.countP_cons,he] <;> ring_nf <;> exact le_rfl

end NonSofic
