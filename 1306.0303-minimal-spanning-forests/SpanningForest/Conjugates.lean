module

public import SpanningForest.Words
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]

variable {a b : Γ} {H : SimpleGraph Γ} {i j : ℕ}

def Step (H : SimpleGraph Γ) (a b : Γ) (i : ℕ) (x y : Γ) : Prop :=
  H.Adj (back a i x) (back a i y) ∧
  (back a i y = b * back a i x ∨ back a i x = b * back a i y)

def Other (i : ℕ) (f : Γ → FreeGroup Bool) (x y : Γ) : Prop :=
  ∃ w, erase i w = w ∧ f y = basis w * f x

omit [Group Γ] in
theorem other_trans {f : Γ → FreeGroup Bool} {x y z : Γ}
    (h : Other i f x y) (k : Other i f y z) : Other i f x z := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := k
  exact ⟨v*u,by rw [map_mul,hv,hu],by rw [hv',hu',map_mul,mul_assoc]⟩

theorem mark_step (ha : orderOf a = 0) (hb : b ≠ a) (hi : b ≠ a⁻¹)
    (hl : Lines a ha ≤ H) (hH : H.IsAcyclic) {x y : Γ} (h : Step H a b i x y) :
    ∃ f : Γ → FreeGroup Bool, (¬ Other i f x y) ∧
      ∀ (j : ℕ) (u v : Γ), Step H a b j u v →
        (i ≠ j ∨ s(u,v) ≠ s(x,y)) → Other i f u v := by
  obtain ⟨f,hf⟩ := read_words hH (letter a (back a i x) (back a i y))
    (letters_reverse ha h.1.ne)
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨w,hw,he⟩
    apply no_word i hw
    apply mul_right_cancel (b := f x)
    have hm := read_back ha hl hf h.1
    obtain ⟨h₁,h₂⟩ := off_line hb hi h.2
    simpa [basis, letter, h₁, h₂] using he.symm.trans hm
  intro j u v he hn
  have hm := read_back ha hl hf he.1
  obtain ⟨h₁,h₂⟩ := off_line hb hi he.2
  simp only [letter, ite_eq_right h₁, ite_eq_right h₂] at hm
  by_cases eq : back a j u = back a i x ∧ back a j v = back a i y
  · have hij : i ≠ j := by
      rintro rfl
      exact hn.resolve_left (by simp) (Sym2.eq_iff.mpr (Or.inl
        ⟨mul_left_cancel eq.1,mul_left_cancel eq.2⟩))
    rw [ite_eq_left eq] at hm
    exact ⟨FreeGroup.of j, by simp [erase,hij], by simpa [basis] using hm⟩
  rw [ite_eq_right eq] at hm
  by_cases rev : back a j u = back a i y ∧ back a j v = back a i x
  · have hij : i ≠ j := by
      rintro rfl
      exact hn.resolve_left (by simp) (Sym2.eq_iff.mpr (Or.inr
        ⟨mul_left_cancel rev.1,mul_left_cancel rev.2⟩))
    rw [ite_eq_left rev] at hm
    refine ⟨(FreeGroup.of j)⁻¹, by simp [erase,hij], ?_⟩
    rw [hm, map_inv, basis, FreeGroup.lift_apply_of]
    group
  rw [ite_eq_right rev] at hm
  exact ⟨1, map_one _, by simpa using hm⟩

theorem theta_forest (ha : orderOf a = 0) (hb : b ≠ a) (hi : b ≠ a⁻¹)
    (hl : Lines a ha ≤ H) (hH : H.IsAcyclic) (n : ℕ) : (theta a b n H).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro x y ⟨i,h⟩
  obtain ⟨f,hno,hstep⟩ := mark_step ha hb hi hl hH (i := i) (x := x) (y := y) h
  rw [isBridge_iff]
  rintro ⟨p⟩
  apply hno
  suffices hh : ∀ u v, ∀ _p : ((theta a b n H).deleteEdges {s(x,y)}).Walk u v,
      Other i f u v from hh _ _ p
  intro u v q
  induction q with
  | nil => exact ⟨1,map_one _,by simp⟩
  | cons he _ ih =>
    obtain ⟨⟨j,hj⟩,hne⟩ := deleteEdges_adj.mp he
    exact other_trans (hstep j _ _ hj (Or.inr hne)) ih

theorem no_collision (ha : orderOf a = 0) (hb : b ≠ a) (hi : b ≠ a⁻¹)
    (hl : Lines a ha ≤ H) (hH : H.IsAcyclic)
    (h : H ∈ witness a b i) (h' : H ∈ witness a b j)
    (eq : neighbour a b i = neighbour a b j) : i = j := by
  have step (k : ℕ) (hk : H ∈ witness a b k) : Step H a b k 1 (neighbour a b k) := by
    unfold Step
    rw [back_neighbour]
    exact ⟨hk, Or.inl rfl⟩
  obtain ⟨f,hno,hs⟩ := mark_step ha hb hi hl hH (step i h)
  by_contra hn
  exact hno (hs j _ _ (eq.symm ▸ step j h') (Or.inl hn))

omit [Group Γ] in
theorem forest_measurable [Countable Γ] :
    MeasurableSet {H : SimpleGraph Γ | H.IsAcyclic} := by
  simp only [isAcyclic_iff_forall_adj_isBridge, isBridge_iff, imp_iff_not_or,
    Set.ofPred_forall, Set.ofPred_or]
  refine .iInter fun u => .iInter fun v => (measurable_edge u v).compl.union ?_
  have hd : Measurable fun H : SimpleGraph Γ => H.deleteEdges {s(u,v)} := by
    simp only [measurable_iff_adj, deleteEdges_adj]
    fun_prop
  exact (TauCeti.measurableSet_setOf_reachable u v).compl.preimage hd

/-- Lemma 5 with actual translated edges and bounds valid also for involutions. -/
theorem translated_forests [Countable Γ] {μ : Measure (SimpleGraph Γ)} [IsProbabilityMeasure μ]
    (hinv : Invariant μ) (ha : orderOf a = 0) (hb : b ≠ a) (hi : b ≠ a⁻¹)
    (hl : ∀ᵐ H ∂μ, Lines a ha ≤ H) (hf : ∀ᵐ H ∂μ, H.IsAcyclic) (n : ℕ) :
    let ν := μ.map (theta a b n)
    Invariant ν ∧ (∀ᵐ H ∂ν, H.IsAcyclic) ∧
    ∃ s : Finset Γ, (∀ x, x ∈ s ↔ 0 < ν.real (edge 1 x)) ∧ s.card ≤ 2*n ∧
      n * μ.real (edge 1 b) ≤ total ν s := by
  refine ⟨invariant_theta hinv _ _ _,?_,active _ (supportSet a b n),
    support_exact a b n μ, (Finset.card_filter_le _ _).trans (card_support _ _ _), ?_⟩
  · apply ae_map_iff (theta_measurable a b n).aemeasurable ?_ |>.mpr
    · filter_upwards [hl,hf] with H hl' hf'
      exact theta_forest ha hb hi hl' hf' n
    · exact forest_measurable
  · rw [total_active]
    apply degree_theta hinv
    filter_upwards [hl,hf] with H hl' hf' i j
    exact no_collision ha hb hi hl' hf'

end SpanningForest.Relative
