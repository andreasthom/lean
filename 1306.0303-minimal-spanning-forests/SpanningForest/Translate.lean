module

public import SpanningForest.Relative
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]


def move (g : Γ) (H : SimpleGraph Γ) : SimpleGraph Γ := H.comap (· * g)

def Invariant (μ : Measure (SimpleGraph Γ)) : Prop := ∀ g, μ.map (move g) = μ

theorem move_measurable (g : Γ) : Measurable (move g) := by
  apply measurable_iff_adj.mpr
  intro x y
  exact measurable_iff_adj.mp measurable_id (x*g) (y*g)

theorem invariant_factor {N : Network Γ} {F : Sample N.graph → SimpleGraph Γ}
    (hm : Measurable F) (he : Equivariant N F) :
    Invariant ((labels N.graph.edgeSet).map F) := by
  intro g
  have hh : move g ∘ F = F ∘ shift N g := by
    funext w
    ext x y
    exact (he g w x y).symm
  rw [Measure.map_map (move_measurable g) hm, hh,
    ← Measure.map_map hm (shift_preserves N g).measurable, (shift_preserves N g).map_eq]

def edge (x y : Γ) := {H : SimpleGraph Γ | H.Adj x y}

omit [Group Γ] in
theorem measurable_edge (x y : Γ) : MeasurableSet (edge x y) :=
  measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id x y)

def total (μ : Measure (SimpleGraph Γ)) (s : Finset Γ) := ∑ x ∈ s, μ.real (edge 1 x)

theorem total_map {N : Network Γ} {F : Sample N.graph → SimpleGraph Γ}
    (hm : Measurable F) (s : Finset Γ) :
    total ((labels N.graph.edgeSet).map F) s = mean N.graph F 1 s := by
  unfold total mean
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Measure.real_def, Measure.map_apply hm (measurable_edge _ _)]
  rfl

theorem extra_edge {μ : Measure (SimpleGraph Γ)} [IsProbabilityMeasure μ] {a : Γ}
    {s : Finset Γ} (h : 2 < total μ s) :
    ∃ b : Γ, b ≠ a ∧ b ≠ a⁻¹ ∧ 0 < μ.real (edge 1 b) := by
  by_contra! h'
  let t : Finset Γ := {a,a⁻¹}
  have ht : t.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have he : total μ s ≤ ∑ b ∈ s, (t : Set Γ).indicator (fun _ => (1:ℝ)) b := by
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ t
    · simp [hb]
    · have hne : b ≠ a ∧ b ≠ a⁻¹ := by simpa [t] using hb
      simpa [hb] using h' b hne.1 hne.2
  simp only [Set.indicator] at he
  rw [← Finset.sum_filter] at he
  have hc : (s.filter (· ∈ (t : Set Γ))).card ≤ 2 :=
    (Finset.card_le_card (fun _ hf => (Finset.mem_filter.mp hf).2)).trans ht
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  exact h.not_ge (he.trans (by exact_mod_cast hc))

def back (a : Γ) (i : ℕ) (x : Γ) := (a^(i+1))⁻¹ * x

def neighbour (a b : Γ) (i : ℕ) := a^(i+1) * b * (a^(i+1))⁻¹

/-- Only use the actual b-edge translated from the original sample. -/
def theta (a b : Γ) (n : ℕ) (H : SimpleGraph Γ) : SimpleGraph Γ where
  Adj x y := ∃ i : Fin n,
    H.Adj (back a i x) (back a i y) ∧
      (back a i y = b * back a i x ∨ back a i x = b * back a i y)
  symm := ⟨by rintro x y ⟨i,h,he⟩; exact ⟨i,h.symm,he.symm⟩⟩
  loopless := ⟨by rintro x ⟨_,h,_⟩; exact h.ne rfl⟩

theorem theta_measurable (a b : Γ) (n : ℕ) : Measurable (theta a b n) := by
  refine measurable_iff_adj.mpr fun x y => ?_
  exact Measurable.exists fun i =>
    (measurable_iff_adj.mp measurable_id (back a i x) (back a i y)).and measurable_const

theorem theta_equivariant (a b g : Γ) (n : ℕ) :
    move g ∘ theta a b n = theta a b n ∘ move g := by
  funext H
  ext x y
  change (theta a b n H).Adj (x*g) (y*g) ↔ _
  simp [theta, back, move, ← mul_assoc]

theorem invariant_theta {μ : Measure (SimpleGraph Γ)} (h : Invariant μ) (a b : Γ) (n : ℕ) :
    Invariant (μ.map (theta a b n)) := by
  intro g
  rw [Measure.map_map (move_measurable g) (theta_measurable _ _ _),
    theta_equivariant, ← Measure.map_map (theta_measurable _ _ _) (move_measurable g), h g]

def supportSet (a b : Γ) (n : ℕ) : Finset Γ :=
  Finset.univ.image (fun i : Fin n => neighbour a b i) ∪
  Finset.univ.image (fun i : Fin n => neighbour a b⁻¹ i)

theorem card_support (a b : Γ) (n : ℕ) : (supportSet a b n).card ≤ 2*n := by
  refine (Finset.card_union_le _ _).trans ?_
  simpa [two_mul] using Nat.add_le_add
    (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n => neighbour a b i))
    (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n => neighbour a b⁻¹ i))

theorem theta_support {a b x : Γ} {n : ℕ} {H : SimpleGraph Γ}
    (h : (theta a b n H).Adj 1 x) : x ∈ supportSet a b n := by
  obtain ⟨i,_,h|h⟩ := h
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    unfold back at h
    rw [mul_one, inv_mul_eq_iff_eq_mul] at h
    rw [h,neighbour,mul_assoc]
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    unfold back at h
    rw [mul_one, ← inv_mul_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at h
    unfold neighbour
    group at h ⊢
    exact h

end SpanningForest.Relative
