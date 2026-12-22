module

public import SpanningForest.Relative
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]

/-- Symmetric graphing convention for the cost of a free probability
measure preserving action. A graphing is an equivariant graph on the orbit,
connected almost surely. Half its expected degree is bounded by c precisely
when all these finite partial sums are bounded by 2c. -/
def cost {X : Type} [MeasurableSpace X] (μ : Measure X) (T : Γ → X → X) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ F : X → SimpleGraph Γ,
    Measurable F ∧ (∀ g w x y, (F (T g w)).Adj x y ↔ (F w).Adj (x*g) (y*g)) ∧
    (∀ᵐ w ∂μ, (F w).Connected) ∧
    ∀ s : Finset Γ, ∑ y ∈ s, μ.real {w | (F w).Adj 1 y} ≤ 2*c}

structure FreeAction (Γ : Type) [Group Γ] where
  X : Type
  measurable : MeasurableSpace X
  standard : StandardBorelSpace X
  law : Measure X
  prob : IsProbabilityMeasure law
  act : Γ → X → X
  one : ∀ w, act 1 w = w
  mul : ∀ g h w, act (g*h) w = act g (act h w)
  preserves : ∀ g, MeasurePreserving (act g) law law
  free : ∀ g, g ≠ 1 → ∀ᵐ w ∂law, act g w ≠ w

attribute [instance] FreeAction.measurable FreeAction.standard FreeAction.prob

def FreeAction.price (A : FreeAction Γ) := cost A.law A.act

def FixedPriceOne (Γ : Type) [Group Γ] := ∀ A : FreeAction Γ, A.price = 1

variable (N : Network Γ)

def edgeCost := cost (labels N.graph.edgeSet) (shift N)

theorem cost_bound : GraphingBound N (edgeCost N) := by
  intro F hm he hsub hconn
  let f (y : Γ) := (labels N.graph.edgeSet).real {w | (F w).Adj 1 y}
  have hp (y : Γ) : 0 ≤ f y := measureReal_nonneg
  have hc : edgeCost N ≤ (∑ y ∈ N.star, f y) / 2 := by
    refine csInf_le ⟨0,fun c h => h.1⟩ ⟨div_nonneg (Finset.sum_nonneg fun y _ => hp y)
      (by norm_num), F, hm, he, ae_of_all _ hconn, ?_⟩
    intro s
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    change ∑ y ∈ s, f y ≤ _
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_left (s₂ := N.star)) (fun y _ _ => hp y)) ?_
    apply le_of_eq
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro y _ hy
    have hh : {w | (F w).Adj 1 y} = ∅ := by
      ext w
      exact iff_false_intro fun h => hy ((N.mem y).mpr (hsub w h))
    simp [f,hh]
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp hc

theorem shift_mul (g h : Γ) (w : Sample N.graph) :
    shift N (g*h) w = shift N g (shift N h w) := by
  funext e
  apply congrArg w
  apply Subtype.ext
  rcases e with ⟨⟨x,y⟩,he⟩
  simp [edgeShift, mul_assoc]

theorem shift_one (w : Sample N.graph) : shift N 1 w = w := by
  funext e
  apply congrArg w
  apply Subtype.ext
  rcases e with ⟨⟨x,y⟩,he⟩
  simp [edgeShift]

variable [Countable Γ]

theorem shift_free {a : Γ} (ha : orderOf a = 0) (h : N.graph.Adj 1 a)
    (g : Γ) (hg : g ≠ 1) : ∀ᵐ w ∂labels N.graph.edgeSet, shift N g w ≠ w := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  filter_upwards [TauCeti.Probability.ae_injective_infinitePi
    (fun _ : N.graph.edgeSet => uniform)] with w hw
  intro he
  let e : N.graph.edgeSet := ⟨s(1,a),h⟩
  have hh : edgeShift N g e = e := hw (congrFun he e)
  have he' : s(1*g,a*g) = s(1,a) := congrArg Subtype.val hh
  rw [one_mul, Sym2.eq_iff] at he'
  rcases he' with h'|⟨rfl,h'⟩
  · exact hg h'.1
  have := orderOf_dvd_of_pow_eq_one (show g^2 = 1 by rw [pow_two,h'])
  simp [ha] at this

def edgeAction {a : Γ} (ha : orderOf a = 0) (h : N.graph.Adj 1 a) : FreeAction Γ where
  X := Sample N.graph
  measurable := inferInstance
  standard := inferInstance
  law := labels N.graph.edgeSet
  prob := inferInstance
  act := shift N
  one := shift_one N
  mul := shift_mul N
  preserves := shift_preserves N
  free := shift_free N ha h

/-- Remark 4. The two literature inputs are the cost floor and maximality
of the cost of the edge Bernoulli action. -/
theorem price_criterion {a : Γ} (ha : orderOf a = 0) (h : N.graph.Adj 1 a)
    (floor : ∀ A : FreeAction Γ, 1 ≤ A.price)
    (maximal : ∀ A : FreeAction Γ, A.price ≤ edgeCost N) :
    1 < edgeCost N ↔ ¬ FixedPriceOne Γ := by
  constructor
  · intro hgt hfp
    have eq : edgeCost N = 1 := hfp (edgeAction N ha h)
    exact hgt.ne eq.symm
  · contrapose!
    exact fun le A => (le_antisymm ((maximal A).trans le) (floor A))

/-- Theorem 3. The law of the random forest is the pushforward by F. -/
theorem relative_lines {a : Γ} (ha : orderOf a = 0) (h : N.graph.Adj 1 a) :
    ∃ F : Sample N.graph → SimpleGraph Γ, Measurable F ∧ Equivariant N F ∧
      (∀ w, Lines a ha ≤ F w ∧ F w ≤ N.graph) ∧ (∀ᵐ w ∂labels N.graph.edgeSet, (F w).IsAcyclic) ∧
      2 * edgeCost N ≤ mean N.graph F 1 N.star := by
  have hline (x : Γ) : N.graph.Adj x (a*x) := by
    simpa using (N.stable x 1 a).mpr h
  have hs : Lines a ha ≤ N.graph := by
    rintro x y (rfl|rfl)
    · exact hline x
    · exact (hline y).symm
  obtain ⟨F,hm,he,hs,hf,hb⟩ := relative_forest N (lines_stable ha) (lines_acyclic ha) hs
  exact ⟨F,hm,he,hs,hf,hb _ (cost_bound N)⟩

end SpanningForest.Relative
