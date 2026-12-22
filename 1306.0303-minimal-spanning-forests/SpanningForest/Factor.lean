module

public import SpanningForest.Pruning
public import TauCeti.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {V : Type} {G H L : SimpleGraph V}

open scoped Topology

abbrev Sample (G : SimpleGraph V) := G.edgeSet → ℝ

def extend (w : Sample G) (e : Sym2 V) : ℝ :=
  if h : e ∈ G.edgeSet then w ⟨e,h⟩ else 0

theorem extend_measurable : Measurable (@extend V G) := by
  apply Measurable.of_eval
  intro e
  by_cases h : e ∈ G.edgeSet <;> simp only [extend, h, ↓reduceDIte] <;> fun_prop

variable [Countable V]

theorem stage_measurable (G L : SimpleGraph V) (n : ℕ) :
    Measurable fun w : Sample G => stage G L (extend w) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (w : Sample G) := stage G L (extend w) n
    have hm (e : Sym2 V) : Measurable fun w : Sample G => e ∈ mark L (extend w) n := by
      exact Measurable.and measurable_const (measurableSet_setOfPred.mp
        (measurableSet_Ioo.preimage ((measurable_pi_apply e).comp extend_measurable)))
    have hd : Measurable fun w : Sample G => (F w).deleteEdges (mark L (extend w) n) := by
      rw [measurable_iff_adj]
      intro x y
      simp only [deleteEdges_adj]
      exact ((measurable_iff_adj.mp ih) x y).and (hm _).not
    rw [measurable_iff_adj]
    intro x y
    exact ((measurable_iff_adj.mp ih) x y).and ((hm _).not.or
      (measurableSet_setOfPred.mp ((TauCeti.measurableSet_setOf_reachable x y).preimage hd)).not)

def output (G L : SimpleGraph V) (w : Sample G) := limit G L (extend w)

theorem measurable_output (G L : SimpleGraph V) : Measurable (output G L) := by
  exact measurable_iff_adj.mpr fun x y => .forall fun n =>
    measurable_iff_adj.mp (stage_measurable G L n) x y

theorem ae_acyclic (G : SimpleGraph V) (hl : L.IsAcyclic) :
    ∀ᵐ w ∂labels G.edgeSet, (output G L w).IsAcyclic := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  filter_upwards [TauCeti.Probability.ae_injective_infinitePi
    (fun _ : G.edgeSet => uniform)] with w hw
  apply acyclic _ hl
  intro a ha b hb he
  simp only [extend, ha, hb, ↓reduceDIte] at he
  exact congrArg Subtype.val (hw he)

def mean (G : SimpleGraph V) (F : Sample G → SimpleGraph V) (x : V) (s : Finset V) : ℝ :=
  ∑ y ∈ s, (labels G.edgeSet).real {w | (F w).Adj x y}

theorem mean_tendsto (G L : SimpleGraph V) (x : V) (s : Finset V) :
    Tendsto (fun n => mean G (fun w => stage G L (extend w) n) x s) atTop
      (𝓝 (mean G (output G L) x s)) := by
  apply tendsto_finsetSum
  intro y _
  let A (n : ℕ) := {w : Sample G | (stage G L (extend w) n).Adj x y}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_setOfPred.mpr (measurable_iff_adj.mp (stage_measurable G L n) x y)
  have he : {w | (output G L w).Adj x y} = ⋂ n, A n := by
    ext w
    rw [mem_iInter]; rfl
  rw [he]
  apply ENNReal.tendsto_toReal (measure_ne_top (labels G.edgeSet) _) |>.comp
  exact tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet)
    (fun i j hij w hw => decreasing G L (extend w) hij hw) ⟨0, measure_ne_top _ _⟩

omit [Countable V] in
theorem stage_symmetry (G L : SimpleGraph V) (f : V ≃ V)
    (hg : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    (hl : ∀ x y, L.Adj (f x) (f y) ↔ L.Adj x y)
    {v w : Sym2 V → ℝ} (hw : ∀ x y, v s(x,y) = w s(f x,f y)) (n : ℕ) (x y : V) :
    (stage G L v n).Adj x y ↔ (stage G L w n).Adj (f x) (f y) := by
  have hm (a b : V) (n : ℕ) : s(a,b) ∈ mark L v n ↔ s(f a,f b) ∈ mark L w n := by
    simp [mark, hl, hw]
  induction n generalizing x y with
  | zero => exact (hg x y).symm
  | succ n ih =>
    let iso : (stage G L v n).deleteEdges (mark L v n) ≃g
        (stage G L w n).deleteEdges (mark L w n) :=
      { toEquiv := f, map_rel_iff' := by
          intro a b
          exact deleteEdges_adj.trans ((and_congr (ih a b).symm
            (not_congr (hm a b n).symm)).trans deleteEdges_adj.symm) }
    exact and_congr (ih x y) (or_congr (not_congr (hm x y n))
      (not_congr (Iso.reachable_iff (φ := iso)).symm))

end SpanningForest.Relative
