module

public import SpanningForest.Factor
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]

/-- Right translation preserves adjacency. -/
def Stable (G : SimpleGraph Γ) : Prop :=
  ∀ g x y : Γ, G.Adj (x*g) (y*g) ↔ G.Adj x y

structure Network (Γ : Type) [Group Γ] where
  graph : SimpleGraph Γ
  stable : Stable graph
  conn : graph.Connected
  star : Finset Γ
  mem : ∀ y, y ∈ star ↔ graph.Adj 1 y

def Lines (a : Γ) (ha : orderOf a = 0) : SimpleGraph Γ where
  Adj x y := y = a*x ∨ x = a*y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    have e : a = 1 := mul_right_cancel ((h.elim id id).symm.trans (one_mul x).symm)
    simp [e] at ha⟩

theorem lines_stable {a : Γ} (ha : orderOf a = 0) : Stable (Lines a ha) := by
  intro g x y
  simp [Lines, ← mul_assoc]

theorem lines_acyclic {a : Γ} (ha : orderOf a = 0) : (Lines a ha).IsAcyclic := by
  have hb (x : Γ) : (Lines a ha).IsBridge s(x,a*x) := by
    rw [isBridge_iff]
    intro h
    have aux (y : Γ) (hr : ((Lines a ha).deleteEdges {s(x,a*x)}).Reachable (a*x) y) :
        ∃ n : ℕ, y = a^(n+1)*x := by
      obtain ⟨p⟩ := hr
      suffices hh : ∀ z, (∃ n : ℕ, z = a^(n+1)*x) →
          ∀ t, ((Lines a ha).deleteEdges {s(x,a*x)}).Adj z t → ∃ n : ℕ, t = a^(n+1)*x by
        have hp := p.reachable
        clear p
        rw [reachable_iff_reflTransGen] at hp
        induction hp with
        | refl => exact ⟨0, by simp⟩
        | tail _ he ih => exact hh _ ih _ he
      rintro _ ⟨n,rfl⟩ t ht
      obtain ⟨h₁,h₂⟩ := deleteEdges_adj.mp ht
      rcases h₁ with rfl|he
      · exact ⟨n+1, by rw [pow_succ' _ (n+1), mul_assoc]⟩
      rw [pow_succ', mul_assoc] at he
      have ht' := mul_left_cancel he
      cases n with
      | zero => apply (h₂ _).elim
                simp [← ht', Sym2.eq_swap]
      | succ n => exact ⟨n,ht'.symm⟩
    obtain ⟨n,hn⟩ := aux x h.symm
    have he := mul_right_cancel (hn.symm.trans (one_mul x).symm)
    have := orderOf_dvd_of_pow_eq_one he
    simp [ha] at this
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro x y (rfl|rfl)
  · exact hb x
  · rw [Sym2.eq_swap]; exact hb y

variable (N : Network Γ)

def edgeShift (g : Γ) (e : N.graph.edgeSet) : N.graph.edgeSet :=
  ⟨Sym2.map (· * g) e.val, by
    rcases e with ⟨⟨x,y⟩,he⟩
    exact (N.stable g x y).mpr he⟩

def shift (g : Γ) (w : Sample N.graph) : Sample N.graph := fun e => w (edgeShift N g e)

theorem shift_preserves (g : Γ) :
    MeasurePreserving (shift N g) (labels N.graph.edgeSet) (labels N.graph.edgeSet) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, reindex ?_⟩
  exact fun _ _ he => Subtype.ext (Sym2.map.injective
    (fun _ _ h => mul_right_cancel h) (congrArg Subtype.val he))

theorem extend_shift (g : Γ) (w : Sample N.graph) (x y : Γ) :
    extend (shift N g w) s(x,y) = extend w s(x*g,y*g) := by
  by_cases h : N.graph.Adj x y
  · rw [extend, dite_eq_left (show s(x,y) ∈ N.graph.edgeSet from h), extend,
      dite_eq_left (show s(x*g,y*g) ∈ N.graph.edgeSet from (N.stable g x y).mpr h)]
    rfl
  · simp [extend, N.stable g x y, h]

def Equivariant (F : Sample N.graph → SimpleGraph Γ) : Prop :=
  ∀ g w x y, (F (shift N g w)).Adj x y ↔ (F w).Adj (x*g) (y*g)

theorem equivariant_stage {L : SimpleGraph Γ} (hl : Stable L) (n : ℕ) :
    Equivariant N fun w => stage N.graph L (extend w) n :=
  fun g w x y => stage_symmetry N.graph L (Equiv.mulRight g) (N.stable g) (hl g)
    (extend_shift N g w) n x y

theorem equivariant_output {L : SimpleGraph Γ} (hl : Stable L) :
    Equivariant N (output N.graph L) :=
  fun g w x y => forall_congr' fun n => equivariant_stage N hl n g w x y

/-- A lower bound on the half-mean degree of connected graphings of this action. -/
def GraphingBound (c : ℝ) : Prop :=
  ∀ F : Sample N.graph → SimpleGraph Γ, Measurable F → Equivariant N F →
    (∀ w, F w ≤ N.graph) → (∀ w, (F w).Connected) → 2*c ≤ mean N.graph F 1 N.star

variable [Countable Γ]

/-- Relative forest, uniformly in the protected stable forest L. -/
theorem relative_forest {L : SimpleGraph Γ} (hl : Stable L) (hf : L.IsAcyclic)
    (sub : L ≤ N.graph) :
    ∃ F : Sample N.graph → SimpleGraph Γ, Measurable F ∧ Equivariant N F ∧
      (∀ w, L ≤ F w ∧ F w ≤ N.graph) ∧ (∀ᵐ w ∂labels N.graph.edgeSet, (F w).IsAcyclic) ∧
      ∀ c, GraphingBound N c → 2*c ≤ mean N.graph F 1 N.star := by
  refine ⟨output N.graph L, measurable_output _ _, equivariant_output N hl,
    fun w => ⟨protected_le sub _,limit_le _ _ _⟩, ae_acyclic _ hf, ?_⟩
  intro c hc
  apply ge_of_tendsto' (mean_tendsto N.graph L 1 N.star)
  intro n
  exact hc _ (stage_measurable _ _ n) (equivariant_stage N hl n)
    (fun w => decreasing _ _ _ (Nat.zero_le n)) (fun w => stage_connected N.conn _ _ _)

end SpanningForest.Relative
