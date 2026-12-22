module

public import SpanningForest.Labels
public import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph


@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {V : Type} {G H L : SimpleGraph V}

/-- The first n rational interval tests are finite information about a label.
A cycle is handled as soon as a test isolates an unprotected edge. -/
def window (n : ℕ) : Set ℝ :=
  let q := (exists_surjective_nat (ℚ × ℚ)).choose n
  Ioo q.1 q.2

theorem isolate (s : Finset ℝ) (x : ℝ) (hx : x ∉ s) :
    ∃ n, x ∈ window n ∧ ∀ y ∈ s, y ∉ window n := by
  obtain ⟨l,u,hx',h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hx'.1
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx'.2
  obtain ⟨n,hn⟩ := (exists_surjective_nat (ℚ × ℚ)).choose_spec (p,q)
  refine ⟨n, ?_⟩
  simp only [window, hn]
  exact ⟨⟨hp',hq⟩,fun y hy hy' => h ⟨hp.trans hy'.1,hy'.2.trans hq'⟩ hy⟩

/-- Drop all marked edges that have a detour avoiding the entire marked set.
Even overlapping detours then survive the step. -/
def prune (H : SimpleGraph V) (B : Set (Sym2 V)) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ (s(x,y) ∉ B ∨ ¬ (H.deleteEdges B).Reachable x y)
  symm := by
    constructor
    rintro x y ⟨h,h'⟩
    exact ⟨h.symm, by rwa [Sym2.eq_swap, reachable_comm]⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem prune_reach (B : Set (Sym2 V)) {x y : V} (h : H.Reachable x y) :
    (prune H B).Reachable x y := by
  have sub : H.deleteEdges B ≤ prune H B := by
    intro x y he
    exact ⟨(deleteEdges_adj.mp he).1, Or.inl (deleteEdges_adj.mp he).2⟩
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons u v z he _ ih =>
    refine Reachable.trans ?_ ih
    by_cases hr : (H.deleteEdges B).Reachable u v
    · exact hr.mono sub
    · exact Adj.reachable (G := prune H B) ⟨he, Or.inr hr⟩

def mark (L : SimpleGraph V) (w : Sym2 V → ℝ) (n : ℕ) : Set (Sym2 V) :=
  {e | e ∉ L.edgeSet ∧ w e ∈ window n}

def stage (G L : SimpleGraph V) (w : Sym2 V → ℝ) : ℕ → SimpleGraph V
  | 0 => G
  | n+1 => prune (stage G L w n) (mark L w n)

def limit (G L : SimpleGraph V) (w : Sym2 V → ℝ) : SimpleGraph V where
  Adj x y := ∀ n, (stage G L w n).Adj x y
  symm := ⟨fun _ _ h n => (h n).symm⟩
  loopless := ⟨fun _ h => (h 0).ne rfl⟩

theorem decreasing (G L : SimpleGraph V) (w : Sym2 V → ℝ) :
    Antitone (stage G L w) :=
  antitone_nat_of_succ_le fun _ _ _ h => h.1

theorem protected_le (sub : L ≤ G) (w : Sym2 V → ℝ) : L ≤ limit G L w := by
  intro x y h n
  induction n with
  | zero => exact sub h
  | succ n ih => exact ⟨ih,Or.inl fun hm => hm.1 h⟩

theorem stage_connected (hg : G.Connected) (L : SimpleGraph V) (w : Sym2 V → ℝ)
    (n : ℕ) : (stage G L w n).Connected := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    have := hg.nonempty
    exact ⟨fun x y => prune_reach _ (ih x y)⟩

theorem limit_le (G L : SimpleGraph V) (w : Sym2 V → ℝ) : limit G L w ≤ G :=
  fun _ _ h => h 0

/-- Every surviving unprotected edge is a bridge. -/
theorem bridge {w : Sym2 V → ℝ} (hw : InjOn w G.edgeSet)
    {x y : V} (h : (limit G L w).Adj x y) (hn : ¬ L.Adj x y) :
    (limit G L w).IsBridge s(x,y) := by
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk]
  rintro ⟨p,hp⟩
  have hex : w s(x,y) ∉ p.edges.toFinset.image w := by
    intro he
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp he
    have mem := List.mem_toFinset.mp he
    have sub := edgeSet_mono (limit_le G L w)
    exact hp ((hw (sub (p.edges_subset_edgeSet mem)) (sub h) eq) ▸ mem)
  obtain ⟨n,hw',hs⟩ := isolate _ _ hex
  have hcut : s(x,y) ∈ mark L w n := ⟨hn,hw'⟩
  have hr : ((stage G L w n).deleteEdges (mark L w n)).Reachable x y := by
    refine ⟨p.transfer _ ?_⟩
    rintro ⟨a,b⟩ he
    rw [mem_edgeSet, deleteEdges_adj]
    have he' : (limit G L w).Adj a b := p.edges_subset_edgeSet he
    exact ⟨he' n,fun hm => hs _ (Finset.mem_image_of_mem w
      (List.mem_toFinset.mpr he)) hm.2⟩
  exact ((h (n+1)).2.resolve_left (not_not.mpr hcut)) hr

theorem acyclic {w : Sym2 V → ℝ} (hw : InjOn w G.edgeSet) (hl : L.IsAcyclic) :
    (limit G L w).IsAcyclic := by
  intro x p hp
  suffices h : ∀ e ∈ p.edges, e ∈ L.edgeSet from hl (p.transfer L h) (hp.transfer h)
  rintro ⟨a,b⟩ he
  by_contra hn
  have h := p.edges_subset_edgeSet he
  exact (isBridge_iff_forall_cycle_notMem h).mp (bridge hw h hn) p hp he

end SpanningForest.Relative
