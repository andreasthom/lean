module

public import SpanningForest.Cost
public import SpanningForest.Conjugates
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpanningForest.Relative
open SimpleGraph MeasureTheory Set Filter
open scoped Classical

variable {Γ : Type} [Group Γ]

theorem countable_fg [Group.FG Γ] : Countable Γ := by
  obtain ⟨α,hα,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG Γ)
  have : Countable (FreeGroup α) := FreeGroup.toWord_injective.countable
  exact hf.countable

theorem network_exists [Group.FG Γ] {a : Γ} (ha : orderOf a = 0) :
    ∃ N : Network Γ, N.graph.Adj 1 a := by
  obtain ⟨_,s,_,hs⟩ := Group.fg_iff'.mp (inferInstance : Group.FG Γ)
  let t := insert a s
  have ht : Subgroup.closure (t : Set Γ) = ⊤ :=
    top_unique (hs ▸ Subgroup.closure_mono (show (s : Set Γ) ⊆ t from
      fun _ h => Finset.mem_insert_of_mem h))
  let G := (mulCayley (t : Set Γ)).comap (Equiv.inv Γ)
  have st : Stable G := by
    intro g x y
    simp [G, mulCayley_adj, mul_assoc]
  have hc : G.Connected := (Iso.comap (Equiv.inv Γ) (mulCayley (t : Set Γ))).connected_iff.mpr
    ((TauCeti.connected_mulCayley_iff _).mpr ht)
  let u := (t ∪ t.image Inv.inv).erase 1
  have mem (y : Γ) : y ∈ u ↔ G.Adj 1 y := by
    have eq : y ∈ t.image Inv.inv ↔ y⁻¹ ∈ t := by
      exact ⟨fun h => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; simpa,
        fun h => Finset.mem_image.mpr ⟨_, h, inv_inv _⟩⟩
    simp [u, G, mulCayley_adj, eq, or_comm, eq_comm]
  refine ⟨⟨G, st, hc, u, mem⟩, (mem a).mp ?_⟩
  have hn : a ≠ 1 := by rintro rfl; simp at ha
  exact Finset.mem_erase.mpr ⟨hn,Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩

/-- A uniform upper bound for squared mean degree divided by width. -/
def BoundedForests (Γ : Type) [Group Γ] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (SimpleGraph Γ)) [IsProbabilityMeasure μ],
    Invariant μ → (∀ᵐ H ∂μ, H.IsAcyclic) → ∀ s : Finset Γ,
    (∀ x, x ∈ s ↔ 0 < μ.real (edge 1 x)) → total μ s ^ 2 ≤ C * s.card

/-- Uniformly bounded representations on complex Hilbert spaces are conjugate
to unitary ones. For a discrete group continuity puts no restriction on π. -/
def Unitarizable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ Γ V), (∃ C : ℝ, ∀ g, ‖π g‖ ≤ C) →
    ∃ e : V ≃L[ℂ] V, (e.congr π).IsUnitary

theorem unbounded_ratio [Countable Γ] {μ : Measure (SimpleGraph Γ)} [IsProbabilityMeasure μ]
    {a b : Γ} (ha : orderOf a = 0) (hb : b ≠ a) (hi : b ≠ a⁻¹)
    (hinv : Invariant μ) (hl : ∀ᵐ H ∂μ, Lines a ha ≤ H)
    (hf : ∀ᵐ H ∂μ, H.IsAcyclic) (hp : 0 < μ.real (edge 1 b)) :
    ¬ BoundedForests Γ := by
  rintro ⟨C,hC,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C / μ.real (edge 1 b)^2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨hm,hf',s,hs,hw,hd⟩ := translated_forests hinv ha hb hi hl hf n
  have : IsProbabilityMeasure (μ.map (theta a b n)) :=
    (Measure.isProbabilityMeasure_map_iff (theta_measurable _ _ _).aemeasurable).mpr inferInstance
  have huu := (h _ hm hf' s hs).trans (mul_le_mul_of_nonneg_left
    (show (s.card:ℝ) ≤ 2*n by exact_mod_cast hw) hC)
  have he := (pow_le_pow_left₀ (by positivity) hd 2).trans huu
  nlinarith only [he, mul_lt_mul_of_pos_left hn hn']

theorem unbounded_of_cost [Countable Γ] (N : Network Γ) {a : Γ}
    (ha : orderOf a = 0) (he : N.graph.Adj 1 a) (hc : 1 < edgeCost N) :
    ¬ BoundedForests Γ := by
  obtain ⟨F,hm,he',hl,hf,hb⟩ := relative_lines N ha he
  let μ := (labels N.graph.edgeSet).map F
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    hm.aemeasurable).mpr inferInstance
  have h2 : 2 < total μ N.star := by
    rw [total_map hm]
    linarith
  obtain ⟨b,hb',hi,hp⟩ := extra_edge (a := a) h2
  refine unbounded_ratio ha hb' hi (invariant_factor hm he') ?_
    ((ae_map_iff hm.aemeasurable forest_measurable).mpr hf) hp
  apply (ae_map_iff hm.aemeasurable ?_).mpr
  · exact ae_of_all _ fun w => (hl w).1
  · have eq : {H : SimpleGraph Γ | Lines a ha ≤ H} =
        ⋂ x : Γ, ⋂ y : Γ, {H : SimpleGraph Γ | (Lines a ha).Adj x y → H.Adj x y} := by
      ext H; simp; rfl
    rw [eq]
    exact .iInter fun x => .iInter fun y =>
      measurableSet_setOfPred.mpr (measurable_const.imp (measurable_iff_adj.mp measurable_id x y))

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [Group.FG Γ]

/-- Corollary 6. The external statements concern the lower bound on cost,
maximality for Bernoulli factors and the uniform forest inequality. -/
theorem not_unitarizable {a : Γ} (ha : orderOf a = 0)
    (floor : ∀ A : FreeAction Γ, 1 ≤ A.price)
    (maximal : ∀ N : Network Γ, N.graph.Adj 1 a → ∀ A : FreeAction Γ, A.price ≤ edgeCost N)
    (bound : Unitarizable Γ → BoundedForests Γ) (hp : ¬ FixedPriceOne Γ) :
    ¬ Unitarizable Γ := by
  have := countable_fg (Γ := Γ)
  obtain ⟨N,he⟩ := network_exists ha
  exact fun hu => unbounded_of_cost N ha he
    ((price_criterion N ha he floor (maximal N he)).mpr hp) (bound hu)

end SpanningForest.Relative
