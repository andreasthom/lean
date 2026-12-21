module

public import Bergman.Reduction
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Compact Lie groups are linear. Squaring strictly increases distance
from the origin of a chart close to the identity. A kernel inside this
neighbourhood must be trivial because it is compact. -/
@[expose] public noncomputable section
namespace Bergman
open Topology Filter Set
open scoped Manifold ContDiff

universe u v
namespace Lie
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma growth {p : E} (f : E × E → E) (hd : DifferentiableAt ℝ f (p,p))
    (hl : (fun x => f (x,p)) =ᶠ[𝓝 p] id) (hr : (fun x => f (p,x)) =ᶠ[𝓝 p] id) :
    ∀ᶠ x in 𝓝 p, x ≠ p → ‖x-p‖ < ‖f (x,x) - p‖ := by
  let D := fderiv ℝ f (p,p)
  have hD : HasFDerivAt f D (p,p) := hd.hasFDerivAt
  have h0 := hl.eq_of_nhds
  change f (p,p) = p at h0
  have hI := hasFDerivAt_id (𝕜 := ℝ) p
  have hC := hasFDerivAt_const (𝕜 := ℝ) p p
  have h₁ := (hD.comp (f := fun x => (x,p)) p (hI.prodMk hC)).unique (hI.congr_of_eventuallyEq hl)
  have h₂ := (hD.comp (f := fun x => (p,x)) p (hC.prodMk hI)).unique (hI.congr_of_eventuallyEq hr)
  have hdg (w : E) : D (w,w) = w+w := by
    have e₁ : D (w,0) = w := DFunLike.congr_fun h₁ w
    have e₂ : D (0,w) = w := DFunLike.congr_fun h₂ w
    rw [show (w,w) = (w,0) + (0,w) by simp, map_add, e₁,e₂]
  have h := (hasFDerivAt_iff_isLittleO.mp hD).def (show (0:ℝ) < 1/2 by norm_num)
  have t : Tendsto (fun x => (x,x)) (𝓝 p) (𝓝 (p,p)) :=
    (continuousAt_id.prodMk_nhds continuousAt_id)
  filter_upwards [t.eventually h] with x hx hx'
  change ‖f (x,x) - f (p,p) - D (x-p,x-p)‖ ≤ 1/2 * ‖(x-p,x-p)‖ at hx
  rw [h0, hdg, Prod.norm_def, max_self, ← two_smul ℝ (x-p)] at hx
  have hn := norm_sub_norm_le ((2:ℝ) • (x-p)) (f (x,x)-p)
  rw [norm_sub_rev ((2:ℝ) • (x-p)) (f (x,x)-p), norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hn
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hx')]

variable (E) (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ,E) ∞ G]

include E in
set_option maxHeartbeats 800000 in
lemma local_growth :
    ∃ (s : Set G) (r : G → ℝ), IsOpen s ∧ 1 ∈ s ∧ ContinuousOn r s ∧ (∀ x, r 1 ≤ r x) ∧
      ∀ x ∈ s, x ≠ 1 → r x < r (x*x) := by
  let e := chartAt E (1 : G)
  let p := e 1
  let f (z : E × E) := e (e.symm z.1 * e.symm z.2)
  have h1 : (1 : G) ∈ e.source := mem_chart_source _ _
  have ep : e.symm p = 1 := e.left_inv h1
  have ht := e.open_target.mem_nhds (e.map_source h1)
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm p := by
    apply (contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓘(ℝ,E)) (1 : G)).contMDiffAt
    simp
  have hm : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞
      (fun z : E × E => e.symm z.1 * e.symm z.2) (p,p) :=
    (hh.comp (p,p) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)).mul
      (hh.comp (p,p) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
  have ho : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (e.symm p * e.symm p) := by
    rw [ep, one_mul]
    exact contMDiffAt_extChartAt (I := 𝓘(ℝ,E)) (x := (1 : G))
  have hd : DifferentiableAt ℝ f (p,p) :=
    (contMDiffAt_iff_contDiffAt.mp (ho.comp (p,p) hm)).differentiableAt (by simp)
  have hl : (fun x => f (x,p)) =ᶠ[𝓝 p] id :=
    eventually_of_mem ht fun x hx => by simp [f, ep, e.right_inv hx]
  have hr : (fun x => f (p,x)) =ᶠ[𝓝 p] id :=
    eventually_of_mem ht fun x hx => by simp [f, ep, e.right_inv hx]
  let r (x : G) := ‖e x - p‖
  have hevent : ∀ᶠ x in 𝓝 (1 : G), x ∈ e.source ∧ (x ≠ 1 → r x < r (x*x)) := by
    filter_upwards [e.open_source.mem_nhds h1,
      (e.continuousAt h1).tendsto.eventually (growth f hd hl hr)] with x hx he
    refine ⟨hx,fun hn => ?_⟩
    have hne : e x ≠ p := fun h => hn (e.injOn hx h1 h)
    simpa only [r, f, e.left_inv hx] using he hne
  obtain ⟨s,hsub,hop,hmem⟩ := mem_nhds_iff.mp hevent
  exact ⟨s,r,hop,hmem,((e.continuousOn.mono (fun _ h => (hsub h).1)).sub
    continuousOn_const).norm,by intro x; simp [r,p],fun _ h => (hsub h).2⟩

end Lie

set_option maxHeartbeats 800000 in
/-- Finitely many representations cut the common kernel down to a chart.
At a maximum of the chart radius, strict growth under squaring rules out
a nontrivial kernel. -/
theorem compact_lie_linear (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [CompactSpace G] [T2Space G] : UnitaryLinear G := by
  classical
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
  obtain ⟨s,r,hop,h1,hcont,hmin,hgrowth⟩ := Lie.local_growth E G
  have sep (x : ↥(sᶜ : Set G)) : ∃ d : ℕ, ∃ ρ : G →ₜ* U d, ρ x.val ≠ ρ 1 :=
    peter_weyl G x.val 1 (fun h => x.property (h.symm ▸ h1))
  choose d ρ hρ using sep
  let O (x : ↥(sᶜ : Set G)) := {y : G | ρ x y ≠ ρ x 1}
  have hopen (x) : IsOpen (O x) := isOpen_ne_fun (map_continuous (ρ x)) continuous_const
  obtain ⟨t,ht⟩ := hop.isClosed_compl.isCompact.elim_finite_subcover O hopen
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hρ _⟩)
  let e := (Fintype.equivFin t).symm
  let n (j : Fin (Fintype.card t)) := d (e j).val
  let f : ∀ j, G →ₜ* U (n j) := fun j => ρ (e j).val
  let π := directSum (d := n) f
  let K := {x : G | π x = 1}
  have hsub : K ⊆ s := by
    intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht (show x ∈ sᶜ from hn))
    obtain ⟨hi,hneq⟩ := Set.mem_iUnion.mp hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have hh := directSum_detect (d := n) f (show π x = π 1 from
      (show π x = 1 from hx).trans (map_one π).symm) j
    change ρ (e j).val x = ρ (e j).val 1 at hh
    rw [hj] at hh
    exact hneq hh
  have hK : IsCompact K := (isClosed_eq (map_continuous π) continuous_const).isCompact
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨1,map_one π⟩ (hcont.mono hsub)
  have hlt (x : G) (hx : x ∈ K) (hn : x ≠ 1) : r x < r z := by
    apply lt_of_lt_of_le (hgrowth x (hsub hx) hn)
    apply hmax
    change π (x*x) = 1
    rw [map_mul, show π x = 1 from hx, one_mul]
  have hz1 : z = 1 := by
    by_contra hn
    exact lt_irrefl _ (hlt z hz hn)
  refine ⟨_,π, fun x y h => ?_⟩
  apply mul_inv_eq_one.mp
  by_contra hn
  have hx : x * y⁻¹ ∈ K := by
    change π (x * y⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  exact (hlt _ hx hn).not_ge (hz1.symm ▸ hmin _)

/-- Proposition A for arbitrary compact Hausdorff real Lie groups.
The common target is a finite-dimensional unitary group. -/
def LieBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace F B] [LieGroup 𝓘(ℝ,E) ∞ A] [LieGroup 𝓘(ℝ,F) ∞ B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (i : G →ₜ* A) (j : G →ₜ* B), Function.Injective i → Function.Injective j → UnitaryAmalgam i j

lemma LinearBase.lie {G : Type} [Group G] [TopologicalSpace G]
    (h : LinearBase.{u} G) : LieBase.{u,v} G := by
  intro E F _ _ _ _ A B _ _ _ _ _ _ _ _ _ _ _ _ i j hi hj
  let : IsTopologicalGroup A := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
  let : IsTopologicalGroup B := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞
  exact h i j hi hj (compact_lie_linear E A) (compact_lie_linear F B)

/-- Proposition A and Theorem B for the three bases, with the
Catlin–D'Angelo implication on frame kernels as the only input. -/
theorem paper_certificate (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    (LieBase.{u,v} Circle ∧ LieBase.{u,v} SU2 ∧ LieBase.{u,v} SO3) ∧
    (AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3) := by
  obtain ⟨⟨a,b,c⟩,d⟩ := certificate.{u} cd
  exact ⟨⟨a.lie,b.lie,c.lie⟩,d⟩

end Bergman
