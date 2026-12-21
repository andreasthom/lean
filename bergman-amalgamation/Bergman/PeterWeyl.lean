module

public import Bergman.Spectral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UrysohnsLemma

/-! Peter–Weyl point separation. A continuous function separating two
points gives distinct translates in L². A compact operator commuting with
translations then supplies a finite-dimensional invariant subspace. -/
@[expose] public noncomputable section
namespace Bergman
open Matrix MeasureTheory Module
open scoped InnerProductSpace

universe u v
namespace HilbertAction

variable {G : Type u} [Group G] [TopologicalSpace G]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma finite_matrix (ρ : Action G E) (V : Submodule ℂ E) [FiniteDimensional ℂ V]
    (stable : ∀ g v, v ∈ V → ρ.act g v ∈ V) {x y : G} {w : E}
    (hw : w ∈ V) (hne : ρ.act x w ≠ ρ.act y w) :
    ∃ d : ℕ, ∃ π : G →ₜ* U d, π x ≠ π y := by
  let L (g : G) : V →ₗᵢ[ℂ] V := {
    toFun := fun v => ⟨ρ.act g v.val, stable g _ v.property⟩
    map_add' := fun a b => Subtype.ext (map_add (ρ.act g) a.val b.val)
    map_smul' := fun c a => Subtype.ext (map_smul (ρ.act g) c a.val)
    norm_map' := fun a => (ρ.act g).norm_map a.val }
  let b := stdOrthonormalBasis ℂ V
  let M := LinearMap.toMatrix b.toBasis b.toBasis
  let D (g : G) := M (L g).toLinearMap
  have hd (g : G) : D g ∈ unitaryGroup _ ℂ := by
    have surj : Function.Surjective (L g) := by
      intro v
      refine ⟨L g⁻¹ v,Subtype.ext ?_⟩
      change ρ.act g (ρ.act g⁻¹ v.val) = v.val
      rw [← ρ.mul, mul_inv_cancel, ρ.one]
    exact (LinearIsometryEquiv.ofSurjective (L g) surj).toMatrix_mem_unitaryGroup b b
  let π : G →ₜ* U (finrank ℂ V) := {
    toFun := fun g => ⟨D g, hd g⟩
    map_one' := by
      apply Subtype.ext
      have h : (L 1).toLinearMap = LinearMap.id := LinearMap.ext fun v => Subtype.ext (ρ.one v.val)
      change M (L 1).toLinearMap = 1
      rw [h]
      exact LinearMap.toMatrix_id _
    map_mul' := by
      intro g h
      apply Subtype.ext
      have he : (L (g*h)).toLinearMap = (L g).toLinearMap.comp (L h).toLinearMap :=
        LinearMap.ext fun v => Subtype.ext (ρ.mul g h v.val)
      change M (L (g*h)).toLinearMap = D g * D h
      rw [he]
      exact LinearMap.toMatrix_comp _ b.toBasis _ _ _
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      have h : Continuous fun g => L g (b j) := by
        apply Continuous.subtype_mk
        exact ρ.cont _
      change Continuous (fun g => M (L g).toLinearMap i j)
      simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
      exact continuous_const.inner h }
  refine ⟨_,π,fun h => hne ?_⟩
  have he : M (L x).toLinearMap = M (L y).toLinearMap := congrArg Subtype.val h
  exact congrArg Subtype.val (DFunLike.congr_fun (M.injective he) (⟨w,hw⟩ : V))

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

abbrev H (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] := Lp ℂ 2 (Measure.haar : Measure G)

def regular (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] : Action G (H G) where
  act x := Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left Measure.haar x⁻¹)
  one v := by
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left Measure.haar (1 : G)⁻¹) v = v
    simp only [inv_one, one_mul]
    exact DFunLike.congr_fun (Lp.compMeasurePreserving_id (E := ℂ) (μb := (Measure.haar : Measure G))
        (p := 2)) v
  mul x y v := by
    have h := Lp.compMeasurePreserving_comp_apply v
      (measurePreserving_mul_left Measure.haar y⁻¹) (measurePreserving_mul_left Measure.haar x⁻¹)
    simp only [Function.comp_def, ← mul_assoc, ← _root_.mul_inv_rev] at h
    exact h
  cont v := by
    let a : C(G × G, G) := ⟨fun p => p.1⁻¹ * p.2, continuous_fst.inv.mul continuous_snd⟩
    exact (continuous_const (y := v)).compMeasurePreservingLp a.curry.continuous
      (fun x => measurePreserving_mul_left Measure.haar x⁻¹) (by simp)

set_option maxHeartbeats 900000 in
lemma translate (f : C(G, ℂ)) (x : G) :
    (regular G).act x (ContinuousMap.toLp 2 Measure.haar ℂ f) =
    ContinuousMap.toLp 2 Measure.haar ℂ (f.comp ⟨fun a => x⁻¹ * a, continuous_const.mul continuous_id⟩) := by
  let h := measurePreserving_mul_left Measure.haar x⁻¹
  let F : C(G, ℂ) := f.comp ⟨fun a => x⁻¹ * a, continuous_const.mul continuous_id⟩
  let v : H G := ContinuousMap.toLp 2 Measure.haar ℂ f
  apply Lp.ext
  change ⇑(Lp.compMeasurePreserving _ h v) =ᵐ[Measure.haar]
    ⇑(ContinuousMap.toLp 2 Measure.haar ℂ F)
  refine (Lp.coeFn_compMeasurePreserving v h).trans ?_
  refine Filter.EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    Measure.haar F).symm
  exact h.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) Measure.haar f)

lemma distinguish (x y : G) (h : x ≠ y) :
    ∃ w : H G, (regular G).act x w ≠ (regular G).act y w := by
  obtain ⟨f,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := G) (x := x⁻¹)) (isClosed_singleton (x := y⁻¹))
    (Set.disjoint_singleton.mpr (inv_injective.ne h))
  let F : C(G, ℂ) := ⟨fun g => (f g : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  refine ⟨ContinuousMap.toLp 2 Measure.haar ℂ F,fun he => ?_⟩
  rw [translate, translate] at he
  have eq := DFunLike.congr_fun (ContinuousMap.toLp_injective Measure.haar he) (1 : G)
  have ex : f x⁻¹ = 0 := hx (Set.mem_singleton _)
  have ey : f y⁻¹ = 1 := hy (Set.mem_singleton _)
  simp [F, ex, ey] at eq

end HilbertAction

/-- The point-separation form of the Peter–Weyl theorem. -/
def PeterWeyl : Prop :=
  ∀ (A : Type u) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A], PointSeparation A

open HilbertAction in
theorem peter_weyl : PeterWeyl.{u} := by
  intro G _ _ _ _ _ x y h
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨w,hw⟩ := distinguish x y h
  obtain ⟨V,hV,hs,v,hv,he⟩ := separates (regular G) hw
  exact finite_matrix (regular G) V hs hv he

end Bergman
