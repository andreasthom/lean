module
public import Bergman.Linearity
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Instances.Unitary

/-! Bergman, §1 (2)–(3), in the direction used at the end of §4.
The circle case uses the unitary groups as in Joswig–Kummer–Thom–Yun, §2. -/
@[expose] public noncomputable section
namespace Bergman
open Function Topology
open scoped Manifold ContDiff
universe u v

/-- The reduction from compact Lie groups to compact Hausdorff groups. -/
def CircleReduction : Prop := LieBase.{u,v} Circle → AmalgamationBase.{u} Circle

namespace Reduction

variable {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

section
variable [IsTopologicalGroup A] [CompactSpace A] [T2Space A]

/-- Add a fixed representation faithful on the circle to each point separator. -/
lemma augment {i : Circle →ₜ* A} {m : ℕ} (σ : A →ₜ* U m) (hσ : Injective (σ.comp i))
    {x y : A} (hne : x ≠ y) :
    ∃ d : ℕ, ∃ π : A →ₜ* U d, Injective (π.comp i) ∧ π x ≠ π y := by
  obtain ⟨n,ρ,hρ⟩ := peter_weyl A x y hne
  let d : Bool → ℕ := Bool.rec (motive := fun _ => ℕ) m n
  let f : ∀ b, A →ₜ* U (d b) := Bool.rec (motive := fun b => A →ₜ* U (d b)) σ ρ
  exact ⟨_, directSum (d := d) f, fun {z w} e =>
    hσ (directSum_detect (d := d) f (x := i z) (y := i w) e false),
    fun e => hρ (directSum_detect (d := d) f e true)⟩

abbrev Pairs (G : Type u) := {p : G × G // p.1 ≠ p.2}

/-- A separating family for the ambient group, faithful on the circle in every factor. -/
lemma separators (i : Circle →ₜ* A) (hi : Injective i) :
    ∃ d : Pairs A → ℕ, ∃ π : ∀ p : Pairs A, A →ₜ* U (d p),
      ∀ p : Pairs A, Injective ((π p).comp i) ∧ π p p.val.1 ≠ π p p.val.2 := by
  obtain ⟨_,σ,hσ⟩ := compact_lie_detect (EuclideanSpace ℝ (Fin 1)) Circle i hi
  choose d π hπ using fun p : Pairs A => augment σ hσ p.property
  exact ⟨d,π,hπ⟩

end

/-- The finite-dimensional case needed at each pair of coordinates. -/
def UnitaryCase : Prop :=
  ∀ {m n : ℕ} (i : Circle →ₜ* U m) (j : Circle →ₜ* U n),
    Injective i → Injective j → UnitaryAmalgam i j

/-- Apply the unitary case in each coordinate and take the product. -/
theorem product_amalgam (h : UnitaryCase) : AmalgamationBase.{u} Circle := by
  intro A B _ _ _ _ _ _ _ _ _ _ i j hi hj
  obtain ⟨m,π,hπ⟩ := separators i hi
  obtain ⟨n,τ,hτ⟩ := separators j hj
  have hzw : (1 : Circle) ≠ -1 := by
    intro e
    have he := congrArg (fun z : Circle => (z : ℂ)) e
    norm_num at he
  let I := Pairs A × Pairs B
  have coord (r : I) := h ((π r.1).comp i) ((τ r.2).comp j) (hπ r.1).1 (hτ r.2).1
  unfold UnitaryAmalgam at coord
  have step (r : I) : ∃ d : ℕ, ∃ (a : U (m r.1) →ₜ* U d) (b : U (n r.2) →ₜ* U d),
      Injective a ∧ Injective b ∧ ∀ z, a (π r.1 (i z)) = b (τ r.2 (j z)) := by
    obtain ⟨d,_,a,b,ha,hb,e⟩ := coord r
    exact ⟨d,a,b,ha,hb,e⟩
  choose d a b hs using step
  let α := assemble (d := d) (fun r => (a r).comp (π r.1))
  let β := assemble (d := d) (fun r => (b r).comp (τ r.2))
  refine ⟨(∀ r, U (d r)), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    α, β, (map_continuous α).isClosedEmbedding ?_, (map_continuous β).isClosedEmbedding ?_,
    fun z => funext fun r => (hs r).2.2 z⟩
  · intro x y he
    by_contra hn
    let r : I := (⟨(x,y),hn⟩,⟨(j 1,j (-1)),hj.ne hzw⟩)
    exact (hπ r.1).2 ((hs r).1 (congrFun he r))
  · intro x y he
    by_contra hn
    let r : I := (⟨(i 1,i (-1)),hi.ne hzw⟩,⟨(x,y),hn⟩)
    exact (hτ r.2).2 ((hs r).2.1 (congrFun he r))

/-- Transfer a unitary amalgam over the same circle back along isomorphisms. -/
lemma pullback {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {i : Circle →ₜ* G} {j : Circle →ₜ* H} (a : G ≃ₜ* A) (b : H ≃ₜ* B)
    (h : UnitaryAmalgam (a.toContinuousMonoidHom.comp i) (b.toContinuousMonoidHom.comp j)) :
    UnitaryAmalgam i j := by
  obtain ⟨d,hd,π,τ,hπ,hτ,he⟩ := h
  exact ⟨d,hd,π.comp a.toContinuousMonoidHom,τ.comp b.toContinuousMonoidHom,
    hπ.comp a.injective,hτ.comp b.injective,he⟩

/-- The two universes of the Lie hypothesis are arbitrary. Lift the group
and its chart model independently, keeping their original topologies. -/
def liftEquiv (G : Type) [Group G] [TopologicalSpace G] : ULift.{u} G ≃ₜ* G :=
  { MulEquiv.ulift with
    continuous_toFun := Homeomorph.ulift.continuous
    continuous_invFun := Homeomorph.ulift.symm.continuous }

lemma liftLie {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] :
    ∃ c : ChartedSpace (ULift.{v} E) (ULift.{u} G),
      letI := c
      LieGroup 𝓘(ℝ,ULift.{v} E) ∞ (ULift.{u} G) := by
  let a := liftEquiv.{u} G
  let _ := a.toHomeomorph.pullbackChartedSpace (H := E)
  let _ : LieGroup 𝓘(ℝ,E) ∞ (ULift.{u} G) := a.lieGroup_pullbackChartedSpace
  let Φ := (ContinuousLinearEquiv.ulift : ULift.{v} E ≃L[ℝ] E).symm.toDiffeomorph
  exact ⟨Φ.toHomeomorph.chartedSpaceComp (ULift.{u} G),
    Φ.lieGroup_chartedSpaceComp (ULift.{u} G)⟩

lemma lie_case (h : LieBase.{u,v} Circle) (E F : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ChartedSpace E G] [ChartedSpace F H] [LieGroup 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,F) ∞ H]
    [CompactSpace G] [CompactSpace H] [T2Space G] [T2Space H]
    (i : Circle →ₜ* G) (j : Circle →ₜ* H) (hi : Injective i) (hj : Injective j) :
    UnitaryAmalgam i j := by
  obtain ⟨cG,hG⟩ := liftLie.{u,v} (E := E) (G := G)
  obtain ⟨cH,hH⟩ := liftLie.{u,v} (E := F) (G := H)
  let a := (liftEquiv.{u} G).symm
  let b := (liftEquiv.{u} H).symm
  apply pullback a b
  exact h (ULift.{v} E) (ULift.{v} F) _ _ (a.injective.comp hi) (b.injective.comp hj)

/-- TauCeti supplies the native Lie group structure on the unitary elements
of a finite-dimensional real normed star algebra. -/
lemma unitary_atlas (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    [StarRing R] (hc : ContinuousStar R) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : ChartedSpace E (unitary R)), LieGroup 𝓘(ℝ,E) ∞ (unitary R) := by
  let _ := hc
  exact ⟨_,_,_,Unitary.instChartedSpace (R := R),Unitary.instLieGroup (R := R)⟩

open scoped Matrix.Norms.Operator in
/-- Specialize the Lie hypothesis to the two unitary matrix groups. -/
theorem unitary_case (h : LieBase.{u,v} Circle) : UnitaryCase := by
  intro m n i j hi hj
  have atlas (r : ℕ) :
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
        (_ : ChartedSpace E (U r)), LieGroup 𝓘(ℝ,E) ∞ (U r) :=
    unitary_atlas (Mat r) ⟨continuous_id.matrix_conjTranspose⟩
  obtain ⟨E,_,_,_,_⟩ := atlas m
  obtain ⟨F,_,_,_,_⟩ := atlas n
  exact lie_case h E F i j hi hj

end Reduction

/-- Bergman's reduction for the circle. -/
theorem compact_of_lie_circle : CircleReduction.{u,v} :=
  fun h => Reduction.product_amalgam (Reduction.unitary_case h)

theorem circleB (h : LieBase.{u,v} Circle) : AmalgamationBase.{u} Circle :=
  compact_of_lie_circle h

end Bergman
