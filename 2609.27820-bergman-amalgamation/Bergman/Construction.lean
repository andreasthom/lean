module
public import Bergman.Faithful
public import Bergman.Reduction

/-! §§4–5. The circle is treated first. In the compact case the
Peter–Weyl family is chosen on the resulting circle amalgam K. -/
@[expose] public noncomputable section
namespace Bergman
open Function Topology Matrix
open scoped Manifold ContDiff
universe u v

/-- The weight-one consequence of Bröcker–tom Dieck III.4.5 used in Lemma 4.1.
The representation is written in an adapted orthonormal basis. -/
def RestrictionTheorem : Prop :=
  ∀ (A : Type u) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] (i : Circle →ₜ* A), Injective i → Nonempty (Seed i)

/-- Direct proof of the required special case. Peter–Weyl separates the circle,
so the subgroup of occurring weights has trivial annihilator. -/
theorem restriction_theorem : RestrictionTheorem.{u} := by
  intro A _ _ _ _ _ i hi
  exact restriction_one i hi (peter_weyl A)

/-- Lemma 4.1. R₀ is faithful, S supplies weight one. -/
theorem weight_one_lemma (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type u} [Group A] [TopologicalSpace A] [ChartedSpace E A]
    [LieGroup 𝓘(ℝ,E) ∞ A] [CompactSpace A] [T2Space A]
    (i : Circle →ₜ* A) (hi : Injective i) : FaithfulSeed i := by
  let : IsTopologicalGroup A := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
  obtain ⟨_,ρ,hρ⟩ := compact_lie_linear E A
  obtain ⟨S⟩ := restriction_theorem A i hi
  obtain ⟨R,hR⟩ := add_weight_one i S ρ
  exact ⟨R,fun x y e => hρ (hR x y e)⟩

/-- Proposition A for the circle. Match the two weight lists using
Proposition 3.1 with the roles of the lists interchanged. -/
theorem circleA (pos : ∀ m : ℕ, 0 < m → PropositionC m) :
    LieBase.{u,v} Circle := by
  intro E F _ _ _ _ A B _ _ _ _ _ _ _ _ _ _ _ _ i j hi hj
  obtain ⟨R,hR⟩ := weight_one_lemma E i hi
  obtain ⟨S,hS⟩ := weight_one_lemma F j hj
  obtain ⟨N,hN⟩ := faithful_characters pos R.m R.pos S.weights S.one
  obtain ⟨M,hM⟩ := faithful_characters pos S.m S.pos R.weights R.one
  let n := max N M
  obtain ⟨Φ,hΦ,eΦ⟩ := hN n (le_max_left _ _)
  have h := hM n (le_max_right _ _)
  rw [show dimension S.m R.m n = dimension R.m S.m n by
    unfold dimension; rw [Nat.mul_right_comm]] at h
  obtain ⟨Ψ,hΨ,eΨ⟩ := h
  let π := Φ.comp R.ρ
  let τ := Ψ.comp S.ρ
  have he (z : Circle) : tr ((π.comp i) z) = tr ((τ.comp j) z) := by
    change tr (Φ (R.ρ (i z))) = tr (Ψ (S.ρ (j z)))
    rw [eΦ, eΨ, restrict_H R.weights S.weights n z _ (R.diag z),
      restrict_H S.weights R.weights n z _ (S.diag z), common_swap]
  obtain ⟨v,hv⟩ := circle_rigidity (π.comp i) (τ.comp j) he
  refine ⟨dimension R.m S.m n, by unfold dimension; positivity, π, conjugate v τ,
    hΦ.comp hR, ?_, hv⟩
  exact fun _ _ e => hS (hΨ (mul_left_cancel (mul_right_cancel e)))

variable {G : Type} [Group G] [TopologicalSpace G]

/-- §5. A single conjugation suffices when the circle target is U(D). -/
theorem lieBase_of_torus (T : Torus G) (rigid : Rigid G) (circ : LieBase.{u,v} Circle) :
    LieBase.{u,v} G := by
  intro E F _ _ _ _ A B _ _ _ _ _ _ _ _ _ _ _ _ i j hi hj
  obtain ⟨d,hd,a,b,ha,hb,h⟩ :=
    circ E F (i.comp T.t) (j.comp T.t) (hi.comp T.inj) (hj.comp T.inj)
  obtain ⟨v,hv⟩ := agree_on_torus T rigid (a.comp i) (b.comp j)
    (fun z => congrArg tr (h z))
  exact ⟨d,hd,a,conjugate v b,ha,fun _ _ e => hb (mul_left_cancel (mul_right_cancel e)),hv⟩

/-- §5. First form K over T. Then separate points of K and intertwine
the two restricted representations in each coordinate. -/
theorem amalgamationBase_of_torus (T : Torus G) (rigid : Rigid G) (circ : AmalgamationBase.{u} Circle) :
    AmalgamationBase.{u} G := by
  intro A B _ _ _ _ _ _ _ _ _ _ i j hi hj
  obtain ⟨K,_,_,_,_,_,a,b,ha,hb,h⟩ :=
    circ (i.comp T.t) (j.comp T.t) (hi.comp T.inj) (hj.comp T.inj)
  let I := {p : K × K // p.1 ≠ p.2}
  choose d ρ hρ using (fun p : I => peter_weyl K p.val.1 p.val.2 p.property)
  have agree (r : I) := agree_on_torus T rigid ((ρ r).comp (a.comp i)) ((ρ r).comp (b.comp j))
    (fun z => congrArg (fun k => tr (ρ r k)) (h z))
  choose v hv using agree
  let π := assemble (d := d) (fun r => (ρ r).comp a)
  let τ := assemble (d := d) (fun r => conjugate (v r) ((ρ r).comp b))
  refine ⟨(∀ r, U (d r)), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    π, τ, (map_continuous π).isClosedEmbedding ?_, (map_continuous τ).isClosedEmbedding ?_, ?_⟩
  · intro x y he
    apply ha.injective
    by_contra hn
    let r : I := ⟨(a x,a y),hn⟩
    exact hρ r (congrFun he r)
  · intro x y he
    apply hb.injective
    by_contra hn
    let r : I := ⟨(b x,b y),hn⟩
    exact hρ r (mul_left_cancel (mul_right_cancel (congrFun he r)))
  · exact fun g => funext fun r => hv r g

def PropositionA : Prop :=
  LieBase.{u,v} Circle ∧ LieBase.{u,v} SU2 ∧ LieBase.{u,v} SO3

def TheoremB : Prop :=
  AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3

theorem propositionA (c : ∀ m : ℕ, 0 < m → PropositionC m) :
    PropositionA.{u,v} := by
  have h := circleA.{u,v} c
  exact ⟨h,lieBase_of_torus suTorus (compact_rigidity SU2) h,lieBase_of_torus soTorus (compact_rigidity SO3) h⟩

theorem theoremB (a : LieBase.{u,v} Circle) : TheoremB.{u} := by
  have h : AmalgamationBase.{u} Circle := circleB a
  exact ⟨h,amalgamationBase_of_torus suTorus (compact_rigidity SU2) h,
    amalgamationBase_of_torus soTorus (compact_rigidity SO3) h⟩

end Bergman
