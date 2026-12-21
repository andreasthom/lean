module

public import Bergman.PeterWeyl
public import Bergman.Cancel
public import Bergman.Axes
public import Bergman.Rigidity

/-! The restriction and Peter–Weyl inputs, and the final statements. -/
@[expose] public noncomputable section
namespace Bergman
open Function Topology Matrix

universe u
variable {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

/-- Add a weight-one summand to any representation, retaining every
distinction it makes. This proves the direct-sum step of Lemma 4.1. -/
theorem add_weight_one (i : Circle →ₜ* A) (S : Seed i)
    {m : ℕ} (ρ : A →ₜ* U m) :
    ∃ R : Seed i, ∀ x y, R.ρ x = R.ρ y → ρ x = ρ y := by
  obtain ⟨v,a,ha⟩ := circle_splits (ρ.comp i)
  let d : Bool → ℕ := fun b => Bool.rec (motive := fun _ => ℕ) m S.m b
  let f : ∀ b, A →ₜ* U (d b) := Bool.rec (motive := fun b => A →ₜ* U (d b))
    (conjugate v ρ) S.ρ
  let w : ∀ b, Fin (d b) → ℤ :=
    Bool.rec (motive := fun b => Fin (d b) → ℤ) a S.weights
  let e : Slots d ≃ Fin (total d) := Fintype.equivFin (Σ b : Bool, Fin (d b))
  let c (j : Fin (total d)) := w (e.symm j).1 (e.symm j).2
  have hc : ∃ j, c j = 1 := by
    obtain ⟨j,hj⟩ := S.one
    refine ⟨e ⟨true,j⟩, ?_⟩
    unfold c
    rw [e.symm_apply_apply]
    exact hj
  have hd (z : Circle) : (directSum (d := d) f (i z)).val =
      diagonal (fun j => (z : ℂ) ^ c j) := by
    apply directSum_diag (d := d) f (i z) (fun b j => (z : ℂ) ^ w b j)
    intro b
    cases b
    · exact ha z
    · exact S.diag z
  refine ⟨⟨total d, directSum (d := d) f, c, hc, hd⟩, fun x y h => ?_⟩
  have he : v * ρ x * v⁻¹ = v * ρ y * v⁻¹ := directSum_detect (d := d) f h false
  exact mul_left_cancel (mul_right_cancel he)

/-- A finite-dimensional faithful unitary representation exists.
This is the input used for compact Lie groups. -/
def UnitaryLinear (A : Type u) [Group A] [TopologicalSpace A] : Prop :=
  ∃ d : ℕ, ∃ ρ : A →ₜ* U d, Injective ρ

lemma UnitaryLinear.separates (h : UnitaryLinear A) : PointSeparation A := by
  obtain ⟨d,ρ,hρ⟩ := h
  exact fun _ _ hxy => ⟨d,ρ,hρ.ne hxy⟩

theorem weight_one_lemma {i : Circle →ₜ* A}
    (hi : Injective i) (h : UnitaryLinear A) : FaithfulSeed i := by
  obtain ⟨S⟩ := restriction_one i hi h.separates
  obtain ⟨_,ρ,hρ⟩ := h
  obtain ⟨R,hR⟩ := add_weight_one i S ρ
  exact ⟨R, fun x y e => hρ (hR x y e)⟩

theorem separating_seeds {i : Circle →ₜ* A}
    (hi : Injective i) (h : PointSeparation A) : SeparatingSeeds i := by
  obtain ⟨S⟩ := restriction_one i hi h
  intro x y
  by_cases e : x = y
  · exact ⟨S, fun _ => e⟩
  obtain ⟨_,ρ,hρ⟩ := h x y e
  obtain ⟨R,hR⟩ := add_weight_one i S ρ
  exact ⟨R, fun eq => (hρ (hR x y eq)).elim⟩

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Every diagram over G with compact Hausdorff ambient groups has
a compact Hausdorff amalgam. All embeddings are continuous. -/
def AmalgamationBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] (i : G →ₜ* A) (j : G →ₜ* B),
    Injective i → Injective j → CompactAmalgam i j

/-- The finite-dimensional assertion, expressed for all compact groups
equipped with faithful finite-dimensional unitary representations. -/
def LinearBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] (i : G →ₜ* A) (j : G →ₜ* B),
    Injective i → Injective j → UnitaryLinear A → UnitaryLinear B → UnitaryAmalgam i j

/-- For linear groups Peter–Weyl is unnecessary. -/
theorem linear_case (pos : EventualCharacters)
    (T : Torus G) (rigid : Rigid G) : LinearBase.{u} G := by
  intro A B _ _ _ _ _ _ _ _ _ _ i j hi hj lA lB
  exact propositionA T i j pos rigid
    (weight_one_lemma (hi.comp T.inj) lA)
    (weight_one_lemma (hj.comp T.inj) lB)

theorem rank_one (pos : EventualCharacters)
    (T : Torus G) (rigid : Rigid G) :
    LinearBase.{u} G ∧ AmalgamationBase.{u} G := by
  constructor
  · exact linear_case pos T rigid
  · intro A B _ _ _ _ _ _ _ _ _ _ i j hi hj
    exact compact_of_separation T i j pos rigid
      (separating_seeds (hi.comp T.inj) (peter_weyl A))
      (separating_seeds (hj.comp T.inj) (peter_weyl B))

/-- The circle case needs no rank-one Lie theory. -/
theorem circle_case (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    LinearBase.{u} Circle ∧ AmalgamationBase.{u} Circle :=
  rank_one (characters_of_catlin cd) circleTorus circle_rigidity

/-- All three linear cases are independent of Peter–Weyl. -/
theorem linear_certificate (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    LinearBase.{u} Circle ∧ LinearBase.{u} SU2 ∧ LinearBase.{u} SO3 :=
  let p := characters_of_catlin cd
  ⟨linear_case p circleTorus circle_rigidity, linear_case p suTorus (compact_rigidity SU2),
    linear_case p soTorus (compact_rigidity SO3)⟩

/-- The character assertion of Proposition C implies both amalgamation
conclusions for all three groups. -/
theorem certificate_of_characters (p : EventualCharacters) :
    (LinearBase.{u} Circle ∧ LinearBase.{u} SU2 ∧ LinearBase.{u} SO3) ∧
    (AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3) := by
  have a := rank_one p circleTorus circle_rigidity
  have b := rank_one p suTorus (compact_rigidity SU2)
  have c := rank_one p soTorus (compact_rigidity SO3)
  exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩

/-- Proposition A for linear groups and Theorem B, conditional only on the
frame form of the Catlin–D'Angelo implication in each positive rank. -/
theorem certificate (cd : ∀ m : ℕ, 0 < m → CatlinDAngelo m) :
    (LinearBase.{u} Circle ∧ LinearBase.{u} SU2 ∧ LinearBase.{u} SO3) ∧
    (AmalgamationBase.{u} Circle ∧ AmalgamationBase.{u} SU2 ∧ AmalgamationBase.{u} SO3) :=
  certificate_of_characters (characters_of_catlin cd)

end Bergman
