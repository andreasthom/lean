module

public import Bergman.Characters

/-! Diagrams, common unitary targets and compact amalgams. -/
@[expose] public noncomputable section
namespace Bergman
open Function Topology

universe u
variable {G : Type} [Group G] [TopologicalSpace G]
  {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

/-- Every conjugacy class meets the specified circle. -/
structure Torus (G : Type) [Group G] [TopologicalSpace G] where
  t : Circle →ₜ* G
  inj : Injective t
  covers : ∀ g : G, ∃ h : G, ∃ z : Circle, g = h * t z * h⁻¹

/-- Character rigidity, stated for actual finite-dimensional unitary maps. -/
def Rigid (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {d : ℕ} (π τ : G →ₜ* U d), (∀ g, tr (π g) = tr (τ g)) →
    ∃ v : U d, ∀ g, π g = v * τ g * v⁻¹

/-- Circle weights are taken in an adapted orthonormal basis. -/
structure Seed (i : Circle →ₜ* A) where
  m : ℕ
  ρ : A →ₜ* U m
  weights : Fin m → ℤ
  one : ∃ j, weights j = 1
  diag : ∀ z, (ρ (i z)).val = Matrix.diagonal fun j => (z : ℂ) ^ weights j

lemma Seed.pos {i : Circle →ₜ* A} (R : Seed i) : 0 < R.m := by
  obtain ⟨j,_⟩ := R.one
  exact Nat.zero_lt_of_lt j.isLt

/-- A faithful representation with weight one on the given circle. -/
def FaithfulSeed (i : Circle →ₜ* A) : Prop := ∃ R : Seed i, Injective R.ρ

def conjugate {d : ℕ} (v : U d) (τ : B →ₜ* U d) : B →ₜ* U d where
  toFun x := v * τ x * v⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; group
  continuous_toFun := (continuous_const.mul (map_continuous τ)).mul continuous_const

lemma trace_conj {d : ℕ} (v w : U d) : tr (v * w * v⁻¹) = tr w := by
  change (v.val * w.val * v⁻¹.val).trace = _
  rw [Matrix.trace_mul_cycle, show v⁻¹.val * v.val = 1 from v.property.1, one_mul]
  rfl

/-- Israel's reduction in a single coordinate. -/
lemma agree_on_torus (T : Torus G) (rigid : Rigid G) {d : ℕ} (π τ : G →ₜ* U d)
    (h : ∀ z, tr (π (T.t z)) = tr (τ (T.t z))) :
    ∃ v : U d, ∀ g, π g = v * τ g * v⁻¹ := by
  apply rigid π τ
  intro g
  obtain ⟨a,z,rfl⟩ := T.covers g
  simp only [map_mul, map_inv, trace_conj, h]

variable (i : G →ₜ* A) (j : G →ₜ* B)

/-- The finite-dimensional conclusion of Proposition A. -/
def UnitaryAmalgam : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (π : A →ₜ* U d) (τ : B →ₜ* U d),
    Injective π ∧ Injective τ ∧ ∀ g, π (i g) = τ (j g)

/-- Continuous closed embeddings into a compact Hausdorff group.
No condition is imposed on the rest of the intersection. -/
def CompactAmalgam : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
    (_ : CompactSpace K) (_ : T2Space K) (π : A →ₜ* K) (τ : B →ₜ* K),
    IsClosedEmbedding π ∧ IsClosedEmbedding τ ∧ ∀ g, π (i g) = τ (j g)

def assemble {I : Type u} {d : I → ℕ} (f : ∀ r, A →ₜ* U (d r)) :
    A →ₜ* (∀ r, U (d r)) where
  toFun a r := f r a
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  continuous_toFun := continuous_pi fun r => map_continuous (f r)

end Bergman
