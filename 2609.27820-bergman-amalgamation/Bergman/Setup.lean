module

public import Bergman.PeterWeyl
public import Bergman.DirectSum
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Bergman.Axes
public import Bergman.Rigidity

/-! Faithful seeds and statements of Proposition A and Theorem B. -/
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

/-- Every diagram over G with compact Hausdorff ambient groups has
a compact Hausdorff amalgam. All embeddings are continuous. -/
def AmalgamationBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] (i : G →ₜ* A) (j : G →ₜ* B),
    Injective i → Injective j → CompactAmalgam i j

open scoped Manifold ContDiff
universe v

/-- Proposition A for arbitrary compact Hausdorff real Lie groups.
The common target is a finite-dimensional unitary group. -/
def LieBase (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace E A] [ChartedSpace F B] [LieGroup 𝓘(ℝ,E) ∞ A] [LieGroup 𝓘(ℝ,F) ∞ B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (i : G →ₜ* A) (j : G →ₜ* B), Function.Injective i → Function.Injective j → UnitaryAmalgam i j

end Bergman
