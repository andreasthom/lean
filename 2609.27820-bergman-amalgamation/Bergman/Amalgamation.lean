module

public import Bergman.Characters

/-! Proposition A and Theorem B. Each coordinate is built from a pair of
representations. Neither is required to be faithful in the product argument. -/
@[expose] public noncomputable section
namespace Bergman
open Function Topology

/-- The representation-theoretic consequence of Proposition C. -/
def EventualCharacters : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {s : ℕ} (k : Fin s → ℕ), (∃ j, k j = 1) →
    ∃ N : ℕ, ∀ n ≥ N, ∃ d : ℕ, ∃ ρ : U m →ₜ* U d, ∀ u, tr (ρ u) = Q k u ^ n

/-- Proposition 3.1. -/
theorem faithful_characters (pos : EventualCharacters) (m : ℕ) (hm : 0 < m)
    {s : ℕ} (c : Fin s → ℤ) (hc : ∃ j, c j = 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ Φ : U m →ₜ* U (dimension m s n),
      Injective Φ ∧ ∀ u, tr (Φ u) = H c n u := by
  obtain ⟨j,hj⟩ := hc
  obtain ⟨N,hN⟩ := pos m hm (absWeights c) ⟨j, by simp [absWeights, hj]⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨_,ρ,hρ⟩ := hN (2*n) (by omega)
  exact realize_H c ⟨j,hj⟩ (by omega) ρ hρ

universe u
variable {G : Type} [Group G] [TopologicalSpace G]
  {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

/-- Every conjugacy class meets the specified circle. -/
structure Torus (G : Type) [Group G] [TopologicalSpace G] where
  t : Circle →ₜ* G
  inj : Injective t
  covers : ∀ g : G, ∃ h : G, ∃ z : Circle, g = h * t z * h⁻¹

def circleTorus : Torus Circle where
  t := ContinuousMonoidHom.id Circle
  inj := fun _ _ h => h
  covers z := ⟨1, z, by simp⟩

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

/-- The two forms of input needed from restriction theory and Peter–Weyl. -/
def FaithfulSeed (i : Circle →ₜ* A) : Prop := ∃ R : Seed i, Injective R.ρ

def SeparatingSeeds (i : Circle →ₜ* A) : Prop :=
  ∀ x y : A, ∃ R : Seed i, R.ρ x = R.ρ y → x = y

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

variable (T : Torus G) (i : G →ₜ* A) (j : G →ₜ* B)

/-- A pair of homomorphisms which agrees on G and retains the
point-separation properties of each input representation. -/
structure Coordinate (R : Seed (i.comp T.t)) (S : Seed (j.comp T.t)) where
  d : ℕ
  pos : 0 < d
  left : A →ₜ* U d
  right : B →ₜ* U d
  agree : ∀ g, left (i g) = right (j g)
  detectLeft : ∀ x y, left x = left y → R.ρ x = R.ρ y
  detectRight : ∀ x y, right x = right y → S.ρ x = S.ρ y

theorem matching (pos : EventualCharacters) (rigid : Rigid G)
    (R : Seed (i.comp T.t)) (S : Seed (j.comp T.t)) :
    Nonempty (Coordinate T i j R S) := by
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
  have he (z : Circle) : tr ((π.comp i) (T.t z)) = tr ((τ.comp j) (T.t z)) := by
    change tr (Φ (R.ρ ((i.comp T.t) z))) = tr (Ψ (S.ρ ((j.comp T.t) z)))
    rw [eΦ, eΨ, restrict_H R.weights S.weights n z _ (R.diag z),
      restrict_H S.weights R.weights n z _ (S.diag z), common_swap]
  obtain ⟨v,hv⟩ := agree_on_torus T rigid _ _ he
  refine ⟨⟨dimension R.m S.m n, by unfold dimension; positivity, π, conjugate v τ,
    hv, fun _ _ h => hΦ h, ?_⟩⟩
  intro x y heq
  exact hΨ (mul_left_cancel (mul_right_cancel heq))

/-- The finite-dimensional conclusion of Proposition A. -/
def UnitaryAmalgam : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ (π : A →ₜ* U d) (τ : B →ₜ* U d),
    Injective π ∧ Injective τ ∧ ∀ g, π (i g) = τ (j g)

theorem propositionA (pos : EventualCharacters) (rigid : Rigid G)
    (ha : FaithfulSeed (i.comp T.t)) (hb : FaithfulSeed (j.comp T.t)) :
    UnitaryAmalgam i j := by
  obtain ⟨R,hR⟩ := ha
  obtain ⟨S,hS⟩ := hb
  obtain ⟨D⟩ := matching T i j pos rigid R S
  exact ⟨D.d, D.pos, D.left, D.right, fun x y h => hR (D.detectLeft x y h),
    fun x y h => hS (D.detectRight x y h), D.agree⟩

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

/-- Theorem B for one diagram. We take all pairs of seeds at once. -/
theorem compact_of_separation [CompactSpace A] [CompactSpace B]
    (pos : EventualCharacters) (rigid : Rigid G)
    (ha : SeparatingSeeds (i.comp T.t)) (hb : SeparatingSeeds (j.comp T.t)) :
    CompactAmalgam i j := by
  let I := Seed (i.comp T.t) × Seed (j.comp T.t)
  let D (r : I) := Classical.choice (matching T i j pos rigid r.1 r.2)
  let K := ∀ r : I, U (D r).d
  let π : A →ₜ* K := assemble (d := fun r => (D r).d) fun r => (D r).left
  let τ : B →ₜ* K := assemble (d := fun r => (D r).d) fun r => (D r).right
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    π, τ, (map_continuous π).isClosedEmbedding ?_, (map_continuous τ).isClosedEmbedding ?_, ?_⟩
  · intro x y e
    obtain ⟨R,h⟩ := ha x y
    obtain ⟨S,_⟩ := hb 1 1
    exact h ((D (R,S)).detectLeft x y (congrFun e (R,S)))
  · intro x y e
    obtain ⟨R,_⟩ := ha 1 1
    obtain ⟨S,h⟩ := hb x y
    exact h ((D (R,S)).detectRight x y (congrFun e (R,S)))
  · exact fun g => funext fun r => (D r).agree g

end Bergman
