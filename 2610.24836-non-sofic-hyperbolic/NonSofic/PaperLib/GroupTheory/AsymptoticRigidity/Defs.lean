/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/AsymptoticRigidity/Defs.lean
Selected declarations and reduced imports.
-/
module
public import Mathlib
public import NonSofic.PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
@[expose] public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology

namespace Group

/-! ### Finite Symmetric Generating Sets Containing the Identity -/

section IsFiniteSymmGenSetBasic
variable {G : Type*} [Group G]

/-- A subset $S \subseteq G$ is a finite symmetric generating set containing $1$ if $S$ is finite,
$1 \in S$, $S^{-1} = S$, and $\langle S \rangle = G$. -/
def IsFiniteSymmGenSet (S : Set G) : Prop :=
  S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤

/-- Unfolding identity for `Group.IsFiniteSymmGenSet`. -/
theorem isFiniteSymmGenSet_def (S : Set G) :
    IsFiniteSymmGenSet S = (S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤) := rfl

/-- Characterization of `Group.IsFiniteSymmGenSet`. -/
@[simp, grind =] theorem isFiniteSymmGenSet_iff {S : Set G} :
    IsFiniteSymmGenSet S ↔ S.Finite ∧ (1 : G) ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ := Iff.rfl

/-- A finite symmetric generating set is finite. -/
theorem IsFiniteSymmGenSet.finite {S : Set G} (hS : IsFiniteSymmGenSet S) : S.Finite := hS.1

/-- A finite symmetric generating set contains $1$. -/
theorem IsFiniteSymmGenSet.one_mem {S : Set G} (hS : IsFiniteSymmGenSet S) : (1 : G) ∈ S := hS.2.1

/-- A finite symmetric generating set satisfies $S^{-1} = S$. -/
theorem IsFiniteSymmGenSet.inv_eq_self {S : Set G} (hS : IsFiniteSymmGenSet S) : S⁻¹ = S := hS.2.2.1

/-- A finite symmetric generating set satisfies $\langle S \rangle = \top$. -/
theorem IsFiniteSymmGenSet.closure_eq_top {S : Set G} (hS : IsFiniteSymmGenSet S) :
    Subgroup.closure S = ⊤ := hS.2.2.2

private lemma symmUnit_eq_of_one_mem_of_inv_eq {S : Set G} (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) :
    symmUnit S = S := by
  rw [symmUnit_def, hinv, Set.union_self, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h1)]

/-- Every `Group.IsFiniteSymmGenSet` generates $G$ as a monoid (`Submonoid.closure S = ⊤`). -/
theorem IsFiniteSymmGenSet.submonoid_closure_eq_top {S : Set G} (hS : IsFiniteSymmGenSet S) :
    Submonoid.closure S = ⊤ := by
  have htop : (Subgroup.closure S).toSubmonoid = ⊤ := by rw [hS.closure_eq_top]; rfl
  rwa [Subgroup.closure_toSubmonoid, hS.inv_eq_self, Set.union_self] at htop

/-- Every group admitting a finite symmetric generating set is finitely generated (`Group.FG`). -/
theorem IsFiniteSymmGenSet.fg {S : Set G} (hS : IsFiniteSymmGenSet S) : Group.FG G := by
  classical
  exact Group.fg_iff'.mpr ⟨hS.finite.toFinset.card, hS.finite.toFinset, rfl,
    by simpa using hS.closure_eq_top⟩

/-- For finite $A \subseteq G$ with $\langle A \rangle = \top$, `symmUnit A` satisfies
`IsFiniteSymmGenSet`. -/
theorem isFiniteSymmGenSet_symmUnit {A : Set G} (hfin : A.Finite) (hcl : Subgroup.closure A = ⊤) :
    IsFiniteSymmGenSet (symmUnit A) :=
  ⟨by rw [symmUnit_def]; exact (hfin.union hfin.inv).union (Set.finite_singleton 1),
    one_mem_symmUnit A, inv_symmUnit A, by rw [closure_symmUnit_eq_closure, hcl]⟩
end IsFiniteSymmGenSetBasic

/-- Every finitely generated group admits a finite symmetric generating set containing $1$. -/
theorem exists_isFiniteSymmGenSet (G : Type*) [Group G] [hFG : Group.FG G] :
    ∃ S : Set G, IsFiniteSymmGenSet S := by
  obtain ⟨_, S₀, -, hS₀⟩ := Group.fg_iff'.mp hFG
  exact ⟨symmUnit (S₀ : Set G), isFiniteSymmGenSet_symmUnit S₀.finite_toSet hS₀⟩

/-! ### Cayley Balls, Cayley Volume Growth, and Word Metrics -/

section CayleyBallsAndMetrics
variable {G : Type*} [Group G]

/-- Closed Cayley ball $B_S(n) = S^n \subseteq G$ of radius $n \in \mathbb{N}$. -/
def cayleyBall (S : Set G) (n : ℕ) : Set G := S ^ n

/-- Unfolding identity for `Group.cayleyBall`. -/
theorem cayleyBall_def (S : Set G) (n : ℕ) : cayleyBall S n = S ^ n := rfl

/-- The radius-$0$ Cayley ball is `{1}`. -/
@[simp, grind =] theorem cayleyBall_zero (S : Set G) : cayleyBall S 0 = {1} := pow_zero S

/-- The radius-$1$ Cayley ball is `S`. -/
@[simp, grind =] theorem cayleyBall_one (S : Set G) : cayleyBall S 1 = S := pow_one S

/-- Step identity $B_S(n + 1) = B_S(n) \cdot S$. -/
theorem cayleyBall_succ (S : Set G) (n : ℕ) : cayleyBall S (n + 1) = cayleyBall S n * S :=
  pow_succ S n

/-- Multiplicativity $B_S(m + n) = B_S(m) \cdot B_S(n)$ of Cayley balls. -/
theorem cayleyBall_add (S : Set G) (m n : ℕ) :
    cayleyBall S (m + n) = cayleyBall S m * cayleyBall S n := pow_add S m n

/-- If $1 \in S$, then $1 \in B_S(n)$ for every $n \in \mathbb{N}$. -/
theorem one_mem_cayleyBall {S : Set G} (h1 : (1 : G) ∈ S) (n : ℕ) : (1 : G) ∈ cayleyBall S n :=
  Set.one_mem_pow h1

/-- Monotonicity of Cayley balls in the radius when $1 \in S$. -/
theorem cayleyBall_mono {S : Set G} (h1 : (1 : G) ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    cayleyBall S m ⊆ cayleyBall S n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro g hg; rw [cayleyBall_add]; exact ⟨g, hg, 1, one_mem_cayleyBall h1 k, mul_one g⟩

/-- Every Cayley ball $B_S(n)$ of a finite subset $S \subseteq G$ is finite. -/
theorem finite_cayleyBall {S : Set G} (hfin : S.Finite) (n : ℕ) : (cayleyBall S n).Finite := by
  induction n with
  | zero => rw [cayleyBall_zero]; exact Set.finite_singleton 1
  | succ n ih => rw [cayleyBall_succ]; exact ih.mul hfin

/-- Cayley word length $\ell_S(g) = \inf\{n \in \mathbb{N} : g \in B_S(n)\}$. -/
noncomputable def cayleyWordLength (S : Set G) (g : G) : ℕ := sInf {n : ℕ | g ∈ cayleyBall S n}

/-- Unfolding identity for `Group.cayleyWordLength`. -/
theorem cayleyWordLength_def (S : Set G) (g : G) :
    cayleyWordLength S g = sInf {n : ℕ | g ∈ cayleyBall S n} := rfl

/-- `Group.cayleyWordLength` agrees unconditionally with `Monoid.setWordLength`. -/
theorem cayleyWordLength_eq_setWordLength (S : Set G) (g : G) :
    cayleyWordLength S g = Monoid.setWordLength S g := by
  rw [cayleyWordLength_def, Monoid.setWordLength_def]; congr 1; ext n
  simpa only [Set.mem_ofPred_eq, cayleyBall_def] using Monoid.mem_pow_iff_exists_isWordOver

/-- When $1 \in S$ and $S^{-1} = S$, `cayleyWordLength S` coincides with `wordLength S`. -/
theorem cayleyWordLength_eq_wordLength {S : Set G} (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) (g : G) :
    cayleyWordLength S g = wordLength S g := by
  rw [wordLength_def, symmUnit_eq_of_one_mem_of_inv_eq h1 hinv, cayleyWordLength_eq_setWordLength]

/-- The identity element has Cayley word length `0`. -/
@[simp, grind =] theorem cayleyWordLength_one (S : Set G) : cayleyWordLength S (1 : G) = 0 := by
  rw [cayleyWordLength_eq_setWordLength, Monoid.setWordLength_one]

/-- If $g \in B_S(n)$, then $\ell_S(g) \le n$. -/
theorem cayleyWordLength_le_of_mem {S : Set G} {g : G} {n : ℕ} (hg : g ∈ cayleyBall S n) :
    cayleyWordLength S g ≤ n := Nat.sInf_le hg

/-- Every $g \in G$ lies in some Cayley ball $B_S(n)$ when `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.exists_mem_cayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) :
    ∃ n : ℕ, g ∈ cayleyBall S n := by
  obtain ⟨w, hw⟩ := Monoid.mem_closure_iff_exists_isWordOver.mp
    (hS.submonoid_closure_eq_top ▸ Submonoid.mem_top g)
  exact ⟨w.length,
    cayleyBall_def S w.length ▸ Monoid.mem_pow_iff_exists_isWordOver.mpr ⟨w, hw, rfl⟩⟩

/-- Every $g \in G$ belongs to $B_S(\ell_S(g))$ when `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.mem_cayleyBall_cayleyWordLength {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : G) : g ∈ cayleyBall S (cayleyWordLength S g) := by
  obtain ⟨n, hn⟩ := hS.exists_mem_cayleyBall g
  exact Nat.sInf_mem (s := {k : ℕ | g ∈ cayleyBall S k}) ⟨n, hn⟩

/-- For `IsFiniteSymmGenSet S`, $\ell_S(g) \le n \iff g \in B_S(n)$. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_le_iff {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : G} {n : ℕ} : cayleyWordLength S g ≤ n ↔ g ∈ cayleyBall S n :=
  ⟨fun h ↦ cayleyBall_mono hS.one_mem h (hS.mem_cayleyBall_cayleyWordLength g),
    cayleyWordLength_le_of_mem⟩

/-- Closed-ball characterization $B_S(n) = \{g \in G : \ell_S(g) \le n\}$ for
`IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyBall_eq_setOf_cayleyWordLength_le {S : Set G}
    (hS : IsFiniteSymmGenSet S) (n : ℕ) :
    cayleyBall S n = {g : G | cayleyWordLength S g ≤ n} :=
  Set.ext fun _ ↦ hS.cayleyWordLength_le_iff.symm

/-- For `IsFiniteSymmGenSet S`, $\ell_S(g) = 0 \iff g = 1$. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : G) : cayleyWordLength S g = 0 ↔ g = 1 := by
  rw [← Nat.le_zero, hS.cayleyWordLength_le_iff, cayleyBall_zero, Set.mem_singleton_iff]

/-- Inversion symmetry $\ell_S(g^{-1}) = \ell_S(g)$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_inv {S : Set G} (hS : IsFiniteSymmGenSet S) (g : G) :
    cayleyWordLength S g⁻¹ = cayleyWordLength S g := by
  rw [cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self,
    cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self, wordLength_inv]

/-- Subadditivity $\ell_S(g h) \le \ell_S(g) + \ell_S(h)$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordLength_mul_le {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g h : G) : cayleyWordLength S (g * h) ≤ cayleyWordLength S g + cayleyWordLength S h := by
  rw [hS.cayleyWordLength_le_iff, cayleyBall_add]
  exact ⟨g, hS.mem_cayleyBall_cayleyWordLength g, h, hS.mem_cayleyBall_cayleyWordLength h, rfl⟩

/-- Left-invariant word distance $d_S(g, h) = \ell_S(g^{-1} h)$ on $G$ over $S \subseteq G$. -/
noncomputable def cayleyWordDist (S : Set G) (g h : G) : ℕ := cayleyWordLength S (g⁻¹ * h)

/-- Unfolding identity for `Group.cayleyWordDist`. -/
theorem cayleyWordDist_def (S : Set G) (g h : G) :
    cayleyWordDist S g h = cayleyWordLength S (g⁻¹ * h) := rfl

/-- The Cayley word distance from an element to itself is `0`. -/
@[simp, grind =] theorem cayleyWordDist_self (S : Set G) (g : G) : cayleyWordDist S g g = 0 := by
  rw [cayleyWordDist_def, inv_mul_cancel, cayleyWordLength_one]

/-- The Cayley word distance from `1` to `g` equals the Cayley word length of `g`. -/
@[simp, grind =] theorem cayleyWordDist_one_left (S : Set G) (g : G) :
    cayleyWordDist S 1 g = cayleyWordLength S g := by rw [cayleyWordDist_def, inv_one, one_mul]

/-- Left-translation invariance $d_S(a g, a h) = d_S(g, h)$ of `Group.cayleyWordDist`. -/
theorem cayleyWordDist_mul_left (S : Set G) (a g h : G) :
    cayleyWordDist S (a * g) (a * h) = cayleyWordDist S g h := by
  rw [cayleyWordDist_def, cayleyWordDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Symmetry $d_S(g, h) = d_S(h, g)$ of `Group.cayleyWordDist` for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordDist_comm {S : Set G} (hS : IsFiniteSymmGenSet S) (g h : G) :
    cayleyWordDist S g h = cayleyWordDist S h g := by
  rw [cayleyWordDist_def, ← hS.cayleyWordLength_inv (g⁻¹ * h), mul_inv_rev, inv_inv,
    cayleyWordDist_def]

/-- Nondegeneracy $d_S(g, h) = 0 \iff g = h$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordDist_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g h : G) : cayleyWordDist S g h = 0 ↔ g = h := by
  rw [cayleyWordDist_def, hS.cayleyWordLength_eq_zero_iff, inv_mul_eq_one]

/-- Triangle inequality $d_S(g, k) \le d_S(g, h) + d_S(h, k)$ for `IsFiniteSymmGenSet S`. -/
theorem IsFiniteSymmGenSet.cayleyWordDist_triangle {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g h k : G) : cayleyWordDist S g k ≤ cayleyWordDist S g h + cayleyWordDist S h k := by
  have heq : g⁻¹ * k = (g⁻¹ * h) * (h⁻¹ * k) := by group
  rw [cayleyWordDist_def, cayleyWordDist_def, cayleyWordDist_def, heq]
  exact hS.cayleyWordLength_mul_le (g⁻¹ * h) (h⁻¹ * k)

/-- Left-invariant word `MetricSpace` on $G$ induced by `IsFiniteSymmGenSet S`. -/
@[instance_reducible]
noncomputable def IsFiniteSymmGenSet.wordMetricSpace {S : Set G} (hS : IsFiniteSymmGenSet S) :
    MetricSpace G where
  dist g h := (cayleyWordDist S g h : ℝ)
  dist_self g := by simp
  dist_comm g h := by exact_mod_cast hS.cayleyWordDist_comm g h
  dist_triangle g h k := by exact_mod_cast hS.cayleyWordDist_triangle g h k
  eq_of_dist_eq_zero h := (hS.cayleyWordDist_eq_zero_iff _ _).mp (Nat.cast_eq_zero.mp h)

/-- Distance in `IsFiniteSymmGenSet.wordMetricSpace` equals `(cayleyWordDist S g h : ℝ)`. -/
theorem IsFiniteSymmGenSet.wordMetricSpace_dist {S : Set G} (hS : IsFiniteSymmGenSet S) (g h : G) :
    @dist G hS.wordMetricSpace.toDist g h = (cayleyWordDist S g h : ℝ) := rfl
end CayleyBallsAndMetrics
end Group
