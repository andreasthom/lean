/-
Copyright (c) 2026 Andreas Thom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Thom
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Nilpotent

/-! # On the length of the shortest non-trivial element in the derived and the lower central series

Abdelrhman Elkasapy and Andreas Thom, arXiv:1311.0138v1.
The growth bounds, normal-subgroup inequality and nilpotent quotient estimate
are unconditional. Only the separate lower comparison and the almost-law
statement take external hypotheses.
-/

@[expose] public section
noncomputable section

open FreeGroup Subgroup Real Filter
open scoped commutatorElement Matrix.Norms.L2Operator Topology

namespace ShortestWords

/-- The free group on two generators, with reduced word length FreeGroup.norm. -/
abbrev F := FreeGroup (Fin 2)

/-- The paper numbers its lower central series starting with the whole group at 1. -/
def lower (n : ℕ) : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries (n-1)

/-- Minimum reduced length of a nonidentity member, zero for the trivial subgroup. -/
def girth (H : Subgroup F) : ℕ := sInf {k | ∃ w ∈ H, w ≠ (1 : F) ∧ norm w = k}

/-- Girth of the nth lower central subgroup for positive n. -/
def alpha (n : ℕ) := girth (lower n)

/-- Girth after n derived steps, starting at n = 0. -/
def beta (n : ℕ) := girth (Subgroup.derivedSeries F n)

/-- Dominant root of the length recursion. -/
def mu : ℝ := (3 + √17) / 2

/-- Dominant root of the depth recursion. -/
def rho : ℝ := 1 + √2

/-- The upper exponent in Theorem 2.2(i). -/
def nu := log mu / log rho

/-- The reciprocal exponent in both applications. -/
def delta := log rho / log mu

/-- Logarithmic slope for the lower central series, used for n ≥ 2. -/
def alphaRatio (n : ℕ) := log (alpha n) / log n

/-- Base-two logarithmic slope for the derived series, used for n ≥ 1. -/
def betaRatio (n : ℕ) := logb 2 (beta n) / n

/-- Infimum over the indices for which the denominator is positive. -/
def alphaRate := sInf (alphaRatio '' Set.Ici 2)

/-- Infimum over all positive indices. -/
def betaRate := sInf (betaRatio '' Set.Ici 1)

/-- Malestein–Putman, Theorem 1.2 for the free group of rank two. -/
def LinearDepthBound : Prop := ∀ n : ℕ, 0 < n → n ≤ alpha n

/-- A finite nilpotent target of size at most m distinguishes w from the identity. -/
def Detects (m : ℕ) (w : F) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
    Nat.card G ≤ m ∧ ∃ f : F →* G, f w ≠ 1

/-- A positive size bound valid for the nonidentity elements in the radius-n ball. -/
def UniformBound (n m : ℕ) : Prop :=
  0 < m ∧ ∀ w : F, w ≠ 1 → norm w ≤ n → Detects m w

/-- Least uniform bound, including the convention of value one at zero. -/
def residual (n : ℕ) := sInf {m | UniformBound n m}

/-- The complex special unitary group of degree k. -/
abbrev SU (k : ℕ) := Matrix.specialUnitaryGroup (Fin k) ℂ

/-- Distance from the identity in the Euclidean operator norm. -/
def deviation {k : ℕ} (a : SU k) : ℝ := ‖a.val - 1‖

/-- Thom, Convergent sequences in discrete groups, Corollary 3.3 restricted to SU(k) at ε = 1/3. -/
def SmallWord (k : ℕ) := ∃ w : F, w ≠ 1 ∧ ∀ f : F →* SU k, deviation (f w) ≤ 1 / 3

/-- Maximum over all assignments of the two generators, written as a supremum. -/
def amplitude (k : ℕ) (w : F) := sSup (Set.range fun f : F →* SU k => deviation (f w))

/-- Lemma 2.1, Theorem 2.2 and Corollary 4.2, with explicit uniform bounds. -/
theorem shortest_words :
    Tendsto alphaRatio atTop (𝓝 alphaRate) ∧ Tendsto betaRatio atTop (𝓝 betaRate) ∧
    alphaRate ≤ betaRate ∧ alphaRate ≤ nu ∧
    logb 2 3 ≤ betaRate ∧ betaRate ≤ logb 2 mu ∧
    (∀ n : ℕ, 0 < n → (alpha n : ℝ) ≤ 2 * (6 * (n:ℝ))^nu) ∧
    (∀ n : ℕ, 3^n ≤ beta n ∧ (beta n : ℝ) ≤ 2 * mu^n) ∧
    (∀ n : ℕ, logb 2 3 * n ≤ logb 2 (beta n) ∧ logb 2 (beta n) ≤ logb 2 mu * n + 1) := by sorry

/-- The additional lower comparison in §2 from Malestein–Putman, Theorem 1.2. -/
theorem rate_lower (h : LinearDepthBound) : 1 ≤ alphaRate := by sorry

/-- Theorem 5.1. We can take the output prefactor to be one. -/
theorem nilpotent_growth :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, exp ((n:ℝ)^delta) ≤ (residual (c*n) : ℝ) := by sorry

/-- Theorem 5.2, with uniform convergence and the power estimate for every term. -/
theorem almost_law (k : ℕ) (h : SmallWord k) :
    ∃ (w : ℕ → F) (c : ℝ), 0 < c ∧ (∀ n, w n ≠ 1) ∧
      Tendsto (fun n => amplitude k (w n)) atTop (𝓝 0) ∧
      ∀ n, amplitude k (w n) ≤ exp (-(c * (norm (w n) : ℝ)^delta)) := by sorry

/-- Theorem 4.1 for all normal subgroups of the rank-two free group. -/
theorem normal_girth (H : Subgroup F) [H.Normal] : 3 * girth H ≤ girth ⁅H,H⁆ := by sorry

/-- The minimum defining the residual growth function really detects every
nonidentity word in the prescribed ball. -/
theorem residual_attained (n : ℕ) : UniformBound n (residual n) := by sorry

/-- The error used in Theorem 5.2 is a maximum over all assignments. -/
theorem maximum_error (k : ℕ) (w : F) :
    (∃ f : F →* SU k, amplitude k w = deviation (f w)) ∧
    ∀ f : F →* SU k, deviation (f w) ≤ amplitude k w := by sorry

end ShortestWords
