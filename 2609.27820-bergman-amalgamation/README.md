# Bergman's amalgamation problem over the circle

This is a **conditional Lean 4 certificate** for Andreas Thom's
[Bergman's amalgamation problem over the circle](https://arxiv.org/abs/2609.27820v2).
The [Palomar statement](Challenge.lean) and [solution](Solution.lean) are
both named `Bergman.conditional_amalgamation`. The paper proves the
unconditional results. This repository checks the deduction from a
specialized analytic hypothesis.

A difficulty in constructing a compact amalgam is to make two faithful
representations agree on the specified subgroup. For the circle this
amounts to matching integer weights with multiplicities. A symmetric
product of binomials suggests a common character, but its realization by
genuine representations needs proof. The argument here derives that step
from positivity of a family of kernels. It also recovers the cases of
SU(2) and SO(3) by conjugacy into embedded circles.

The main result [`Bergman.paper_certificate`](Bergman/Linearity.lean) covers
Proposition A and Theorem B for the circle, SU(2) and SO(3). It has **one
remaining mathematical input**, quantified over positive ranks.

```lean
(cd : ∀ m : ℕ, 0 < m → Bergman.CatlinDAngelo m)
```

For compact Hausdorff Lie groups the conclusion gives injective continuous
homomorphisms into a common finite-dimensional unitary group. For general
compact Hausdorff groups the target is compact Hausdorff and the maps are
closed embeddings. In both cases the two maps agree on the specified common
subgroup. See [the definitions of the two conclusions](Bergman/Amalgamation.lean).
The intersection of the images may be larger than that subgroup.

## What remains open in the certificate

[`CatlinDAngelo m`](Bergman/Kernel.lean) is a specialization in frame
coordinates. For a finite list of nonnegative exponents, let K be the
corresponding product of frame kernels. The implication takes three premises.

1. The diagonal is strictly positive on full frames.
2. Strict Cauchy–Schwarz holds for full frames spanning distinct planes.
3. For each normalized frame V and nonzero horizontal direction W with
   WV* = 0, there is a real c > 0 such that for every complex t,
   (1 + c|t|²)|K(V,V+tW)|² ≤ Re K(V,V) Re K(V+tW,V+tW).

Its conclusion says that every sufficiently high power of K on the graph
chart is a finite sum of Hermitian squares. Lean proves all three premises
when the list contains 1. The passage from these estimates to complex
curvature, the use of holomorphic sections on the Grassmannian and the
Catlin–D'Angelo theorem itself remain external. The formal implication
asks only for functions on the graph chart in the sum of squares.

**Proposition C has two separate outputs.**
[`propositionC_realizable`](Bergman/Cancel.lean) uses just the analytic
input at rank m to produce a continuous finite-dimensional unitary
representation with the specified trace for every sufficiently large power.
This suffices for both amalgamation results. The certificate does not prove
polynomiality of that representation as an algebraic map.

The explicit Schur coefficient assertion [`propositionC`](Bergman/Schur.lean)
also needs `Expansion` for sufficiently large powers of the given polynomial.
It supplies a signed integral alternant expansion and a compatible character
expansion with independent matrix coefficients. Lean proves nonnegativity
by finite interpolation. The Schur identity is expressed after multiplying
by the Vandermonde determinant. **The amalgamation proof has no
`Expansion` hypothesis.**

## Proof overview

| Step | Construction checked in Lean |
| --- | --- |
| [Schatten Hölder](Bergman/Schatten.lean) | Apply complex Schatten Hölder iteratively to the alternating word and identify the even moments. This gives the squared trace bound for (AB*)ᵏ for every k ≥ 1. |
| [Exterior powers](Bergman/Exterior.lean) | Use Mathlib's ordered wedge basis, identify the matrix entries as minors and sum the traces using characteristic polynomial coefficients. The resulting multiplicative map preserves adjoints and has trace det(I + A). |
| [Circle decomposition](Bergman/Decomposition.lean) | Fourier coefficients of each orbit give integer weight vectors. Fourier uniqueness on scalar coefficients gives spanning, followed by an orthonormal weight basis. |
| [Frame estimates](Bergman/FrameBounds.lean) and [quadratic separation](Bergman/Quadratic.lean) | Extend the chart inequality to every frame by perturbation. Use the Plücker factor and a positive eigenvalue of WW* for the strict and quadratic estimates. |
| [Virtual characters](Bergman/Virtual.lean) and [cancellation](Bergman/Cancel.lean) | Express symmetric polynomials over the integers using exterior powers. Positivity, [Haar averaging](Bergman/Average.lean) and partial isometries allow cancellation of the negative representation by induction on its rank. |
| [Restriction](Bergman/Weights.lean) and [matching](Bergman/Characters.lean) | Tensor products and duals make the occurring weights a subgroup of the integers. Point separation forces weight one. A determinant twist gives faithful representations with a common restricted character. |
| [Rank one](Bergman/Axes.lean) and [character rigidity](Bergman/Rigidity.lean) | Construct circles meeting every conjugacy class of SU(2) and SO(3). Equal characters give unitary equivalence by averaging and polar decomposition. |
| [Peter–Weyl point separation](Bergman/PeterWeyl.lean) | Separate points by translations in Haar L². A compact averaged operator and its eigenspaces give finite-dimensional separating representations. |
| [Compact Lie linearity](Bergman/Linearity.lean) | In a chart at the identity, squaring has derivative twice the identity. Finitely many separating representations put the common kernel in a neighborhood of strict radial growth. Compactness then forces the kernel to be trivial. |

[`Bergman.certificate`](Bergman/Reduction.lean) also gives the finite-dimensional
result for any compact groups admitting faithful finite-dimensional unitary
representations. `certificate_of_characters` isolates the deduction from the
eventual character statement. The compact case takes a product over all
pairs of separating representations.

## Authorship and scope

Andreas Thom is the author of the paper and the responsible maintainer of
this formalization. He commissioned and directed the formalization, including
the choice of assumptions to eliminate. OpenAI Codex wrote and tested the
Lean proofs and prepared the submission. No independent review of the
formal statements or claim of novelty is made. The repository is licensed
under [Apache-2.0](../LICENSE). See [formalization.yaml](formalization.yaml)
for the source relationships, AI involvement and limitations.

## Reproduce the checks

Both Lean and Mathlib are pinned to **v4.37.1**. The [Lake manifest](lake-manifest.json)
pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
With Elan on the path, run the following in the project directory.

```sh
lake exe cache get
./verify.sh
```

The first command obtains compiled dependencies. The script builds the
modules and runs `lake env lean --trust=0 -DwarningAsError=true Audit.lean`.
[Audit.lean](Audit.lean) prints the main statements and checks the transitive
axiom dependencies of 52 declarations. It rejects every axiom outside
`propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`.
An explicit argument such as `cd` remains part of the theorem type and
is outside this axiom check. [Verification.txt](Verification.txt) records
the clean certificate build, the single-file check and the local check
of the registry theorem. [CheckSolution.lean](CheckSolution.lean) checks
the axiom dependencies of the comparison target itself.

`Challenge.lean` imports only Mathlib. Its single `sorry` marks the target
for Comparator and produces the expected warning when the script builds
the Challenge separately. The proof in `Solution.lean` imports the full
development and has no proof holes. The [preflight workflow](../.github/workflows/bergman-amalgamation.yml)
runs the Palomar pipeline on the commit selected by GitHub Actions.
Local Lean checks alone do not constitute Palomar registration.

To regenerate and check the single file, which imports only Mathlib and Lean,
run these commands in the same project.

```sh
python3 scripts/bundle.py
lake env lean --trust=0 -DwarningAsError=true BergmanCertificate.lean
```

## Source of Schatten Hölder

[Vendor/BanachProbability](Vendor/BanachProbability) contains the nine Lean
files needed from [lean4-banach-probability](https://github.com/vltanh/lean4-banach-probability/tree/99a20ee58aba461c66f253ea2a3f56765106b03d)
at revision `99a20ee58aba461c66f253ea2a3f56765106b03d`, under the
[included Apache 2.0 license](Vendor/LICENSE). The upstream checkout targets
Lean v4.36.0-rc2. For v4.37.1, Horn uses explicit simplification of
`Function.swap`, and Space and Complex use `FiniteDimensional.completeSpace`.
The [bundler](scripts/bundle.py) merges imports and sections, renames one
private lemma to avoid a collision, and includes the license. The separate
upstream checkout is unnecessary to build this project.
