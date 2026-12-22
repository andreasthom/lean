# Bergman’s amalgamation problem over the circle

Andreas Thom · [arXiv:2609.27820v2](https://arxiv.org/abs/2609.27820v2) · Lean and Mathlib v4.37.0 · Apache-2.0

**Propositions C and A and Theorem B, conditional on one external literature result.**
The certificate assumes the Grassmannian case of D. W. Catlin and J. P. D’Angelo, [*An isometric imbedding theorem for holomorphic bundles*](https://doi.org/10.4310/MRL.1999.v6.n1.a4), Math. Res. Lett. 6 (1999), Theorem 1, p. 44. Its proof lies outside the scope of this project. Lean checks the hypotheses for the kernels used in the paper and proves the deductions from this result.

For a product q of factors 1 + X^k with natural exponents including 1, Proposition C gives eventual Schur positivity and polynomial unitary characters. Proposition A constructs faithful representations of two compact Lie groups into a common unitary group agreeing on a specified copy of the circle, SU(2) or SO(3). Theorem B gives compact amalgamation for arbitrary compact Hausdorff groups over these three bases. The images may also intersect outside the common base.

[Challenge.lean](Challenge.lean) is the independent Mathlib-only statement for Palomar. [Solution.lean](Solution.lean) proves `Bergman.conditional_amalgamation` by applying [the paper certificate](Bergman.lean). The only `sorry` is the comparison target in the Challenge. The solution contains no proof placeholders or custom axioms.

Andreas Thom is the author of the paper and responsible maintainer. Substantial AI assistance was used to develop this formalization. See [formalization.yaml](formalization.yaml) for sources, scope and review status.

## Proof correspondence

| Paper | Lean proof |
| --- | --- |
| §2.2, matrix estimate | [Schatten Hölder](Bergman/Schatten.lean) on the alternating word and [the total exterior representation](Bergman/Exterior.lean) give [the graph estimate and its extension by density](Bergman/FrameBounds.lean). |
| §2.2, global kernels | [Frame changes and normalization](Bergman/Frames.lean), [Cauchy–Binet and conjugate symmetry](Bergman/Minors.lean) and [the Plücker coordinate form](Bergman/Forms.lean) give the algebraic and diagonal conditions. The pencil uses the equivalent factors det(Q − rP) with rᵏ = −1. |
| §2.2, curvature | [The logarithmic minimum](Bergman/Curvature.lean) uses weak Cauchy–Schwarz. The constant term cancels when comparing values with the minimum. The polarized logarithm is harmonic on each complex line. The code uses the real Laplacian, four times the Levi form on the line. |
| §2.3, Plücker kernel | [Embedding](Bergman/Embedding.lean) converts proportional Plücker vectors into equality of row spans and then a change of frame. [Pullback](Bergman/Pullback.lean) calculates the real Laplacian of log ‖P‖² for the moving Plücker vector P. With TauCeti’s normalization it equals 4π times the Fubini–Study form on P′. A nonzero horizontal tangent gives a strictly positive value. |
| §2.3, strict positivity | [The product argument](Bergman/Kernel.lean) uses the weight-one factor for both strict inequalities. Catlin–D’Angelo supplies squares. Restricting them to unitary graphs gives positive type. |
| §2.3, Macdonald I §3 (3.2) | [Schur](Bergman/Schur.lean) assembles the integral Schur basis indexed by Young diagrams with at most m rows. Applying the basis map to the torus polynomial yields its signed integral coordinates. The alternant identity uses the exponents λ + δ. |
| §2.3, Fulton–Harris | [Models](Bergman/Models.lean) restricts the polynomial Weyl modules to U(m), chooses unitary bases and proves polynomiality of the resulting matrix entries. Distinctness follows by evaluation on the torus and Schur linear independence. Conjugacy transports the diagonal character formula to U(m). |
| §2.3, Folland §§3.3 and 5.3 | [Fourier](Bergman/Fourier.lean) identifies each signed coefficient with the normalized Haar inner product against its irreducible character. PaperLib’s positivity theorem for class functions uses the scalar Fourier operator (c/d)I and its positivity. Schur orthogonality then gives c ≥ 0 for each coefficient in the expansion. |
| Proposition C | [The proof](Bergman/PropositionC.lean) omits zero exponents, restores their integer factor, and constructs polynomial matrix entries of the direct sum. The Schur identity is multiplied by the Vandermonde determinant. There is no assumed expansion of the polynomial in question. |
| §3, Proposition 3.1 | [The doubled absolute weight list](Bergman/Faithful.lean) represents q_c. The [determinant twist](Bergman/Characters.lean) has dimension 4^(nmℓ). [The equality case of the spectral bound](Bergman/Bounds.lean) proves faithfulness. |
| §4, weight one in Lemma 4.1 | The paper cites Bröcker–tom Dieck III.4.5. The [direct proof](Bergman/Weights.lean) establishes the precise consequence used here. The trivial representation, duals and tensor products make the set of occurring weights a subgroup of ℤ. Peter–Weyl and circle decomposition give this subgroup trivial annihilator, so it contains 1. [The resulting theorem](Bergman/Construction.lean) applies to any compact Hausdorff group with an embedded circle. |
| §4, Lemma 4.1 and Proposition A | [The direct sum](Bergman/Setup.lean) adds weight one to a faithful representation. [The two applications of Proposition 3.1](Bergman/Construction.lean) exchange the weight lists. [Circle decomposition](Bergman/Decomposition.lean) and [matching multiplicities](Bergman/Circle.lean) give a single conjugation. |
| §4, Bergman §1 (2)–(3) | [Finite detection](Bergman/Linearity.lean) selects finitely many Peter–Weyl representations of each ambient group whose sum is faithful on the embedded circle. [Bergman’s reduction](Bergman/Reduction.lean) adds that sum to every point separator and applies the Lie case to the two unitary groups as in [Joswig–Kummer–Thom–Yun, §2](https://arxiv.org/abs/2304.08365). The product of these coordinate amalgams gives closed embeddings of both compact groups that agree on the circle. |
| §5, Theorem B | [Israel’s argument](Bergman/Construction.lean) uses the compact circle amalgam K. [Peter–Weyl](Bergman/PeterWeyl.lean) separates points of K. Conjugation in each coordinate gives agreement on SU(2) and SO(3). The Lie case uses the defining representation of U(D). |

## External literature hypothesis

The sole external input to `Bergman.paper_certificate` is the following proposition.

```lean
∀ m : ℕ, 0 < m → CatlinDAngelo.Grassmannian.eventualHermitianSquares m
```

[CatlinDAngelo/Grassmannian.lean](CatlinDAngelo/Grassmannian.lean) defines the statement and all of its mathematical data using only Mathlib. It specializes Theorem 2.1 to products of diagonal forms in Plücker coordinates on Gr(m, 2m). The conclusion asks for sums of Hermitian squares in the graph chart. The proposition is a theorem argument throughout the formalization. To check the independent module, run `lake build CatlinDAngelo`.

[The application](Bergman/Kernel.lean) verifies the hypotheses for the product kernel and restricts the resulting squares to the unitary group. [Proposition C](Bergman/PropositionC.lean) takes the statement for a single dimension, and [the certificate](Bergman.lean) takes it for all positive dimensions.

## Formalized references

The declarations used by the proof are listed in [Audit.lean](Audit.lean).

* [TauCeti v4.37.0](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) provides the Plücker and Fubini–Study results, Schur polynomials, Weyl modules, restriction to the unitary group, character orthogonality and the [Lie group structure on unitary groups](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Geometry/Manifold/Instances/Unitary.lean).
* [PaperLib from Google DeepMind](https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/RepresentationTheory/Compact/BochnerGodement/Pontryagin.lean) provides the central Fourier theorem `TauCeti.isPositiveType_iff_characterFourierCoeff_of_isClassFunction` and its scalar formula.
* The [Lake manifest](lake-manifest.json) pins both revisions. Lean and Mathlib v4.37.0 match the versions pinned by both libraries.

## Verification

With Elan installed, run the following in this folder. The first command retrieves the Mathlib cache for a fresh checkout.

```sh
lake exe cache get
./verify.sh
```

[Audit.lean](Audit.lean) traces the proof of Theorem B alone, checks 106 required dependencies and rules out dependence on the Lie proof for SU(2) and SO(3). It also checks 110 declarations for axioms outside `propext`, `Classical.choice` and `Quot.sound`. The Catlin–D’Angelo hypothesis appears as a theorem argument and therefore does not appear in the axiom lists. [Verification.txt](Verification.txt) records the local run.

The optional single-file certificate generated by [scripts/bundle.py](scripts/bundle.py) contains all local proofs and the audit. It requires the same Mathlib, TauCeti and PaperLib dependencies. To regenerate and check it in the project, run

```sh
python3 scripts/bundle.py
lake env lean --trust=0 -DwarningAsError=true Bergman2609_27820.lean
```

[Vendor](Vendor/BanachProbability) contains nine files adapted from [lean4-banach-probability](https://github.com/vltanh/lean4-banach-probability/tree/99a20ee58aba461c66f253ea2a3f56765106b03d) under [Apache-2.0](Vendor/LICENSE). Horn uses explicit simplification of `Function.swap`. Space and Complex use `FiniteDimensional.completeSpace`. The bundler merges imports and sections and renames a private lemma in Horn.
