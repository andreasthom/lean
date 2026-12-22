# Bergman's amalgamation problem over the circle

Andreas Thom · [arXiv:2609.27820v2](https://arxiv.org/abs/2609.27820v2) · Lean and Mathlib v4.37.0

[Solution.lean](Solution.lean) proves Propositions C and A and Theorem B assuming the
[Grassmannian case](Grassmannian/HermitianSquares.lean) of
[Catlin–D’Angelo, Theorem 1 (1999), p. 44](https://doi.org/10.4310/MRL.1999.v6.n1.a4).
[Challenge.lean](Challenge.lean) states the comparison target and contains the only `sorry`.

| Paper | Lean |
| --- | --- |
| Proposition C | [Schur positivity and polynomial characters](Bergman/PropositionC.lean) |
| Proposition 3.1 | [Faithful characters from circle weights](Bergman/Faithful.lean) |
| Lemma 4.1 | [Direct weight-one argument](Bergman/Weights.lean) using Peter–Weyl |
| Proposition A | [Unitary amalgamation for compact Lie groups](Bergman/Construction.lean) |
| Theorem B | [Bergman's reduction](Bergman/Reduction.lean) and [amalgamation over the circle, SU(2) and SO(3)](Bergman/Construction.lean) |

## Verification

```sh
lake exe cache get
./verify.sh
```

[Audit](Audit.lean) · [Verification log](Verification.txt) · [Single-file generator](scripts/bundle.py) · [AI disclosure](formalization.yaml)

The proof imports geometry and representation theory from the Tau Ceti contributors
([Fubini–Study positivity](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/InnerProductSpace/FubiniStudy.lean#L144), Apache-2.0).
For [Fourier positivity](https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/RepresentationTheory/Compact/BochnerGodement/Pontryagin.lean#L131)
it imports [eight unmodified PaperLib modules](Vendor/PaperLib) by the Formal Papers Authors
([Apache-2.0](Vendor/PaperLib/LICENSE)). See [Audit.lean](Audit.lean) for the declarations.
The [Schatten estimates](Vendor/BanachProbability) adapt
[BanachProbability](https://github.com/vltanh/lean4-banach-probability/tree/99a20ee58aba461c66f253ea2a3f56765106b03d)
under [Apache-2.0](Vendor/LICENSE). Horn simplifies `Function.swap` explicitly. Space and Complex use `FiniteDimensional.completeSpace`.
