# Palindromic words in simple groups

Elisabeth Fink and Andreas Thom · [International Journal of Algebra and Computation 25 (2015), no. 3, 439–444](https://doi.org/10.1142/S0218196715500046)

The formalization follows [arXiv:1408.1821v2](https://arxiv.org/abs/1408.1821v2).

[Solution.lean](Solution.lean) proves nine statements. [Challenge.lean](Challenge.lean) gives their independent Mathlib-only formulation. Each external input appears as a hypothesis of the result that needs it.

| Paper | Proof | External input |
| --- | --- | --- |
| §2 and Remark 1 | [Signed words](PalindromicWidth/Letters.lean), [appending a relation](PalindromicWidth/Basic.lean), [width as a supremum](PalindromicWidth/Length.lean) | None |
| Lemma 2, Proposition 3, Theorem 4 | [Reversals of relations and width one](PalindromicWidth/Basic.lean) | None |
| Corollary 5 | [Unbounded commutator width with palindromic width one](PalindromicWidth/CommutatorWidth.lean) | [Muranov, Theorem 5](https://arxiv.org/pdf/math/0608688#page=3), existence consequence |
| Corollary 6 | [Finite width from the finite-index condition](PalindromicWidth/Width.lean) | None |
| Theorem 7, first part | [Width above one](PalindromicWidth/OddOrder.lean) for some generating set | [Feit–Thompson, p. 775](https://msp.org/pjm/1963/13-3/pjm-v13-n3-p.pdf#page=3) |
| Theorem 7, second part and consequence | [Lower bound n/4](PalindromicWidth/Alternating.lean) and [no absolute bound](PalindromicWidth/Consequences.lean) | None |
| Theorem 8 | [Bounds by generating set size](PalindromicWidth/ClassCovering.lean) and [by the minimum of rank and size](PalindromicWidth/Consequences.lean) | [Liebeck–Shalev, Theorem 1.1](https://doi.org/10.2307/3062101) and, for the general rank bound, [Group.ClassSizeRankBound](PalindromicWidth/ClassSizes.lean) |

The hypotheses are `Group.ExistsSimpleWithUnboundedCommutatorWidth`,
`Group.OddOrderImpliesSolvable`, `Group.LinearClassCovering` and
`Group.ClassSizeRankBound`. Their definitions are visible in the Challenge.

Yawara Ishida proved the odd order theorem in Lean as
[`OddOrder.feitThompson`](https://github.com/yawara/odd-order/blob/ba8ec35982ceecbd31ca987cbe0cee30477f4883/OddOrder/FeitThompson.lean#L583-L586)
([Lean Eval](https://lean-lang.org/eval/problems/feit_thompson/)).
[Our check](scripts/check-reference.py) matches the unfolded
`Group.OddOrderImpliesSolvable` to that declaration, including its implicit arguments.
The proof remains external, so the first part of Theorem 7 is conditional here.

## Proof and scope

Reversal acts on words. A palindrome has at least one symmetric representative over the generators and their inverses. For noncommuting generators x and y, take a word w for (xy)⁻¹. If the reverse of xyw is trivial, replacing xy by a single letter makes the reverse nontrivial. The reversed relations form a normal subgroup of palindromes. Simplicity makes it the whole group. In Corollary 6 the subgroup includes the identity, and shortest words for the finitely many cosets give a uniform bound. The abelian case uses a cyclic subgroup. A finite starting alphabet stays finite. No finite generation of an arbitrary simple group is asserted.

For [involutions](PalindromicWidth/Involutions.lean), an even palindrome is trivial and an odd one is conjugate to its middle letter. The odd-order theorem supplies even group order. Cauchy's theorem and the center of a finite p-group give the required witnesses. On Aₙ a double transposition moves four points, while a suitable even permutation moves all n. The alternating argument is independent of Feit–Thompson.

For Theorem 8, [conjugating a palindrome costs two palindromes](PalindromicWidth/Covering.lean). Conjugation on all generators distinguishes group elements, so some generator has class size s with |G| ≤ s^|X|. The covering input gives at most cm factors from any nonidentity class of size s when |G| ≤ s^m. The rank input requires |G| ≤ s^(dr) uniformly. Both constants precede the group quantifier.

[ClassSizes.lean](PalindromicWidth/ClassSizes.lean) proves the latter estimate for Aₙ with r = n − 1 and d = 2 by the faithful action on the class. For Lie type it derives d = 8 from the two numerical bounds of [Dona, Proposition 3.1](https://doi.org/10.1007/s00493-025-00155-1). The general theorem takes rank as a parameter. The algebraic rank, those Lie type estimates and the treatment of sporadic groups remain external. [Stolz–Thom, Proposition 3.8 and Lemma 3.11](https://arxiv.org/pdf/1207.0977#page=13) give related covering estimates.

## Verification

With Lean and Mathlib v4.37.1, Python 3 and Git, run

```sh
lake exe cache get
./verify.sh
python3 scripts/bundle.py /tmp/PalindromicWords.lean
lake env lean --trust=0 -DwarningAsError=true /tmp/PalindromicWords.lean
```

[Audit](Audit.lean) checks proof dependencies and axioms. [Local log](Verification.txt) records the tests. The only placeholders are the nine comparison targets in Challenge. To repeat the signature check, pass the path to an OddOrder checkout containing the cited revision to `./verify.sh`.

Lean formalization by Andreas Thom with [substantial OpenAI Codex assistance](formalization.yaml). [Apache-2.0](../LICENSE). [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and the external OddOrder reference use Apache-2.0.
