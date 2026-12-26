# Shifted Pell equations with small radicals

[Paper](paper/shifted-pell-small-radicals.pdf) · [LaTeX source](paper/shifted-pell-small-radicals.tex) · [All publications](../README.md)

Hao Liang, December 26, 2026.

The paper gives uniform index and height bounds for shifted Pell equations and determines the sharp radical threshold. For the Hai–Walsh equation, it proves that the two shifts together have only finitely many solutions outside the elementary family and excludes both shifts at indices four and five. The complete list of exceptions is still open.

## Build the paper

Run `make paper-HaiWalsh` from the OneMoreLemma root with Make, Latexmk, and pdfLaTeX. The build writes `HaiWalsh/paper/build/shifted-pell-small-radicals.pdf`.

## Lean formalization

### Paper theorems and Lean declarations

In Lean, the rational specialization of OpenAI's Theorem B is `RationalMovingBinaryFormEstimate`. [Theorem B](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf#page=2) · [Lean definition](../OML/HaiWalsh/MovingBinaryForms.lean#L11)

| Paper | What Lean proves | Additional mathematical input | Checked Lean declaration |
| --- | --- | --- | --- |
| Theorem 1 | At fixed offset, shift, and multiplier, the shifted weighted-power equation has finitely many solutions outside the four listed families. | Rational specialization of Theorem B. | [`weighted_pell_theorem_from_moving_forms`](../OML/HaiWalsh/MovingBinaryForms.lean#L105) |
| Theorem 4 | The small-radical height bound with its stated exceptions. | Rational specialization of Theorem B. | [`small_radical_height_exact_from_moving_forms`](../OML/HaiWalsh/MovingBinaryForms.lean#L87) |
| Uniform index and height bounds | The uniform index bound for arbitrary discriminants and the height bound above the critical threshold for near-square discriminants. | Rational specialization of Theorem B. The index bound uses only its quartic case. | [`uniform_pell_index_and_height_from_moving_forms`](../OML/HaiWalsh/UniformPellIndex.lean#L168), [`sharp_index_height_from_moving_forms`](../OML/HaiWalsh/SharpIndexHeight.lean#L150) |
| Corollary for weighted powers | The weighted height bound and joint finiteness over all powerful multipliers outside the listed exceptional indices. | Rational specialization of Theorem B. | [`weighted_index_height_from_moving_forms`](../OML/HaiWalsh/WeightedIndexHeight.lean#L153), [`powerful_weights_finite_outside_indices`](../OML/HaiWalsh/WeightedIndexHeight.lean#L191) |
| Sharpness of the uniform bounds | The unbounded families at the boundary radical exponent and the four unbounded weighted-square families. | None. | [`radical_threshold_sharpness`](../OML/HaiWalsh/RadicalThresholdSharpness.lean#L31), [`weighted_square_sharpness`](../OML/HaiWalsh/WeightedIndexExamples.lean#L169) |
| Section 7, the Hai–Walsh equation | The solutions outside the elementary family form a finite set. | Rational specialization of Theorem B. | [`haiWalsh_finite_from_moving_forms`](../OML/HaiWalsh/MovingBinaryForms.lean#L100) |
| Section 7 and Appendix B, classification through index five | Every solution through index five belongs to the index-one family or is `(2177, 4, 23, -1)` at index two. | Six facts about curve points. They cover the negative shift at index two, both shifts at index three, the negative shift at index four, and both shifts at index five. | [`haiWalsh_through_index_five`](../OML/HaiWalsh/LowIndexPointLists.lean#L86) |
| Corollary 5, Appendix A | The small-radical and weighted-power bounds at zero shift. | None. The proof uses the public Lean proofs of ordinary $abc$ and the Belyi polynomial construction. | [`zero_shift_corollary_from_openai`](../OML/HaiWalshABC/BelyiData.lean#L128) |

The Magma and SageMath calculations described in Appendix B supply the point lists at indices four and five. Lean checks their use in the Pell equation, the finite-field tests, and the local nonvanishing lemma given its integral expansion. Lean verifies the index-two example directly and excludes the positive shift at indices two and four by congruences. [Point lists](../OML/HaiWalsh/LowIndexPointLists.lean) · [Residue tests](../OML/HaiWalsh/ChabautyResidueTests.lean) · [Local lemma](../OML/HaiWalsh/ChabautyLocalIntegral.lean#L60)

The separate finiteness declaration `exceptional_finite` takes a moving-form estimate and fixed-curve integral-point finiteness of Siegel type. The unit-offset and fixed-discriminant corollaries use the weighted height theorem. [Separate finiteness declaration](../OML/HaiWalsh/Finiteness.lean#L61) · [Height applications](../OML/HaiWalsh/Applications.lean)

### Build and check

Run these commands from the OneMoreLemma root with Elan, Git, and Make.

```sh
lake exe cache get
make hai-walsh-check
make hai-walsh-zero-shift-check
```

The [toolchain](../lean-toolchain) pins Lean 4.34.1. The [manifest](../lake-manifest.json) pins Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The zero-shift target obtains the OpenAI Lean sources at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. The audits print the theorem signatures and their Lean axiom dependencies. [Main audit](../OML/HaiWalsh/Checks/Audit.lean) · [Zero-shift audit](../OML/HaiWalshABC/Checks/Audit.lean)
