# Shifted Pell equations with small radicals

[Latest PDF](paper/shifted-pell-small-radicals-latest.pdf) · [All publications](../README.md)

## Versions

The [latest PDF](paper/shifted-pell-small-radicals-latest.pdf) is a copy of v2.

- **v2 · 26 December 2026** · [PDF](paper/shifted-pell-small-radicals-v2.pdf) · [LaTeX source](paper/shifted-pell-small-radicals.tex) · [Lean declarations](#lean-formalization)
- **v1 · 26 December 2026** · [Original OML PDF](paper/shifted-pell-small-radicals.pdf)

## Build the paper

Run `make paper-HaiWalsh` from the OneMoreLemma root with Make, Latexmk and pdfLaTeX. The build writes `HaiWalsh/paper/build/shifted-pell-small-radicals.pdf`.

## Lean formalization

### Paper theorems and Lean declarations

The paper classifies all solutions for the two shifts in the Hai–Walsh problem and for all four sign choices when $q=b=1$. Lean checks parts of the classification. The theorem statements below identify the results supplied as hypotheses.

| Paper | What Lean proves | What Lean still assumes |
| --- | --- | --- |
| [Theorem 1](paper/shifted-pell-small-radicals-v2.pdf#page=2) and [Theorem 4](paper/shifted-pell-small-radicals-v2.pdf#page=8) | Lean proves the [uniform bounds and finiteness outside four families](../OML/HaiWalsh/MovingBinaryForms.lean#L105) and the [small-radical bound](../OML/HaiWalsh/MovingBinaryForms.lean#L87). | Lean assumes the [rational specialization](../OML/HaiWalsh/MovingBinaryForms.lean#L11) of [OpenAI's Theorem B](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf#page=2). |
| [Section 5](paper/shifted-pell-small-radicals-v2.pdf#page=9) | Lean constructs the [families at the radical threshold](../OML/HaiWalsh/RadicalThresholdSharpness.lean#L31) and [examples at all four exceptional indices](../OML/HaiWalsh/WeightedIndexExamples.lean#L169). | Both constructions have complete Lean proofs. |
| [Theorem 6, positive shift](paper/shifted-pell-small-radicals-v2.pdf#page=15) | Lean proves that [the family $z^2+1=2y$ gives exactly the solutions](../OML/HaiWalsh/ExactSpectralClassification.lean#L40). | Lean assumes the [spectral upper and local lower bounds](../OML/HaiWalsh/ExactSpectralClassification.lean#L11) for both shifts and the cost bound $\mathcal C<1.559$. |
| [Theorem 6, negative shift](paper/shifted-pell-small-radicals-v2.pdf#page=15) | Lean proves that [the only solution outside $z^2-1=2y$ is $(2177,4,23)$](../OML/HaiWalsh/ExactSpectralClassification.lean#L49). It also derives [uniqueness for $y\ne4$](../OML/HaiWalsh/ExactSpectralClassification.lean#L62). | Lean assumes the same spectral estimates and cost bound as for the positive shift. It also assumes the [finite sieve for Theorem 5](../OML/HaiWalsh/ShortIndexSieve.lean#L22) and [Lemma 7](../OML/HaiWalsh/UnifiedDiskClassification.lean#L38). The latter excludes rational points on the specified disk at 19 indices and integral points at indices 3 and 6, apart from the points at zero. |
| [Appendix B](paper/shifted-pell-small-radicals-v2.pdf#page=22) | Lean proves that [Walsh's example is the only solution at index two](../OML/HaiWalsh/IndexTwoPointLists.lean#L51). | Lean checks the full proof, including both cubic point calculations. |
| [Corollary 9](paper/shifted-pell-small-radicals-v2.pdf#page=18) and [Theorem 10](paper/shifted-pell-small-radicals-v2.pdf#page=19) | Lean checks [the reduction for even exponents](../OML/HaiWalsh/EvenExponentClassification.lean#L58), the case $z=1$ and [both directions of the classification for every $k\ge2$](../OML/HaiWalsh/AllExponentClassification.lean#L20). | Lean uses Theorem 6, the [coefficient classification of Hai and Walsh](../OML/HaiWalsh/EvenExponentClassification.lean#L11) for $y^2-1$ and the odd-prime inputs described below. |
| [Corollary 11](paper/shifted-pell-small-radicals-v2.pdf#page=21) | Lean proves the [zero-shift bounds](../OML/HaiWalshABC/BelyiData.lean#L128). | Lean checks the full proof, including the public Lean proofs of ordinary $abc$ and the Belyi polynomial construction. |

For odd primes and $D=y^2-1$, Lean checks the factorization, [excludes index four](../OML/HaiWalsh/DiscriminantMinusFactors.lean#L202) and derives the approximation estimates. The [remaining inputs](../OML/HaiWalsh/AllExponentAppendixInputs.lean#L68) are the stated consequences of Bennett and Bennett–Skinner, the [spectral estimates](../OML/HaiWalsh/DiscriminantMinusSpectralCutoff.lean#L403), the finite exclusion for the index bound, the coefficient bounds for 68 pairs and the checks for $2\le y\le500$.

For odd primes and $D=y^2+1$, Lean derives $m\le16$ and $p\nmid 2m-1$ from the spectral estimates, the coefficient bounds for 17 pairs and the finite checks. For $p\ge5$ it derives $p<3500$ and applies the sieve. The [hypotheses](../OML/HaiWalsh/AllExponentAppendixInputs.lean#L98) include the height and discriminant estimates, unit representations and the results of the finite residue tests.

For cubes, Lean checks the following deductions in [Lemma 25](paper/shifted-pell-small-radicals-v2.pdf#page=79) and [Lemma 26](paper/shifted-pell-small-radicals-v2.pdf#page=82). At [index three](../OML/HaiWalsh/OddCubePrimitive.lean#L116), Lean assumes that a local integral vanishes at rational points and that its first two coefficients satisfy the stated conditions. It then proves that the integral vanishes only at the center of the disk. At the [other nine indices](../OML/HaiWalsh/OddCubeFinalDivision.lean#L41), Lean assumes the initial local restriction, the compatibility of division by three with the local coordinates and the final local exclusion. Lean proves that repeated division then leads to a contradiction for any point away from the center. The proofs of these assumptions for the ten curves remain outside the Lean formalization.

The [earlier classification through index five](../OML/HaiWalsh/LowIndexPointLists.lean#L87) takes six point lists as hypotheses. The proof of Theorem 6 uses [the proved index-two result](../OML/HaiWalsh/IndexTwoPointLists.lean#L30) and Lemma 7 instead.

### Build and check

Run these commands from the OneMoreLemma root with Elan, Git, and Make.

```sh
lake exe cache get
make hai-walsh-check
make hai-walsh-zero-shift-check
```

The [toolchain](../lean-toolchain) pins Lean 4.34.1. The [manifest](../lake-manifest.json) pins Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The zero-shift target obtains the OpenAI Lean sources at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. The audits print the theorem signatures and their Lean axiom dependencies. [Main audit](../OML/HaiWalsh/Checks/Audit.lean) · [Zero-shift audit](../OML/HaiWalshABC/Checks/Audit.lean)
