# OneMoreLemma

## Algebraic Independence of Odd Zeta Values and Even Dirichlet Beta Values via Polylogarithm Derivations

[Paper](ZetaBeta/paper/zeta-beta.pdf) · [LaTeX](ZetaBeta/paper/zeta-beta.tex) · [Abstract](ZetaBeta/README.md) · [Lean declarations](ZetaBeta/lean/README.md)

Theorem 1.1 ([`ZetaBeta.Quick.joint`](ZetaBeta/lean/ZetaBetaQuick.lean#L39-L40)) establishes joint algebraic independence of $\pi$, $\log 2$, $\zeta(2m+1)$ and $\beta(2m)$ for $m\ge 1$ over $\overline{\mathbb Q}$ under [three OpenAI hypotheses](ZetaBeta/lean/ZetaBetaQuick.lean#L18-L21).

| OpenAI source | Theorems |
| --- | --- |
| [`CommonPeriodFields.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean#L403-L435) | `OneKummerTheory`, `PolylogVelocityTheorem` |
| [`EulerPi.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/EulerPi.lean#L11-L14) | `Exponential.PiAndPrimeLogs` |

## Reproduction

- Run `make check` with GNU Make, Elan, Git, Python 3.8 or later, curl and a C toolchain. Lake fetches pinned dependencies automatically.
- Run `make papers` with latexmk and pdfLaTeX to rebuild the papers.

The conditional checks passed with Lean 4.34.1. The full build remains unverified.
