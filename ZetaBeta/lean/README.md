# ZetaBeta in Lean 4.34.1

[Paper](../paper/zeta-beta.pdf) · [Lean source](ZetaBetaQuick.lean) · [Expanded statements](QuickStatement.lean) · [Axiom checks](QuickAudit.lean)

At the [repository root](../../README.md), `make check` reports the axioms of every declaration in Section 5. The seven results below assume [the three inputs of Section 3](ZetaBetaQuick.lean#L18-L21), `OneKummerTheory`, `PolylogVelocityTheorem` and `Exponential.PiAndPrimeLogs`.

| Paper | Statement | Checked Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | $\pi$, $\log 2$, $\zeta(2m+1)$ and $\beta(2m)$ for $m\ge 1$ are jointly algebraically independent over $\overline{\mathbb Q}$. | [`ZetaBeta.Quick.joint`](ZetaBetaQuick.lean#L39-L40) |
| Theorem 4.2 | $2\pi i$ and $\operatorname{Li}_n(i)$ for $n\ge 1$ are algebraically independent over $\overline{\mathbb Q}$. | [`ZetaBeta.Quick.polylog_independent`](ZetaBetaQuick.lean#L29-L32) |
| Theorem 4.2 | Evaluation on the polynomial algebra in these depth-one coordinates has zero kernel. | [`ZetaBeta.Quick.depthOne_ker`](ZetaBetaQuick.lean#L35-L36) |
| Corollary 4.3 | For $M\ge 0$, no nonzero polynomial over $\overline{\mathbb Q}$ vanishes on $\pi$, $\log 2$ and both sequences for $1\le m\le M$. | [`ZetaBeta.Quick.polynomial_ne_zero`](ZetaBetaQuick.lean#L43-L46) |
| Corollary 4.3 | The same assertion holds with the variables indexed by `Fin (2*M + 2)`. | [`ZetaBeta.Quick.ordered_polynomial_ne_zero`](ZetaBetaQuick.lean#L49-L52) |
| Corollary 4.4 | Catalan’s constant $\beta(2)$ is transcendental over $\mathbb Q$. | [`ZetaBeta.Quick.catalan_transcendental`](ZetaBetaQuick.lean#L55-L57) |
| Corollary 4.4 | Any real limit of the Catalan partial sums is transcendental over $\mathbb Q$. | [`ZetaBeta.Quick.catalan_limit_transcendental`](ZetaBetaQuick.lean#L60-L63) |

The [full target](ZetaBeta.lean) uses the prefix `ZetaBeta.` in place of `ZetaBeta.Quick.`. The command `lake build ZetaBeta` can exceed 47 GiB of RAM. The full build remains unverified.
