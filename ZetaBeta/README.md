# Algebraic Independence of Odd Zeta Values and Even Dirichlet Beta Values via Polylogarithm Derivations

[PDF](paper/zeta-beta.pdf) · [LaTeX](paper/zeta-beta.tex) · [Lean declarations](lean/README.md) · [All publications](../README.md)

Under the [three OpenAI hypotheses](lean/ZetaBetaQuick.lean#L18-L21) of Section 3, Theorem 1.1 establishes joint algebraic independence over $\overline{\mathbb Q}$ of the family

$$
\pi,\quad \log 2,\quad (\zeta(2m+1))_{m\ge 1},\quad (\beta(2m))_{m\ge 1}.
$$

Corollary 4.4 gives the transcendence of Catalan’s constant $\beta(2)$ over $\mathbb Q$. Lean checks [`ZetaBeta.Quick.joint`](lean/ZetaBetaQuick.lean#L39-L40) and [`ZetaBeta.Quick.catalan_transcendental`](lean/ZetaBetaQuick.lean#L55-L57) under the same hypotheses.

Run `make paper-ZetaBeta` at the repository root to generate `ZetaBeta/build/zeta-beta.pdf`.
