# Algebraic independence of reciprocal Gamma values from denominator six

[Paper](paper/reciprocal-gamma-independence.pdf) · [LaTeX source](paper/reciprocal-gamma-independence.tex) · [Lean entry point](../OML/ReciprocalGamma.lean)

The reciprocal Gamma results are explicit corollaries of [Li Xiang's matrix criterion, Theorem 1.2](https://arxiv.org/html/2612.21001v1#S1). The Lean proofs use his [FourRows-Lean library at commit `1ceb706016af0a764a3441417a2f0d84ed5b5110`](https://github.com/lixiang90/FourRows-Lean/tree/1ceb706016af0a764a3441417a2f0d84ed5b5110).

| Paper | Lean |
| --- | --- |
| Theorem 1, joint independence, algebraic exchange, and sharp threshold with $\pi$ | [`basis_joint`, `tail_joint`, `triples_algebraic`, `polynomial_obstruction`, `optimal_start`](../OML/ReciprocalGamma/Independence.lean) |
| Theorem 4, column rank and finite relations | [`matrix_full_rank_basis`, `matrix_full_rank_tail`](../OML/ReciprocalGamma/Conditional.lean), [`finite_relations`](../OML/ReciprocalGamma/RelationSpace.lean) |
| Theorem 5, transcendence degree and independence criterion | [`gamma_rank_over_qbar`, `gamma_rank_over_auxiliary`, `joint_gamma_set_independent_iff`](../OML/ReciprocalGamma/Deletions.lean) |
| Theorem 5, 24 minimal deletion sets | [`minimum_deletions`, `three_deletions_joint_iff`](../OML/ReciprocalGamma/Deletions.lean), [`minimalDeletionSets_card`](../OML/ReciprocalGamma/DeletionPatterns.lean) |
| Section 5 corollary, optimal Gamma-only threshold | [`tail_five_joint`, `optimal_gamma_start`](../OML/ReciprocalGamma/Deletions.lean) |

Lean verifies the monomial identities with algebraic coefficients. Section 4 gives the closed forms of those coefficients.

## Build

Run from the OneMoreLemma root. The [Lean 4.34.1](../lean-toolchain) build uses Bash, Git, Python 3, Elan, and Make. The paper requires latexmk and pdfLaTeX.

```sh
lake build reciprocalGamma
make paper-ReciprocalGamma
```

The first command includes the [axiom audit](../OML/ReciprocalGamma/Checks/Audit.lean). The initial dependency build requires substantial time, memory, and disk space.
