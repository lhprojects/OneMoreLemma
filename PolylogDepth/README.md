# Depth, Weight, and Algebraic Independence of Multiple Polylogarithm Values

[PDF](paper/multiple-polylogarithms-depth-and-weight.pdf) · [LaTeX](paper/multiple-polylogarithms-depth-and-weight.tex) · [All publications](../README.md)

Let $F_{d-1}$ be the field generated over $\overline{\mathbb Q}$ by $\pi$, logarithms of nonzero algebraic numbers and multiple polylogarithm values of depth less than $d$ at algebraic arguments. Under [hypotheses (M) and (Z)](paper/multiple-polylogarithms-depth-and-weight.pdf#page=9) of Section 3.1, Theorems A and D give the least weight of a value transcendental over $F_{d-1}$ in each family.

$$
\begin{aligned}
2d &\quad\text{for multiple polylogarithms at algebraic arguments } (d\ge 1),\\
3d+2 &\quad\text{for ordinary multiple zeta values } (d\ge 2).
\end{aligned}
$$

At these weights the respective transcendence degrees are countably infinite and one. Below each threshold all values in the corresponding family belong to $F_{d-1}$ unconditionally.

Run `latexmk -cd -pdf -outdir=../build PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex` at the repository root to generate `PolylogDepth/build/multiple-polylogarithms-depth-and-weight.pdf`.
