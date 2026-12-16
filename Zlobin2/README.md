# Counterexamples to Completeness Conjectures for Alternating Multiple Zeta Values

[Paper](paper/zlobin2.pdf) · [LaTeX source](paper/zlobin2.tex) · [Lean source](../OML/Zlobin2.lean) · [Companion paper](../EulerSumFibonacciBases/README.md)

## Build the paper

Run the following from the OneMoreLemma root with Make, Latexmk and pdfLaTeX.

~~~sh
make paper-Zlobin2
~~~

The build writes `Zlobin2/paper/build/zlobin2.pdf`. To compile the standalone source directly, run `latexmk -pdf -Werror -outdir=build zlobin2.tex` in `Zlobin2/paper/`.

## Check the weight-eight Lean proof

The [Lean audit file](../OML/Zlobin2/Checks/Audit.lean) lists the declarations checked by the commands below.

Run from the OneMoreLemma root with Elan and Git. The [toolchain](../lean-toolchain) pins Lean 4.34.1. On a fresh checkout, `lake exe cache get` retrieves the Mathlib cache for the [pinned dependencies](../lake-manifest.json).

~~~sh
lake build Zlobin2
lake env lean OML/Zlobin2/Checks/Audit.lean
~~~
