# Three Fibonacci Generating Families for Euler Sums

[Paper](paper/fibonacci-generators.pdf) · [LaTeX source](paper/fibonacci-generators.tex) · [Companion paper](../Zlobin2/README.md)

## Build the paper

Run the following from the OneMoreLemma root with Make, Latexmk and pdfLaTeX.

```sh
make paper-EulerSumFibonacciBases
```

The build writes `EulerSumFibonacciBases/paper/build/fibonacci-generators.pdf`. To compile the standalone source directly, run `latexmk -pdf -Werror -outdir=build fibonacci-generators.tex` in `EulerSumFibonacciBases/paper/`.

## Lean formalization of numerical spanning

The formalization proves the paper's odd-denominator spanning theorem in every
positive weight. Lean proves that each of the three spans equals the numerical
Euler sum module. The families are the strict values at one half, the strict
values at minus one, and the weak values at minus one.

Build from the OneMoreLemma root with the toolchain pinned in `lean-toolchain`.

```sh
lake exe cache get
lake build +OML.EulerFibonacci
```

Import `OML.EulerFibonacci` to use
[`EulerFibonacci.numericalSpanningAt`](../OML/EulerFibonacci/MovingDifferential.lean#L592).
Its only hypothesis is that the weight is positive. The target uses Mathlib
and the Lean modules included in this repository. The formalized result is
Theorem 1.1, with its proof in Sections 2–5. Section 6 discusses the motivic
basis and the conditional claims about bases of real numbers.

| Paper | Lean proof |
| --- | --- |
| Section 2, series values and word regularization | [Finite-interval integral dictionary](../OML/EulerFibonacci/FixedDictionary.lean) and [three numerical families](../OML/EulerFibonacci/Values.lean#L141) |
| Section 3, moving-pole confluence modulo two | [Both differential equations](../OML/EulerFibonacci/MovingDifferential.lean#L531) and [confluence from the differential system](../OML/EulerFibonacci/ConfluenceRecurrence.lean#L135) |
| Section 4, deletion and the two blocks | [Transposed deletions](../OML/EulerFibonacci/Deletion.lean#L125), [shuffle extension](../OML/EulerFibonacci/CompleteShuffle.lean#L71), and [two-block specialization](../OML/EulerFibonacci/Blocks.lean#L100) |
| Section 5, coefficient matrices and the lift | [Determinants of all three matrices](../OML/EulerFibonacci/Reduction.lean#L61) and [Nakayama lift](../OML/EulerFibonacci/Lift.lean#L29) |
