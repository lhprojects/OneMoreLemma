# Three Fibonacci Generating Families for Euler Sums

[Paper](paper/fibonacci-generators.pdf) · [LaTeX source](paper/fibonacci-generators.tex) · [Companion paper](../Zlobin2/README.md)

## Build the paper

Run the following from the OneMoreLemma root with Make, Latexmk and pdfLaTeX.

```sh
make paper-EulerSumFibonacciBases
```

The build writes `EulerSumFibonacciBases/paper/build/fibonacci-generators.pdf`. To compile the standalone source directly, run `latexmk -pdf -Werror -outdir=build fibonacci-generators.tex` in `EulerSumFibonacciBases/paper/`.
