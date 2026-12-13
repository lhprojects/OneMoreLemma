SHELL := /bin/sh
export SOURCE_DATE_EPOCH := 1797148800
export FORCE_SOURCE_DATE := 1
export TZ := UTC

.PHONY: all
all:
	mkdir -p build
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build zeta-beta.tex
	! grep -E 'LaTeX Warning:|Package .* Warning:|Overfull|undefined references' build/zeta-beta.log
