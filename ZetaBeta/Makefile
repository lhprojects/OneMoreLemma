SHELL := /bin/sh
export SOURCE_DATE_EPOCH := 1797206400
export FORCE_SOURCE_DATE := 1
export TZ := UTC
PAPER := zeta-beta-v2

.PHONY: all
all:
	mkdir -p build
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../build -jobname=$(PAPER) zeta-beta.tex
	! grep -E 'LaTeX Warning:|Package .* Warning:|Overfull|undefined references' build/$(PAPER).log
