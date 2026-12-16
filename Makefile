# Limit concurrent Lean jobs on memory-constrained machines.
export LEAN_NUM_THREADS ?= 1

ZETA_BETA_PATCHED_CONFIG := .lake/lakefile-zetabeta-patched.lean
ZETA_BETA_PATCHED_LAKE := lake -f $(ZETA_BETA_PATCHED_CONFIG) -KzetaBetaPatched=true
ZETA_BETA_CHECKS := OML/ZetaBeta/Checks

.PHONY: quick full full-patched all papers paper-ZetaBeta check check-full
.PHONY: reciprocal-gamma-lean reciprocal-gamma-conditional paper-ReciprocalGamma
.PHONY: paper-EulerSumFibonacciBases paper-Zlobin2

quick:
	lake build ZetaBetaQuick
	lake env lean -DwarningAsError=true $(ZETA_BETA_CHECKS)/QuickStatement.lean
	lake env lean $(ZETA_BETA_CHECKS)/QuickAudit.lean

full:
	lake build OneMoreLemma
	lake env lean -DwarningAsError=true $(ZETA_BETA_CHECKS)/Statement.lean
	lake env lean $(ZETA_BETA_CHECKS)/Audit.lean

# Lake keys its compiled configuration by file name.
$(ZETA_BETA_PATCHED_CONFIG): lakefile.lean
	mkdir -p .lake
	cp lakefile.lean $@

full-patched: $(ZETA_BETA_PATCHED_CONFIG)
	$(ZETA_BETA_PATCHED_LAKE) build +OML.ZetaBeta
	$(ZETA_BETA_PATCHED_LAKE) env lean -DwarningAsError=true $(ZETA_BETA_CHECKS)/Statement.lean
	$(ZETA_BETA_PATCHED_LAKE) env lean $(ZETA_BETA_CHECKS)/Audit.lean

papers: paper-ZetaBeta paper-ReciprocalGamma paper-EulerSumFibonacciBases paper-Zlobin2

paper-ZetaBeta:
	$(MAKE) -C ZetaBeta

paper-EulerSumFibonacciBases: EulerSumFibonacciBases/paper/fibonacci-generators.tex
paper-Zlobin2: Zlobin2/paper/zlobin2.tex
paper-EulerSumFibonacciBases paper-Zlobin2:
	latexmk -cd -pdf -Werror -halt-on-error -file-line-error -interaction=nonstopmode \
		-outdir=build $<

reciprocal-gamma-lean:
	lake build reciprocalGamma

reciprocal-gamma-conditional:
	./scripts/reciprocal-gamma-lean.sh conditional

paper-ReciprocalGamma:
	mkdir -p .lake/reciprocal-gamma/paper
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=.lake/reciprocal-gamma/paper \
		ReciprocalGamma/paper/reciprocal-gamma-independence.tex
	cp .lake/reciprocal-gamma/paper/reciprocal-gamma-independence.pdf ReciprocalGamma/paper/

check: quick

check-full: full
	$(MAKE) reciprocal-gamma-lean

all: papers check-full
