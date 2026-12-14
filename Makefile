# Limit concurrent Lean jobs on memory-constrained machines.
export LEAN_NUM_THREADS ?= 1

ZETA_BETA_PATCHED_CONFIG := .lake/lakefile-zetabeta-patched.lean
ZETA_BETA_PATCHED_LAKE := lake -f $(ZETA_BETA_PATCHED_CONFIG) -KzetaBetaPatched=true

.PHONY: quick full full-patched all papers paper-ZetaBeta check check-full

quick:
	lake build
	lake env lean -DwarningAsError=true ZetaBeta/lean/QuickStatement.lean
	lake env lean ZetaBeta/lean/QuickAudit.lean

full:
	lake build OneMoreLemma
	lake env lean -DwarningAsError=true ZetaBeta/lean/Statement.lean
	lake env lean ZetaBeta/lean/Audit.lean

# Lake keys its compiled configuration by file name.
$(ZETA_BETA_PATCHED_CONFIG): lakefile.lean
	mkdir -p .lake
	cp lakefile.lean $@

full-patched: $(ZETA_BETA_PATCHED_CONFIG)
	$(ZETA_BETA_PATCHED_LAKE) build +ZetaBeta
	$(ZETA_BETA_PATCHED_LAKE) env lean -DwarningAsError=true ZetaBeta/lean/Statement.lean
	$(ZETA_BETA_PATCHED_LAKE) env lean ZetaBeta/lean/Audit.lean

papers: paper-ZetaBeta

paper-ZetaBeta:
	$(MAKE) -C ZetaBeta

check: quick

check-full: full

all: papers check-full
