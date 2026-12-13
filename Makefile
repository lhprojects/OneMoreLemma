# Limit concurrent Lean jobs on memory-constrained machines.
export LEAN_NUM_THREADS ?= 3

.PHONY: quick full all papers paper-ZetaBeta check check-full

quick:
	lake build

full:
	lake build OneMoreLemma

papers: paper-ZetaBeta

paper-ZetaBeta:
	$(MAKE) -C ZetaBeta

check: quick
	lake env lean -DwarningAsError=true ZetaBeta/lean/QuickStatement.lean
	lake env lean ZetaBeta/lean/QuickAudit.lean

check-full: full
	lake env lean -DwarningAsError=true ZetaBeta/lean/Statement.lean
	lake env lean ZetaBeta/lean/Audit.lean

all: papers check-full
