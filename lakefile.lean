import Lake

open Lake DSL

package OneMoreLemma where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Prepare the pinned sources and Mathlib cache before Lake follows imports. -/
def prepareSources (pkg : Package) (entry : String) : FetchM (Job Unit) := do
  let some cache ← findLeanExe? `cache | error "Mathlib cache executable missing"
  (← cache.fetch).mapM fun exe => do
    proc { cmd := "python3", cwd := some pkg.dir, env := ← getAugmentedEnv,
           args := #["scripts/dependencies.py", entry, exe.toString] }

target zetaBetaQuickDeps pkg : Unit := prepareSources pkg "ZetaBetaQuick"
target zetaBetaFullDeps pkg : Unit := prepareSources pkg "ZetaBeta"

-- All papers import the same pinned upstream modules and share their build output.
lean_lib OAI where
  srcDir := ".lake/packages/openai-math/lean"
  weakLeanArgs := #["-j1", "-DElab.async=false", "-DmaxHeartbeats=2000000"]

@[default_target]
lean_lib ZetaBetaQuick where
  srcDir := "ZetaBeta/lean"
  needs := #[zetaBetaQuickDeps]

lean_lib ZetaBeta where
  srcDir := "ZetaBeta/lean"
  needs := #[zetaBetaQuickDeps]

-- Only the proof assembly imports the three large upstream proofs.
lean_lib ZetaBeta.Proof where
  srcDir := "ZetaBeta/lean"
  needs := #[zetaBetaFullDeps]

lean_lib OneMoreLemma
