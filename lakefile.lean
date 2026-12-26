import Lake

open Lake DSL

def zetaBetaPatched : Bool := (get_config? zetaBetaPatched) == some "true"
def zetaBetaPatchedDir : System.FilePath := ".lake/zetabeta-full-patched"
def haiWalshABC : Bool := (get_config? haiWalshABC) == some "true"
def haiWalshABCDir : System.FilePath := ".lake/hai-walsh-abc"

package OneMoreLemma where
  buildDir := if haiWalshABC then haiWalshABCDir / "build"
    else if zetaBetaPatched then zetaBetaPatchedDir / "build" else defaultBuildDir
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Prepare the pinned sources and Mathlib cache before Lake follows imports. -/
def prepareSources (pkg : Package) (entry : String) : FetchM (Job Unit) := do
  let some cache ← findLeanExe? `cache | error "Mathlib cache executable missing"
  (← cache.fetch).mapM fun exe => do
    proc { cmd := "python3", cwd := some pkg.dir, env := ← getAugmentedEnv,
           args := #["ZetaBeta/scripts/dependencies.py", entry, exe.toString] ++
             (if zetaBetaPatched then #["--zeta-beta-patched"] else #[]) }

target zetaBetaQuickDeps pkg : Unit := prepareSources pkg "ZetaBetaQuick"
target zetaBetaFullDeps pkg : Unit := prepareSources pkg "ZetaBeta"

lean_lib OAI where
  srcDir := if haiWalshABC then ".lake/packages/openai-math-hai-walsh/lean"
    else if zetaBetaPatched then zetaBetaPatchedDir / "upstream"
    else ".lake/packages/openai-math/lean"
  weakLeanArgs := #["-j1", "-DElab.async=false", "-DmaxHeartbeats=2000000"]
  leanOptions := if haiWalshABC then #[⟨`autoImplicit, true⟩] else #[]

@[default_target]
lean_lib ZetaBetaQuick where
  roots := #[`OML.ZetaBeta.Quick]
  needs := if zetaBetaPatched then #[zetaBetaFullDeps] else #[zetaBetaQuickDeps]

lean_lib ZetaBeta where
  roots := #[`OML.ZetaBeta]
  needs := if zetaBetaPatched then #[zetaBetaFullDeps] else #[zetaBetaQuickDeps]

-- Only the proof assembly imports the three large upstream proofs.
lean_lib OML.ZetaBeta.Proof where
  needs := #[zetaBetaFullDeps]

lean_lib OneMoreLemma

lean_lib Zlobin2 where
  roots := #[`OML.Zlobin2]
  globs := #[.one `OML.Zlobin2, .one `OML.Zlobin2.Checks.Audit]
  leanOptions := #[⟨`autoImplicit, true⟩]

lean_lib Zlobin2IntegerReview where
  roots := #[`OML.Zlobin2.WeightElevenProductChecks]
  globs := #[.one `OML.Zlobin2.WeightElevenProductChecks]
  leanOptions := #[⟨`autoImplicit, true⟩]

/-- Build the Gamma results with the pinned FourRows dependency configuration. -/
target reciprocalGamma pkg : Unit := Job.async do
  proc { cmd := "bash", cwd := some pkg.dir,
         args := #["scripts/reciprocal-gamma-lean.sh", "full"] }

lean_lib EulerFibonacci where
  roots := #[`OML.EulerFibonacci]
  globs := #[.one `OML.EulerFibonacci, .submodules `OML.PolylogDepth,
    .submodules `OML.MultiplePolylogarithms]

lean_lib HaiWalsh where
  roots := #[`OML.HaiWalsh]
  globs := #[.one `OML.HaiWalsh]
  leanOptions := #[⟨`autoImplicit, true⟩]

lean_lib HaiWalshABC where
  roots := #[`OML.HaiWalshABC]
  globs := #[.one `OML.HaiWalshABC]
  leanOptions := #[⟨`autoImplicit, true⟩]
