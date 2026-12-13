module

public import ZetaBetaQuick
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.EulerPi

/-! # Supplying all three inputs from the upstream proofs -/

public section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

theorem openAIResults : OpenAIResults :=
  ⟨OneKummerTheory.assembled, PolylogVelocityTheorem.assembled,
    Exponential.PiAndPrimeLogs.assembled⟩

theorem polylog_independent :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) polylogFamily :=
  Quick.polylog_independent openAIResults

end ZetaBeta
