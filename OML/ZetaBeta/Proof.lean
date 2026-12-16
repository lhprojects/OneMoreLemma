module

public import OML.ZetaBeta.Quick
public import OML.ZetaBeta.PeriodAction
public import OML.ZetaBeta.KummerPeriods
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.EulerPi

/-! # Supplying all three inputs from the upstream proofs -/

public section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

theorem polylogs_over_F1 (h : PolylogVelocityTheorem) :
    AlgebraicIndependent F1 (fun j : ℕ => polylog (j + 2) Complex.I) :=
  polylogs_over_field (derivation_at_i h)

theorem openAIResults : OpenAIResults := by
  let : OneKummerTheory := OneKummerTheory.assembled
  have hK : weightOnePeriodField ≤ F1 :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨b, rfl⟩; exact periods_mem b)
  refine ⟨?_, Exponential.PiAndPrimeLogs.assembled⟩
  intro k hk
  obtain ⟨D, hD, hformula⟩ := derivation_at_i PolylogVelocityTheorem.assembled k hk
  exact ⟨D, hK.trans hD, hformula⟩

theorem polylog_independent :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) polylogFamily :=
  Quick.polylog_independent openAIResults

end ZetaBeta
