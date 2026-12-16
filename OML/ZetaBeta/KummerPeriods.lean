module

public import OML.ZetaBeta.PrimeLogs
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OML.ZetaBeta.WeightOne
import OAI.NumberTheory.Transcendence.Shared.TatePi
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence

/-! Membership of the weight-one periods in the one-motive field. -/

public noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

theorem constants_mem [OneKummerTheory] (b : Bool) : constants b ∈ F1 := by
  apply logField_le_F1
  cases b with
  | false => exact Exponential.pi_mem_logField
  | true => simpa [constants, primeLog] using mem_logField (primeLog_mem_logSpace ⟨2, Nat.prime_two⟩)

theorem periods_mem [OneKummerTheory] (b : Bool) : periods b ∈ F1 := by
  have ht : tatePeriod ∈ F1 := (tatePeriod_mem_iff_pi F1).mpr (constants_mem false)
  cases b with
  | false => exact ht
  | true =>
    rw [periods, liOne_eq]
    exact F1.add_mem (F1.div_mem (F1.neg_mem (constants_mem true)) (by simp))
      (F1.div_mem ht (by simp))

end ZetaBeta
