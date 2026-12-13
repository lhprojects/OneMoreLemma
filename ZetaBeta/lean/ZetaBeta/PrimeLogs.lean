module

public import ZetaBeta.Values
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.Exponential.Headline
import ZetaBeta.WeightOne
import OAI.NumberTheory.Transcendence.Shared.TatePi
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import OAI.NumberTheory.Transcendence.Fields.Pair

/-! # Weight-one independence and membership in the one-motive period field -/

public noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩

theorem constants_independent (h : Exponential.PiAndPrimeLogs) :
    AlgebraicIndependent qbar constants := by
  let f : Bool → Option Nat.Primes := fun b => cond b (some two) none
  have hf : Function.Injective f := by rintro (_ | _) (_ | _) <;> simp [f]
  unfold Exponential.PiAndPrimeLogs at h
  convert h.comp f hf using 1
  funext b
  cases b <;> simp [Function.comp, constants, f, two, Option.elim]

theorem constants_mem [OneKummerTheory] (b : Bool) : constants b ∈ F1 := by
  apply logField_le_F1
  cases b with
  | false => exact Exponential.pi_mem_logField
  | true => simpa [constants, primeLog, two] using mem_logField (primeLog_mem_logSpace two)

theorem periods_independent (h : Exponential.PiAndPrimeLogs) :
    AlgebraicIndependent qbar periods := by
  apply (constants_independent h).replace_of_finite
  let K := IntermediateField.adjoin qbar (Set.range periods)
  have ht : tatePeriod ∈ K := IntermediateField.subset_adjoin qbar _ ⟨false, rfl⟩
  have hl : liOne ∈ K := IntermediateField.subset_adjoin qbar _ ⟨true, rfl⟩
  have hm : ∀ b, constants b ∈ K := by
    intro b
    cases b with
    | false => exact (tatePeriod_mem_iff_pi K).mp ht
    | true =>
      change (Real.log 2 : ℂ) ∈ K
      rw [show (Real.log 2 : ℂ) = 2 * (tatePeriod / 8 - liOne) by rw [liOne_eq]; ring]
      exact K.mul_mem (by simp) (K.sub_mem (K.div_mem ht (by simp)) hl)
  exact fun b => isAlgebraic_algebraMap (R := K) (A := ℂ) ⟨_, hm b⟩

theorem periods_mem [OneKummerTheory] (b : Bool) : periods b ∈ F1 := by
  have ht : tatePeriod ∈ F1 := (tatePeriod_mem_iff_pi F1).mpr (constants_mem false)
  cases b with
  | false => exact ht
  | true =>
    rw [periods, liOne_eq]
    exact F1.add_mem (F1.div_mem (F1.neg_mem (constants_mem true)) (by simp))
      (F1.div_mem ht (by simp))

end ZetaBeta
