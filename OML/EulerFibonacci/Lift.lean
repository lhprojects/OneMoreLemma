import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic

/-! # Lifting odd-denominator spans from their reductions modulo two -/

namespace EulerFibonacci

def twoPrime : Ideal ℤ := Ideal.span {(2 : ℤ)}

instance : twoPrime.IsPrime := by
  exact (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)

/-- The localization of the integers at the prime two. -/
abbrev OddDenominator := Localization.AtPrime twoPrime

theorem twoIdeal_eq_maximalIdeal :
    Ideal.span {(2 : OddDenominator)} = IsLocalRing.maximalIdeal OddDenominator := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := twoPrime)]
  change _ = Ideal.map (algebraMap ℤ OddDenominator) (Ideal.span {(2 : ℤ)})
  rw [Ideal.map_span, Set.image_singleton]
  norm_num

/-- The lifting step for a finitely generated Euler module in an ambient module.
The hypothesis says every element belongs to the row span modulo twice the module. -/
theorem eq_of_spans_mod_two {M : Type*} [AddCommGroup M] [Module OddDenominator M]
    {E H : Submodule OddDenominator M} (hE : E.FG) (hH : H ≤ E)
    (hmod : E ≤ H ⊔ Ideal.span {(2 : OddDenominator)} • E) : H = E := by
  apply le_antisymm hH
  apply Submodule.le_of_le_smul_of_le_jacobson_bot hE _ hmod
  rw [twoIdeal_eq_maximalIdeal, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]

end EulerFibonacci
