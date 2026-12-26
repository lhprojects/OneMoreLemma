import OML.HaiWalsh.SpectralGlobalLowerBound

/-! The canonical finite support for the prime-wise spectral proof. -/

namespace HaiWalsh

open Real

/-- All rational primes used in the sums, including the primes with fixed gains. -/
def spectralPrimeSupport (y z : ℕ) : Finset ℕ :=
  z.factorization.support ∪ ((y^2+1).factorization.support ∪
    (((y^2+1)*(y^2+2)).factorization.support ∪ {2,3,5,7,11,13}))

theorem spectralPrimeSupport_spec (y z : ℕ) :
    SpectralPrimeSupport y z (spectralPrimeSupport y z) where
  squareRoot _ hp := Finset.mem_union_left _ hp
  discriminant _ hp := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  discriminantProduct _ hp :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hp))
  smallPrimes _ hp :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hp))

theorem prime_of_mem_spectralPrimeSupport {y z p : ℕ}
    (hp : p ∈ spectralPrimeSupport y z) : p.Prime := by
  simp only [spectralPrimeSupport, Nat.support_factorization, Finset.mem_union] at hp
  rcases hp with hz | hD | hDD | hs
  · exact Nat.prime_of_mem_primeFactors hz
  · exact Nat.prime_of_mem_primeFactors hD
  · exact Nat.prime_of_mem_primeFactors hDD
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The summed lower bound only asks for local statements at rational primes. -/
theorem spectral_global_lower_bound_of_all_primes {a : SpectralIndexCoefficients}
    {y z : ℕ} (hD : 0 ≤ a.discriminantGain)
    (hJF : a.frobeniusGain = a.mass 7*log 7 + a.mass 11*log 11 + a.mass 13*log 13)
    (pivot : ℕ → ℝ) (hlocal : ∀ p : ℕ, p.Prime → SpectralPrimeLowerBound a y z p (pivot p)) :
    a.gain/2*log z + a.discriminantGain/8*log (((y^2+1 : ℕ) : ℝ)/10) +
      a.frobeniusGain + a.gainTwo + a.gainThree + a.gainFive -
      a.secondOrderMass*(spectralFirstCoefficientAllowance y - log 1125/4) ≤
      ∑ p ∈ spectralPrimeSupport y z, pivot p :=
  spectral_global_lower_bound_of_primes (spectralPrimeSupport_spec y z) hD hJF pivot
    (fun p hp => hlocal p (prime_of_mem_spectralPrimeSupport hp))

end HaiWalsh
