import OML.HaiWalsh.SpectralPrimeSums
import OML.HaiWalsh.SpectralStabilityBounds

/-! The lower bound obtained by adding the normalized contributions at each prime. -/

namespace HaiWalsh

open Real

/-- A common finite support for the logarithmic sums. -/
structure SpectralPrimeSupport (y z : ℕ) (P : Finset ℕ) : Prop where
  squareRoot : z.factorization.support ⊆ P
  discriminant : (y^2+1).factorization.support ⊆ P
  discriminantProduct : ((y^2+1)*(y^2+2)).factorization.support ⊆ P
  smallPrimes : ({2,3,5,7,11,13} : Finset ℕ) ⊆ P

noncomputable def spectralFirstCoefficientPrimeAllowance (y p : ℕ) : ℝ :=
  spectralPrimeLog ((y^2+1)*(y^2+2)) p/2 +
    spectralPrimeCharge 2 (2*log 2) p +
    spectralPrimeCharge 3 (log 3) p +
    spectralPrimeCharge 5 (log 5) p

noncomputable def spectralDifferentPrime (p : ℕ) : ℝ :=
  spectralPrimeCharge 3 (log 3/2) p + spectralPrimeCharge 5 (3*log 5/4) p

noncomputable def spectralPrimeSavings (a : SpectralIndexCoefficients) (p : ℕ) : ℝ :=
  spectralPrimeCharge 2 a.gainTwo p + spectralPrimeCharge 3 a.gainThree p +
    spectralPrimeCharge 5 a.gainFive p + spectralPrimeCharge 7 (a.mass 7*log 7) p +
    spectralPrimeCharge 11 (a.mass 11*log 11) p + spectralPrimeCharge 13 (a.mass 13*log 13) p

/-- The asserted local lower bound for the weighted pivot above one rational prime. -/
def SpectralPrimeLowerBound
    (a : SpectralIndexCoefficients) (y z p : ℕ) (pivot : ℝ) : Prop :=
  a.gain/2*spectralPrimeLog z p +
    a.discriminantGain/8*spectralDiscriminantLog (y^2+1) p +
    spectralPrimeSavings a p -
      a.secondOrderMass*(spectralFirstCoefficientPrimeAllowance y p - spectralDifferentPrime p)
    ≤ pivot

theorem spectral_global_lower_bound_of_primes {a : SpectralIndexCoefficients}
    {y z : ℕ} {P : Finset ℕ} (hP : SpectralPrimeSupport y z P)
    (hD : 0 ≤ a.discriminantGain)
    (hJF : a.frobeniusGain = a.mass 7*log 7 + a.mass 11*log 11 + a.mass 13*log 13)
    (pivot : ℕ → ℝ) (hlocal : ∀ p ∈ P, SpectralPrimeLowerBound a y z p (pivot p)) :
    a.gain/2*log z + a.discriminantGain/8*log (((y^2+1 : ℕ) : ℝ)/10) +
      a.frobeniusGain + a.gainTwo + a.gainThree + a.gainFive -
      a.secondOrderMass*(spectralFirstCoefficientAllowance y - log 1125/4) ≤
      ∑ p ∈ P, pivot p := by
  have h2 : 2 ∈ P := hP.smallPrimes (by decide)
  have h3 : 3 ∈ P := hP.smallPrimes (by decide)
  have h5 : 5 ∈ P := hP.smallPrimes (by decide)
  have h7 : 7 ∈ P := hP.smallPrimes (by decide)
  have h11 : 11 ∈ P := hP.smallPrimes (by decide)
  have h13 : 13 ∈ P := hP.smallPrimes (by decide)
  have hallow : ∑ p ∈ P, spectralFirstCoefficientPrimeAllowance y p =
      spectralFirstCoefficientAllowance y := by
    simp only [spectralFirstCoefficientPrimeAllowance, Finset.sum_add_distrib,
      ← Finset.sum_div, sum_spectralPrimeLog _ hP.discriminantProduct,
      sum_spectralPrimeCharge h2, sum_spectralPrimeCharge h3, sum_spectralPrimeCharge h5]
    unfold spectralFirstCoefficientAllowance
    push_cast
    have hlog : log 15 = log 3 + log 5 := by
      rw [← show (3 : ℝ)*5 = 15 by norm_num, log_mul (by norm_num) (by norm_num)]
    rw [hlog]
    ring
  have hdifferent : ∑ p ∈ P, spectralDifferentPrime p = log 1125/4 := by
    simp only [spectralDifferentPrime, Finset.sum_add_distrib,
      sum_spectralPrimeCharge h3, sum_spectralPrimeCharge h5, spectral_different_sum]
  have hsavings : ∑ p ∈ P, spectralPrimeSavings a p =
      a.frobeniusGain + a.gainTwo + a.gainThree + a.gainFive := by
    simp only [spectralPrimeSavings, Finset.sum_add_distrib, sum_spectralPrimeCharge h2,
      sum_spectralPrimeCharge h3, sum_spectralPrimeCharge h5, sum_spectralPrimeCharge h7,
      sum_spectralPrimeCharge h11, sum_spectralPrimeCharge h13, hJF]
    ring
  simp only [SpectralPrimeLowerBound] at hlocal
  have H := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_spectralPrimeLog _ hP.squareRoot, hallow, hdifferent, hsavings] at H
  have HD := mul_le_mul_of_nonneg_left (spectral_discriminant_sum_lower y hP.discriminant h2 h5)
    (show 0 ≤ a.discriminantGain/8 by positivity)
  linarith only [H, HD]

/-- Assemble the local sums used by the index inequality from separate
prime-wise lower bounds and the summed upper bound and cost identity. -/
noncomputable def SpectralLocalSums.ofPrimeBounds {a : SpectralIndexCoefficients}
    {y z : ℕ} {v u : ℝ} {P : Finset ℕ} (hP : SpectralPrimeSupport y z P)
    (hD : 0 ≤ a.discriminantGain)
    (hJF : a.frobeniusGain = a.mass 7*log 7 + a.mass 11*log 11 + a.mass 13*log 13)
    (pivot : ℕ → ℝ) (hlocal : ∀ p ∈ P, SpectralPrimeLowerBound a y z p (pivot p))
    (scalarContact archimedeanDiagonal archimedeanReflection : ℝ)
    (hcost : a.cost = (archimedeanDiagonal+archimedeanReflection+scalarContact)/2 +
      (a.totalMass-2*a.secondOrderMass)*log 1125/16)
    (hupper : (∑ p ∈ P, pivot p) - scalarContact/2 -
      (log 1125/4)*(a.totalMass+2*a.secondOrderMass)/4 ≤
      a.heightMass/60 * log u + (∑ k ∈ spectralEmbeddings, a.mass k*(2/v)^((k : ℝ)/15))/2 +
      (archimedeanDiagonal+archimedeanReflection)/2) :
    SpectralLocalSums a y v z u where
  pivotSum := ∑ p ∈ P, pivot p
  scalarContact := scalarContact
  differentSum := log 1125/4
  archimedeanDiagonal := archimedeanDiagonal
  archimedeanReflection := archimedeanReflection
  different_eq := rfl
  cost_eq := hcost
  upper := hupper
  lower := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      spectral_global_lower_bound_of_primes hP hD hJF pivot hlocal

end HaiWalsh
