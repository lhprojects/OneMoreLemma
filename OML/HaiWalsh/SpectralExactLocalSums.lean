import OML.HaiWalsh.SpectralExactCost
import OML.HaiWalsh.SpectralPrimeSupport

/-! The precise upper and local lower inputs for the exact spectral profiles. -/

namespace HaiWalsh

open Real

/-- The remaining global spectral inequality with the three cost terms and
the normalized different fixed to their manuscript expressions. -/
def SpectralExactUpperBound (y z : ℕ) (v u : ℝ) (pivot : ℕ → ℝ) : Prop :=
  let a := spectralExactCoefficients spectralExactCost
  (∑ p ∈ spectralPrimeSupport y z, pivot p) - spectralScalarContactCost/2 -
    (log 1125/4)*(a.totalMass+2*a.secondOrderMass)/4 ≤
    a.heightMass/60 * log u + (∑ k ∈ spectralEmbeddings, a.mass k*(2/v)^((k : ℝ)/15))/2 +
      (spectralSameMarkCost+spectralReflectionCost)/2

/-- The exact upper bound and the normalized prime-wise pivot lower bounds
give the local sums in the spectral index inequality. -/
noncomputable def spectralExactLocalSums {y z : ℕ} {v u : ℝ} (pivot : ℕ → ℝ)
    (hlower : ∀ p : ℕ, p.Prime →
      SpectralPrimeLowerBound (spectralExactCoefficients spectralExactCost) y z p (pivot p))
    (hupper : SpectralExactUpperBound y z v u pivot) :
    SpectralLocalSums (spectralExactCoefficients spectralExactCost) y v z u :=
  SpectralLocalSums.ofPrimeBounds (spectralPrimeSupport_spec y z)
    (by change 0 ≤ spectralIntegratedDiscriminantGain
        linarith only [spectral_integrated_gain_enclosures.2.1])
    spectral_exact_coefficients_frobenius pivot
    (fun p hp => hlower p (prime_of_mem_spectralPrimeSupport hp))
    spectralScalarContactCost spectralSameMarkCost spectralReflectionCost spectral_exact_cost_identity
    hupper

end HaiWalsh
