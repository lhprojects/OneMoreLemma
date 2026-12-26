import OML.HaiWalsh.SpectralExactCost
import OML.HaiWalsh.OddSpectralExactCoefficients

/-! The exact combined cost for the Appendix G profile. -/

namespace HaiWalsh

open Real

/-- The Appendix G profile in the reciprocal frequency variable. -/
def oddSpectralReciprocalProfile (i : ℕ) : List SpectralOrderInterval :=
  (oddSpectralProfile i).map (fun I => ⟨I.upper⁻¹, I.lower⁻¹, I.order⟩)

noncomputable def oddSpectralSameMarkCost : ℝ :=
  ∑ i ∈ spectralEmbeddings, spectralSameMarkCostOfIntervals (oddSpectralReciprocalProfile i)

noncomputable def oddSpectralReflectionCost : ℝ :=
  ∑ i ∈ spectralEmbeddings, spectralReflectionCostOfIntervals (oddSpectralReciprocalProfile i)

def oddSpectralScalarPairWeight (p d i j : ℕ) : ℚ :=
  if (d = 0 → j < i ∧ (p = 3 ∨ p = 5)) ∧ p^d < 29 ∧
      (i % spectralScalarComponentModulus p = (p^d*j) % spectralScalarComponentModulus p ∨
        (i+p^d*j) % spectralScalarComponentModulus p = 0) then
    spectralScalarOverlapWeight (oddSpectralReciprocalProfile i) (oddSpectralReciprocalProfile j) (p^d)
  else 0

/-- The exact scalar cost, truncated at the prime-power shift cutoff. -/
noncomputable def oddSpectralScalarContactCost : ℝ :=
  ∑ p ∈ (Finset.range 29).filter Nat.Prime, log p/spectralScalarRamification p *
    (∑ d ∈ Finset.range 5, ∑ i ∈ spectralEmbeddings, ∑ j ∈ spectralEmbeddings,
      (oddSpectralScalarPairWeight p d i j : ℝ))

/-- The combined cost before any interval or scalar term is rounded. -/
noncomputable def oddSpectralExactCost : ℝ :=
  (oddSpectralSameMarkCost+oddSpectralReflectionCost+oddSpectralScalarContactCost)/2 +
    ((oddSpectralExactCoefficients 0).totalMass-2*(oddSpectralExactCoefficients 0).secondOrderMass)*
      log 1125/16

theorem odd_spectral_exact_cost_identity :
    (oddSpectralExactCoefficients oddSpectralExactCost).cost =
      (oddSpectralSameMarkCost+oddSpectralReflectionCost+oddSpectralScalarContactCost)/2 +
        ((oddSpectralExactCoefficients oddSpectralExactCost).totalMass-
          2*(oddSpectralExactCoefficients oddSpectralExactCost).secondOrderMass)*log 1125/16 := rfl

theorem odd_spectral_exact_cost_enclosures (h : oddSpectralExactCost < 1.589) :
    (oddSpectralExactCoefficients oddSpectralExactCost).OddEnclosures :=
  odd_spectral_exact_coefficients_enclosures h

end HaiWalsh
