import OML.HaiWalsh.OddSpectralCutoffs
import OML.HaiWalsh.OddSpectralGainIntegral

/-! The exact coefficient record for the Appendix G spectrum. -/

namespace HaiWalsh

/-- All spectral coefficients in Appendix G aside from the combined cost
are fixed by the exact profiles and schedules. -/
noncomputable def oddSpectralExactCoefficients (cost : ℝ) : SpectralIndexCoefficients where
  mass i := oddSpectralMass i
  gain := oddSpectralIntegratedGain
  discriminantGain := 0
  secondOrderMass := oddSpectralSecondMass
  cost := cost
  frobeniusGain := oddSpectralFrobeniusGain
  gainTwo := oddSpectralPairedGain 2
  gainThree := oddSpectralPairedGain 3
  gainFive := oddSpectralPairedGain 5

theorem odd_spectral_exact_coefficients_enclosures {cost : ℝ} (hcost : cost < 1.589) :
    (oddSpectralExactCoefficients cost).OddEnclosures := by
  obtain ⟨hm, hR, hH, hR₂⟩ :=
    odd_spectral_profile_mass_bounds (a := oddSpectralExactCoefficients cost) (fun _ _ => rfl) rfl
  obtain ⟨hG, hG'⟩ := odd_spectral_integrated_gain_enclosure
  obtain ⟨h₂, h₃, h₅⟩ := odd_spectral_paired_gain_enclosures
  exact ⟨hm, hR.1, hR.2, hH.1, hH.2, hR₂.1, hR₂.2, hG, hG', h₂,
    h₃.1, h₃.2, h₅.1, h₅.2, odd_spectral_frobenius_gain_lt, hcost⟩

end HaiWalsh
