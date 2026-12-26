import OML.HaiWalsh.ShortSpectralCutoffs
import OML.HaiWalsh.SpectralFrobeniusGain
import OML.HaiWalsh.SpectralPairedSlots
import OML.HaiWalsh.SpectralProfileGains

/-! The cutoff enclosures for the exact profiles and paired-slot gains. -/

namespace HaiWalsh

open Real

/-- The coefficient record obtained from the manuscript's profiles and the
combined cost. -/
noncomputable def spectralExactCoefficients (cost : ℝ) : SpectralIndexCoefficients where
  mass k := spectralProfileMass k
  gain := spectralIntegratedGain
  discriminantGain := spectralIntegratedDiscriminantGain
  secondOrderMass := spectralSecondOrderMass
  cost := cost
  frobeniusGain :=
    (spectralProfileMass 7 : ℝ)*log 7 + (spectralProfileMass 11 : ℝ)*log 11 +
      (spectralProfileMass 13 : ℝ)*log 13
  gainTwo := spectralPairedGain 2
  gainThree := spectralPairedGain 3
  gainFive := spectralPairedGain 5

theorem spectral_exact_coefficients_frobenius {cost : ℝ} :
    (spectralExactCoefficients cost).frobeniusGain =
      (spectralExactCoefficients cost).mass 7*log 7 +
      (spectralExactCoefficients cost).mass 11*log 11 +
      (spectralExactCoefficients cost).mass 13*log 13 := rfl

theorem spectral_exact_coefficients_paired_upper {cost : ℝ} :
    (spectralExactCoefficients cost).gainThree < 0.338 ∧
      (spectralExactCoefficients cost).gainFive < 0.327 :=
  ⟨spectral_paired_gain_enclosures.2.1.2, spectral_paired_gain_enclosures.2.2.2⟩

theorem spectral_exact_coefficients_short_enclosures {cost : ℝ} (hcost : cost < 1.559) :
    (spectralExactCoefficients cost).ShortSieveEnclosures := by
  obtain ⟨hm, hR, hH, hR₂⟩ := spectral_profile_mass_bounds
    (a := spectralExactCoefficients cost) (fun _ _ => rfl) rfl
  obtain ⟨hG, hGD⟩ := spectral_integrated_gain_enclosures
  obtain ⟨h₂, h₃, h₅⟩ := spectral_paired_gain_enclosures
  refine ⟨⟨hm, ?_, hG.1, hG.2, hGD.1, hGD.2, hR₂.1, hR₂.2, hH.1, hH.2,
    ?_, spectral_frobenius_gain_lower, h₂.1, h₃.1, h₅.1⟩, hcost⟩
  · linarith only [hR.2]
  · change cost < 1.575
    linarith only [hcost]

end HaiWalsh
