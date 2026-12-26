import OML.HaiWalsh.SpectralIndexCost

/-! The order profiles and reciprocal interval lengths of Appendix C. -/

namespace HaiWalsh

/-- An interval of positive order in the frequency variable. -/
structure SpectralOrderInterval where
  lower : ℚ
  upper : ℚ
  order : ℕ

namespace SpectralOrderInterval

/-- The measure df/f² of a frequency interval. -/
def reciprocalLength (I : SpectralOrderInterval) : ℚ :=
  I.lower⁻¹ - I.upper⁻¹

end SpectralOrderInterval

/-- The four order profiles in Appendix C, with exact rational endpoints. -/
def spectralOrderProfile : ℕ → List SpectralOrderInterval
  | 1 => [⟨0.135, 0.49, 1⟩, ⟨0.49, 1.49, 2⟩, ⟨1.49, 2.53, 1⟩,
      ⟨2.53, 3.49, 2⟩, ⟨3.49, 3.865, 1⟩]
  | 7 => [⟨0.945, 3.065, 1⟩]
  | 11 => [⟨1.485, 2.53, 1⟩]
  | 13 => [⟨1.755, 2.26, 1⟩]
  | _ => []

/-- The mass of a profile obtained by integrating the order on each interval. -/
def spectralProfileMass (k : ℕ) : ℚ :=
  ((spectralOrderProfile k).map fun I => (I.order : ℚ) * I.reciprocalLength).sum

/-- The measure of the order-two part of the identity profile. -/
def spectralSecondOrderMass : ℚ :=
  (((spectralOrderProfile 1).filter fun I => I.order = 2).map
    SpectralOrderInterval.reciprocalLength).sum

/-- The numerical mass bounds follow from the exact endpoints of Appendix C. -/
theorem spectral_profile_mass_bounds {a : SpectralIndexCoefficients}
    (hm : ∀ k ∈ spectralEmbeddings, a.mass k = (spectralProfileMass k : ℝ))
    (h₂ : a.secondOrderMass = (spectralSecondOrderMass : ℝ)) :
    (∀ k ∈ spectralEmbeddings, 0 ≤ a.mass k) ∧
      (9.76447 < a.totalMass ∧ a.totalMass < 9.76448) ∧
      (18.46540 < a.heightMass ∧ a.heightMass < 18.46541) ∧
      (1.47839 < a.secondOrderMass ∧ a.secondOrderMass < 1.47840) := by
  have h1 := hm 1 (by decide)
  have h7 := hm 7 (by decide)
  have h11 := hm 11 (by decide)
  have h13 := hm 13 (by decide)
  constructor
  · intro k hk
    simp [spectralEmbeddings] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      norm_num [h1, h7, h11, h13, spectralProfileMass, spectralOrderProfile,
        SpectralOrderInterval.reciprocalLength]
  · norm_num [SpectralIndexCoefficients.totalMass, SpectralIndexCoefficients.heightMass,
      spectralEmbeddings, h1, h7, h11, h13, h₂, spectralProfileMass, spectralSecondOrderMass,
      spectralOrderProfile, SpectralOrderInterval.reciprocalLength]

end HaiWalsh
