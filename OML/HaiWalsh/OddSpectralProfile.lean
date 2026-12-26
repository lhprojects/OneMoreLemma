import OML.HaiWalsh.SpectralPairedSlots
import OML.HaiWalsh.SpectralFrobeniusGain

/-! The exact profile and paired schedule of Appendix G. -/

namespace HaiWalsh

open Real

/-- The rational order profile of Appendix G. -/
def oddSpectralProfile : ℕ → List SpectralOrderInterval
  | 1 => [⟨0.14,0.62,1⟩, ⟨0.62,3.38,2⟩, ⟨3.38,3.86,1⟩]
  | 7 => [⟨0.98,3.02,1⟩]
  | 11 => [⟨1.54,2.46,1⟩]
  | 13 => [⟨1.82,2.18,1⟩]
  | _ => []

def oddSpectralMass (i : ℕ) : ℚ :=
  ((oddSpectralProfile i).map (fun I => (I.order : ℚ)*I.reciprocalLength)).sum

def oddSpectralSecondMass : ℚ :=
  (((oddSpectralProfile 1).filter (fun I => I.order = 2)).map
    SpectralOrderInterval.reciprocalLength).sum

theorem odd_spectral_profile_mass_bounds {a : SpectralIndexCoefficients}
    (hm : ∀ i ∈ spectralEmbeddings, a.mass i = (oddSpectralMass i : ℝ))
    (h₂ : a.secondOrderMass = (oddSpectralSecondMass : ℝ)) :
    (∀ i ∈ spectralEmbeddings, 0 ≤ a.mass i) ∧
      (9.22369 < a.totalMass ∧ a.totalMass < 9.22370) ∧
      (16.87667 < a.heightMass ∧ a.heightMass < 16.87668) ∧
      (1.31704 < a.secondOrderMass ∧ a.secondOrderMass < 1.31705) := by
  have h1 := hm 1 (by decide)
  have h7 := hm 7 (by decide)
  have h11 := hm 11 (by decide)
  have h13 := hm 13 (by decide)
  constructor
  · intro i hi
    simp [spectralEmbeddings] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      norm_num [h1,h7,h11,h13,oddSpectralMass,oddSpectralProfile,SpectralOrderInterval.reciprocalLength]
  · norm_num [SpectralIndexCoefficients.totalMass, SpectralIndexCoefficients.heightMass,
      spectralEmbeddings,h1,h7,h11,h13,h₂,oddSpectralMass,oddSpectralProfile,
      oddSpectralSecondMass,SpectralOrderInterval.reciprocalLength]

/-- The three paired rows of the revised Appendix G profile. -/
def oddSpectralSlotPairs : List SpectralSlotPair :=
  [⟨2,1.96,3.38,1,2,7⟩, ⟨3,1.26,3.38,1,9,1⟩, ⟨5,0.70,3.10,1,5,1⟩]

theorem odd_spectral_pair_frequency_and_component {row : SpectralSlotPair}
    (hrow : row ∈ oddSpectralSlotPairs) :
    (∃ I ∈ oddSpectralProfile 1,
      I.order = 2 ∧ I.lower ≤ row.lower ∧ row.upper ≤ I.upper) ∧
    (∃ I ∈ oddSpectralProfile row.embedding,
      I.order = 1 ∧ I.lower ≤ row.lower*row.multiplier ∧ row.upper*row.multiplier ≤ I.upper) ∧
    ((row.embedding*row.denominator) % row.componentModulus = row.numerator % row.componentModulus ∨
      (row.embedding*row.denominator+row.numerator) % row.componentModulus = 0) := by
  simp only [oddSpectralSlotPairs, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl <;>
    norm_num [oddSpectralProfile, SpectralSlotPair.multiplier,
      SpectralSlotPair.componentModulus, List.exists_mem_cons_iff]

noncomputable def oddSpectralPairedGain (p : ℕ) : ℝ :=
  ((((oddSpectralSlotPairs.filter fun row => row.prime = p).map
    SpectralSlotPair.reciprocalSaving).sum : ℚ) : ℝ)*log p

theorem odd_spectral_paired_gain_enclosures :
    0.148 < oddSpectralPairedGain 2 ∧
    (0.273 < oddSpectralPairedGain 3 ∧ oddSpectralPairedGain 3 < 0.382) ∧
    (0.445 < oddSpectralPairedGain 5 ∧ oddSpectralPairedGain 5 < 0.493) := by
  norm_num [oddSpectralPairedGain, oddSpectralSlotPairs, SpectralSlotPair.reciprocalSaving,
    SpectralSlotPair.relativeRamification, SpectralSlotPair.multiplier, min_def]
  exact ⟨by linarith only [log_two_gt_d9],
    ⟨by linarith only [log_three_gt_d9], by linarith only [log_three_lt_d9]⟩,
    ⟨by linarith only [log_five_gt_d9], by linarith only [log_five_lt_d9]⟩⟩

noncomputable def oddSpectralFrobeniusGain : ℝ :=
  (oddSpectralMass 7 : ℝ)*log 7+(oddSpectralMass 11 : ℝ)*log 11+(oddSpectralMass 13 : ℝ)*log 13

theorem odd_spectral_frobenius_gain_lt : (2.156 : ℝ) < oddSpectralFrobeniusGain := by
  unfold oddSpectralFrobeniusGain
  apply lt_of_lt_of_le _ (spectral_frobenius_gain_lower_of_masses
    (by norm_num [oddSpectralMass,oddSpectralProfile,SpectralOrderInterval.reciprocalLength])
    (by norm_num [oddSpectralMass,oddSpectralProfile,SpectralOrderInterval.reciprocalLength])
    (by norm_num [oddSpectralMass,oddSpectralProfile,SpectralOrderInterval.reciprocalLength]))
  norm_num [oddSpectralMass,oddSpectralProfile,SpectralOrderInterval.reciprocalLength]

end HaiWalsh
