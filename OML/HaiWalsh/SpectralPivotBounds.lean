import OML.HaiWalsh.SpectralIndexCost

/-! The real inequalities used to combine the isolated local pivot bounds. -/

namespace HaiWalsh

open Real

/-- The order-one gain function before subtracting the flag cost. -/
noncomputable def spectralGainOne (f : ℝ) : ℝ :=
  min (f/2) (2-f/2)

/-- The order-two gain function before subtracting the derivative allowance. -/
noncomputable def spectralGainTwo (f : ℝ) : ℝ :=
  min f (min 1 (4-f))

/-- The isolated first pivot contributes the order-one gain at the ordinary flag weight. -/
theorem spectral_first_pivot_gain {c f q : ℝ} (hc : 0 ≤ c) (hq : c ≤ q) :
    c/2 * spectralGainOne f ≤ min (f*c/4) (q-f*c/4) := by
  unfold spectralGainOne
  have hn : 0 ≤ c/2 := by positivity
  apply le_min
  · have hh := mul_le_mul_of_nonneg_left (min_le_left (f/2) (2-f/2)) hn
    linarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left (min_le_right (f/2) (2-f/2)) hn
    linarith only [hh, hq]

/-- At the reduced flag weight the order-one gain is evaluated at the rescaled frequency. -/
theorem spectral_first_pivot_reduced_gain {c f q scale : ℝ} (hc : 0 ≤ c) (hq : c ≤ q) :
    c/2 * spectralGainOne (scale*f) ≤ min (f*(scale*c/2)/2) (q-f*(scale*c/2)/2) := by
  convert spectral_first_pivot_gain (f := scale*f) hc hq using 2 <;> ring

/-- The isolated sum of the first two pivots gives the order-two gain minus the
derivative allowance. -/
theorem spectral_second_pivot_gain {c f q d B : ℝ} (hc : 0 ≤ c) (hq : c ≤ q)
    (hB : 0 ≤ B) (hd : c/2-B ≤ d) :
    c/2 * spectralGainTwo f - B ≤ min (f*c/2) (min (2*q-f*c/2) d) := by
  unfold spectralGainTwo
  have hn : 0 ≤ c/2 := by positivity
  have hf := mul_le_mul_of_nonneg_left (min_le_left f (min 1 (4-f))) hn
  have h₁ := mul_le_mul_of_nonneg_left
    ((min_le_right f (min 1 (4-f))).trans (min_le_left 1 (4-f))) hn
  have h₄ := mul_le_mul_of_nonneg_left
    ((min_le_right f (min 1 (4-f))).trans (min_le_right 1 (4-f))) hn
  exact le_min (by linarith only [hf, hB])
    (le_min (by linarith only [h₄, hq, hB]) (by linarith only [h₁, hd]))

/-- The lower bound on the paired-slot saving after dividing out the measure rescaling. -/
theorem spectral_paired_slot_saving {ρ L B h : ℝ} (hL : 0 ≤ L)
    (hLB : L ≤ B) (hh : h ≤ B) :
    min 1 (1/ρ)*L ≤ B-h + min h (min 1 (1/ρ)*L) := by
  let S := min 1 (1/ρ)*L
  have hSB : S ≤ B := by
    change min 1 (1/ρ)*L ≤ B
    exact (show min 1 (1/ρ)*L ≤ L by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 (1/ρ)) hL).trans hLB
  change S ≤ B-h + min h S
  rcases le_total h S with h₁ | h₂
  · rw [min_eq_left h₁]
    linarith only [hSB]
  · rw [min_eq_right h₂]
    linarith only [hh]

/-- The improved loss bound at three exceeds the paired-slot saving. -/
theorem spectral_gain_three_from_contact {a : SpectralIndexCoefficients} (h : a.Enclosures)
    (h₃ : a.gainThree < 0.338) :
    a.gainThree < (a.secondOrderMass-a.gain/2)*log 3 := by
  have hbudget : (0.722 : ℝ) ≤ a.secondOrderMass-a.gain/2 :=
    by linarith only [h.secondOrderMass_gt, h.gain_lt]
  have hlog : (1 : ℝ) ≤ log 3 := by linarith only [log_three_gt_d9]
  have hh := mul_le_mul hbudget hlog (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hbudget])
  linarith only [hh, h₃]

/-- The improved loss bound at five exceeds the paired-slot saving. -/
theorem spectral_gain_five_from_contact {a : SpectralIndexCoefficients} (h : a.Enclosures)
    (h₅ : a.gainFive < 0.327) :
    a.gainFive < (3*a.secondOrderMass/8-a.gain/8)*log 5 := by
  have hbudget : (0.365 : ℝ) ≤ 3*a.secondOrderMass/8-a.gain/8 :=
    by linarith only [h.secondOrderMass_gt, h.gain_lt]
  have hlog : (1 : ℝ) ≤ log 5 := by linarith only [log_five_gt_d9]
  have hh := mul_le_mul hbudget hlog (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hbudget])
  linarith only [hh, h₅]

end HaiWalsh
