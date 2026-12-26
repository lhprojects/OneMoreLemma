import OML.HaiWalsh.IndexTwoCubicDiscriminant
import OML.HaiWalsh.OddHeightSpectralPivots

/-! The discriminant constant of Appendix J at degree three. -/

namespace HaiWalsh

open Real Polynomial

theorem shiftedPellCurve_two_discriminant : (shiftedPellCurve 2).discr = -59 := by
  convert IndexTwoCubic.definingPolynomial_discr using 2
  simp [shiftedPellCurve, rungePellPolynomial, IndexTwoCubic.definingPolynomial]
  ring

theorem odd_height_discriminant_allowance_two : oddHeightDiscriminantAllowance 2 < 2.61 := by
  have H := log_le_sub_one_of_pos (show (0 : ℝ) < 59/64 by norm_num)
  rw [log_div (by norm_num) (by norm_num),
    show (64 : ℝ) = 2^6 by norm_num, log_pow] at H
  norm_num [oddHeightDiscriminantAllowance, shiftedPellCurve_two_discriminant] at H ⊢
  linarith only [H, log_two_lt_d9]

theorem odd_height_discriminant_bounds_of_other_indices
    (h : ∀ m : ℕ, 3 ≤ m → m ≤ 16 → oddHeightDiscriminantAllowance m < 8.24) :
    OddHeightDiscriminantBounds := by
  intro m hm hm'
  refine ⟨?_, fun he => he ▸ odd_height_discriminant_allowance_two⟩
  by_cases he : m = 2
  · rw [he]
    linarith only [odd_height_discriminant_allowance_two]
  · exact h m (by omega) hm'

/-- The pointwise frame data and the remaining discriminant bounds give
all of the explicit odd-power height cutoffs in the manuscript. -/
theorem odd_plus_height_spectral_data_of_pointwise_frame
    (hΔ : ∀ m : ℕ, 3 ≤ m → m ≤ 16 → oddHeightDiscriminantAllowance m < 8.24)
    (hframe : HasOddHeightPointwiseFrame) : OddPlusHeightSpectralData :=
  odd_plus_height_spectral_data_of_exact_frame (odd_height_discriminant_bounds_of_other_indices hΔ)
    (has_odd_height_exact_frame_of_pointwise hframe)

end HaiWalsh
