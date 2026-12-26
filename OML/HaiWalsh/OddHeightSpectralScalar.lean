import OML.HaiWalsh.OddHeightSpectralProfile
import OML.HaiWalsh.SpectralExactCost

/-! The exact scalar contact formula for the rational frame of Appendix J. -/

namespace HaiWalsh

open Real

def oddHeightSpectralReciprocalProfile : List SpectralOrderInterval :=
  oddHeightSpectralProfile.map (fun I => ⟨I.upper⁻¹,I.lower⁻¹,I.order⟩)

noncomputable def oddHeightSpectralSameMarkCost : ℝ :=
  spectralSameMarkCostOfIntervals oddHeightSpectralReciprocalProfile

noncomputable def oddHeightSpectralReflectionCost : ℝ :=
  spectralReflectionCostOfIntervals oddHeightSpectralReciprocalProfile

def oddHeightSpectralOverlap (q : ℕ) : ℚ :=
  spectralScalarOverlapWeight oddHeightSpectralReciprocalProfile oddHeightSpectralReciprocalProfile q

theorem odd_height_spectral_overlap_eq :
    oddHeightSpectralOverlap 2 = 1669/1848 ∧
    oddHeightSpectralOverlap 3 = 221/1008 ∧
    oddHeightSpectralOverlap 4 = 1/48 := by
  norm_num [oddHeightSpectralOverlap, spectralScalarOverlapWeight, spectralScalarOverlap,
    oddHeightSpectralReciprocalProfile, oddHeightSpectralProfile, min_def, max_def]

theorem odd_height_spectral_overlap_zero {q : ℕ} (hq : 5 ≤ q) :
    oddHeightSpectralOverlap q = 0 := by
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℚ) < q := by linarith
  have hlo {I : SpectralOrderInterval} (hI : I ∈ oddHeightSpectralReciprocalProfile) :
      (5/16 : ℚ) ≤ I.lower := by
    simp [oddHeightSpectralReciprocalProfile, oddHeightSpectralProfile] at hI
    rcases hI with rfl | rfl | rfl <;> norm_num
  have hhi {I : SpectralOrderInterval} (hI : I ∈ oddHeightSpectralReciprocalProfile) :
      I.upper ≤ (4/3 : ℚ) := by
    simp [oddHeightSpectralReciprocalProfile, oddHeightSpectralProfile] at hI
    rcases hI with rfl | rfl | rfl <;> norm_num
  unfold oddHeightSpectralOverlap spectralScalarOverlapWeight
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hx
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hx
  have H₁ := mul_le_mul_of_nonneg_left hq' (show (0 : ℚ) ≤ 5/16 by norm_num)
  have H₂ := mul_le_mul_of_nonneg_right (hlo hI) hq₀.le
  have H₃ : J.upper/q ≤ I.lower := (div_le_iff₀ hq₀).mpr (by linarith only [hhi hJ,H₁,H₂])
  have H : spectralScalarOverlap I J q = 0 := by
    unfold spectralScalarOverlap
    exact max_eq_left (sub_nonpos.mpr
      ((min_le_right I.upper (J.upper/q)).trans (H₃.trans (le_max_left _ _))))
  rw [H, mul_zero]

/-- Only powers two and four of two, and the first power of three,
contribute to the rational-frame scalar cost. -/
noncomputable def oddHeightSpectralScalarCost : ℝ :=
  (oddHeightSpectralOverlap 2 : ℝ)*log 2+(oddHeightSpectralOverlap 3 : ℝ)*log 3+
    (oddHeightSpectralOverlap 4 : ℝ)*log 2

theorem odd_height_spectral_scalar_cost_lt : oddHeightSpectralScalarCost < 0.88132 := by
  obtain ⟨h₂,h₃,h₄⟩ := odd_height_spectral_overlap_eq
  unfold oddHeightSpectralScalarCost
  rw [h₂,h₃,h₄]
  norm_num
  linarith only [log_two_lt_d9,log_three_lt_d9]

end HaiWalsh
