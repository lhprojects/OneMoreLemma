import OML.HaiWalsh.SpectralOrderMasses
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A rational lower bound for the integrated Frobenius gain. -/

namespace HaiWalsh

open Real

private theorem spectral_log_seven_lb : (1.94590 : ℝ) < log 7 := by
  have H := sum_range_le_log_div (x := (3 : ℝ)/11) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at H
  have hlog : log (7/4 : ℝ) = log 7-2*log 2 := by
    rw [log_div (by norm_num) (by norm_num), ← show (2 : ℝ)^2 = 4 by norm_num, log_pow]
    norm_num
  rw [hlog] at H
  linarith only [H, log_two_gt_d9]

private theorem spectral_log_eleven_lb : (2.39789 : ℝ) < log 11 := by
  have H := sum_range_le_log_div (x := (3 : ℝ)/19) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at H
  have hlog : log (11/8 : ℝ) = log 11-3*log 2 := by
    rw [log_div (by norm_num) (by norm_num), ← show (2 : ℝ)^3 = 8 by norm_num, log_pow]
    norm_num
  rw [hlog] at H
  linarith only [H, log_two_gt_d9]

private theorem spectral_log_thirteen_lb : (2.56494 : ℝ) < log 13 := by
  have H := sum_range_le_log_div (x := (5 : ℝ)/21) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at H
  have hlog : log (13/8 : ℝ) = log 13-3*log 2 := by
    rw [log_div (by norm_num) (by norm_num), ← show (2 : ℝ)^3 = 8 by norm_num, log_pow]
    norm_num
  rw [hlog] at H
  linarith only [H, log_two_gt_d9]


/-- The same prime logarithm lower bounds apply to any nonnegative profile masses. -/
theorem spectral_frobenius_gain_lower_of_masses {R7 R11 R13 : ℝ}
    (h7 : 0 ≤ R7) (h11 : 0 ≤ R11) (h13 : 0 ≤ R13) :
    R7*1.94590+R11*2.39789+R13*2.56494 ≤ R7*log 7+R11*log 11+R13*log 13 := by
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left spectral_log_seven_lb.le h7)
      (mul_le_mul_of_nonneg_left spectral_log_eleven_lb.le h11))
    (mul_le_mul_of_nonneg_left spectral_log_thirteen_lb.le h13)

theorem spectral_frobenius_gain_lower :
    (2.417 : ℝ) < (spectralProfileMass 7 : ℝ)*log 7 +
      (spectralProfileMass 11 : ℝ)*log 11 + (spectralProfileMass 13 : ℝ)*log 13 := by
  norm_num [spectralProfileMass, spectralOrderProfile, SpectralOrderInterval.reciprocalLength]
  linarith only [spectral_log_seven_lb, spectral_log_eleven_lb, spectral_log_thirteen_lb]

end HaiWalsh
