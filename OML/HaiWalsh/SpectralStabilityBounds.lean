import OML.HaiWalsh.SpectralLocalSums

/-! The numerical comparisons proving stability of the spectral configuration. -/

namespace HaiWalsh

open Real

/-- The ramified differents at three and five contribute the stated total to the cost. -/
theorem spectral_different_sum :
    log 3/2 + 3*log 5/4 = log 1125/4 := by
  rw [← show (3 : ℝ)^2*5^3 = 1125 by norm_num,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num
  ring

/-- The Pell logarithmic bounds imply the unit-height bound used for the stability comparison. -/
theorem spectral_log_unit_for_stability {y v u : ℝ} (hy : 1 ≤ y)
    (hv : 47*log (2*y) ≤ log v)
    (hu : log u ≤ log v + log (2*y) + log (1+1/(2*y^2))) :
    log u ≤ (48/47)*log v + log (3/2) := by
  have hy₂ : 1 ≤ y^2 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hy 2
  have harg : 1+1/(2*y^2) ≤ (3/2 : ℝ) := by
    have hdenom : 0 < 2*y^2 := by positivity
    have hd : 1/(2*y^2) ≤ (1/2 : ℝ) := (div_le_iff₀ hdenom).mpr (by linarith)
    linarith
  have hlog := log_le_log (by positivity) harg
  linarith only [hu, hv, hlog]

/-- At the minimum Pell coefficient of the revised spectral proof, each single-flag
bound and the total mark mass are strictly below half the flag mass. The slope
comparison preserves both inequalities at all larger Pell coefficients. -/
theorem spectral_stability_mass_bounds {v u z W R : ℝ} (hv : 2^47 ≤ v) (hR : R < 10)
    (hu : log u ≤ (48/47)*log v + log (3/2)) (hz : log v/2 - 1/v ≤ log z)
    (hW : log z - log 3 - log 5/4 ≤ 2*W) :
    (log u/60 + log 2)/2 < W/2 ∧ R/4 < W/2 := by
  have hvLog := log_le_log (by norm_num : (0 : ℝ) < 2^47) hv
  rw [log_pow] at hvLog
  norm_num at hvLog
  have hvLog' : 32 ≤ log v := by
    linarith only [hvLog, log_two_gt_d9]
  have hvInv : 1/v ≤ 1 := (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hv)).mpr (by
    linarith only [hv, show (1 : ℝ) ≤ 2^47 by norm_num])
  have hlog3 : log 3 ≤ 2 := by linarith only [log_three_lt_d9]
  have hlog5 : log 5 ≤ 2 := by linarith only [log_five_lt_d9]
  have hlog2 : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  have hlogHalf : log (3/2) ≤ 1 := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have hW' : log v/8 - 7/8 ≤ W/2 := by
    linarith only [hz, hW, hvInv, hlog3, hlog5]
  constructor
  · linarith only [hW', hvLog', hu, hlogHalf, hlog2]
  · linarith only [hW', hvLog', hR]

end HaiWalsh
