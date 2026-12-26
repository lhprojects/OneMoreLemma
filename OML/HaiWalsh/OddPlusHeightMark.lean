import OML.HaiWalsh.OddPlusHeightPreliminary
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The archimedean correction for the sixth-root mark of Appendix J. -/

namespace HaiWalsh

/-- The quotient of two root differences has the lower bound used in the
height calculation at an archimedean place. -/
theorem odd_plus_mark_norm_pow_lower {a r₁ r₂ t : ℂ} {L : ℝ}
    (h₁ : ‖r₁‖ < 2) (h₂ : ‖r₂‖ < 2) (hr : r₁ ≠ r₂)
    (ha : Real.exp L ≤ ‖a‖+2) (ht : t^6 = (a-r₁)/(r₂-r₁)) :
    (Real.exp L-4)/4 ≤ ‖t‖^6 := by
  have hn := norm_sub_norm_le a r₁
  have hd := norm_sub_le r₂ r₁
  have hD : 0 < ‖r₂-r₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr.symm)
  have hmul : ‖t‖^6*‖r₂-r₁‖ = ‖a-r₁‖ := by
    rw [← norm_pow, ht, norm_div, div_mul_cancel₀ _ hD.ne']
  have hp := mul_le_mul_of_nonneg_left (show ‖r₂-r₁‖ ≤ 4 by linarith)
    (pow_nonneg (norm_nonneg t) 6)
  linarith only [hn, h₁, ha, hmul, hp]

/-- At height at least 40, the archimedean Euclidean norm of the mark differs
from the logarithm of its coordinate norm by less than one thousandth. -/
theorem odd_plus_mark_archimedean_correction {t L : ℝ} (ht : 0 ≤ t) (hL : 40 ≤ L)
    (hpow : (Real.exp L-4)/4 ≤ t^6) :
    Real.log (1+t^2)/2 ≤ Real.log t+1/(2*t^2) ∧
      Real.log (1+t^2)/2 < Real.log t+0.001 := by
  have hlarge : (2 : ℝ)^30 < Real.exp L := by
    calc
      _ = Real.exp (30*Real.log 2) := by
        rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ < _ := Real.exp_lt_exp.mpr (by linarith only [Real.log_two_lt_d9, hL])
  have ht500 : 500 < t^2 := by
    by_contra! h
    have H := pow_le_pow_left₀ (sq_nonneg t) h 3
    rw [← pow_mul] at H
    norm_num at H hlarge
    linarith
  have ht₀ : 0 < t := by
    apply lt_of_le_of_ne ht
    rintro rfl
    norm_num at ht500
  have hsplit : 1+t^2 = t^2*(1+(t^2)⁻¹) := by field_simp; ring
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+(t^2)⁻¹ by positivity)
  have hfirst : Real.log (1+t^2)/2 ≤ Real.log t+1/(2*t^2) := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [show 1 / (2*t^2) = (t^2)⁻¹ / 2 by field_simp]
    norm_num
    linarith
  refine ⟨hfirst, hfirst.trans_lt ?_⟩
  apply add_lt_add_right
  rw [div_lt_iff₀ (by positivity : 0 < 2*t^2)]
  linarith

end HaiWalsh
