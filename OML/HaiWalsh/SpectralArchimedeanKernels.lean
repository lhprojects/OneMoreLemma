import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Endpoint formulas for the rectangular archimedean kernels. -/

namespace HaiWalsh

open Real Set MeasureTheory

/-- The antiderivative term in the archimedean formulas. Its value at zero is zero. -/
noncomputable def spectralLogPrimitive (x : ℝ) : ℝ := x*log x

theorem spectral_inverse_difference_rectangle {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, (|x-y|)⁻¹) =
      spectralLogPrimitive (d-a) + spectralLogPrimitive (c-b) -
        spectralLogPrimitive (d-b) - spectralLogPrimitive (c-a) := by
  have H (x : ℝ) (hx : x ∈ Ioo a b) :
      (∫ y in c..d, (|x-y|)⁻¹) = log (d-x)-log (c-x) := by
    have hxc : x < c := hx.2.trans_le hbc
    have hxd : x < d := hxc.trans_le hcd
    have hEq : (∫ y in c..d, (|x-y|)⁻¹) = ∫ y in c..d, (y-x)⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hcd]
      intro y hy
      change (|x-y|)⁻¹ = (y-x)⁻¹
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hxc.le.trans hy.1))]
    rw [hEq, intervalIntegral.integral_comp_sub_right (fun z : ℝ => z⁻¹) x,
      integral_inv_of_pos (sub_pos.mpr hxc) (sub_pos.mpr hxd),
      log_div (sub_pos.mpr hxd).ne' (sub_pos.mpr hxc).ne']
  have h1 (e : ℝ) : IntervalIntegrable (fun x => log (e-x)) volume a b := by
    convert (intervalIntegral.intervalIntegrable_log' (a := e-a) (b := e-b)).comp_sub_left e using 1 <;> ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hab H, intervalIntegral.integral_sub (h1 d) (h1 c),
    intervalIntegral.integral_comp_sub_left log d, intervalIntegral.integral_comp_sub_left log c,
    integral_log, integral_log]
  unfold spectralLogPrimitive
  ring

theorem spectral_inverse_sum_rectangle {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, (x+y)⁻¹) =
      spectralLogPrimitive (b+d) + spectralLogPrimitive (a+c) -
        spectralLogPrimitive (b+c) - spectralLogPrimitive (a+d) := by
  have H (x : ℝ) (hx : x ∈ Ioo a b) :
      (∫ y in c..d, (x+y)⁻¹) = log (x+d)-log (x+c) := by
    have hxc : 0 < x+c := add_pos (ha.trans hx.1) hc
    have hxd : 0 < x+d := add_pos (ha.trans hx.1) (hc.trans_le hcd)
    rw [intervalIntegral.integral_comp_add_left (fun z : ℝ => z⁻¹) x,
      integral_inv_of_pos hxc hxd, log_div hxd.ne' hxc.ne']
  have h1 (e : ℝ) : IntervalIntegrable (fun x => log (x+e)) volume a b := by
    convert (intervalIntegral.intervalIntegrable_log' (a := a+e) (b := b+e)).comp_add_right e using 1 <;> ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hab H, intervalIntegral.integral_sub (h1 d) (h1 c),
    intervalIntegral.integral_comp_add_right log d, intervalIntegral.integral_comp_add_right log c,
    integral_log, integral_log]
  unfold spectralLogPrimitive
  ring

end HaiWalsh
