import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The integral of an affine local gain against the spectral frequency measure. -/

namespace HaiWalsh

open Real Set

/-- An affine gain on a positive interval integrates against df/f² to the
logarithmic and reciprocal-length terms in Appendix C. -/
theorem spectral_affine_gain_integral (A B : ℝ) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    (∫ x in c..d, (A*x+B)/x^2) = A*log (d/c) + B*(c⁻¹-d⁻¹) := by
  let F : ℝ → ℝ := fun x => A*log x-B*x⁻¹
  have hn : ∀ x ∈ uIcc c d, x ≠ 0 := by
    rw [uIcc_of_le hcd]
    exact fun x hx => (hc.trans_le hx.1).ne'
  have hderiv (x : ℝ) (hx : x ∈ uIcc c d) : HasDerivAt F ((A*x+B)/x^2) x := by
    have H := ((hasDerivAt_log (hn x hx)).const_mul A).sub ((hasDerivAt_inv (hn x hx)).const_mul B)
    convert H using 1
    field_simp [hn x hx]
    ring
  have hcont : ContinuousOn (fun x : ℝ => (A*x+B)/x^2) (uIcc c d) := by
    refine ((continuous_const.mul continuous_id).add continuous_const).continuousOn.div
      (continuous_id.pow 2).continuousOn (fun x hx => pow_ne_zero 2 (hn x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    log_div (hc.trans_le hcd).ne' hc.ne']
  dsimp only [F]
  ring

end HaiWalsh
