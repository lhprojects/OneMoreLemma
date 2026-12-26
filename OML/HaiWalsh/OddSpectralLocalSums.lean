import OML.HaiWalsh.OddSpectralCutoffs
import OML.HaiWalsh.SpectralLocalSums
import OML.HaiWalsh.SpectralValuationContacts

/-! The contact product and cancellation of the power exponent in Appendix G. -/

namespace HaiWalsh

open Real

/-- The factorization in Appendix G holds over the coefficient ring of the
Pell unit, with the exponent kept arbitrary. -/
theorem odd_spectral_contact_product {K : Type*} [CommRing K] {x r a v z s D : K}
    {k : ℕ} (hr : r^2 = D) (ha : a^2 = D+1)
    (hx : x^2-1 = D*v^2) (hs : s^2 = 1) (hv : v = z^k+s) :
    let u := x+v*r
    (u-(s*r+a))*(u-(s*r-a)) = 2*r*u*z^k := by
  let u := x+v*r
  have hu : u^2-2*r*v*u = 1 := by
    change (x+v*r)^2-2*r*v*(x+v*r) = 1
    linear_combination hx-v^2*hr
  have hb : (s*r+a)*(s*r-a) = -1 := by
    linear_combination r^2*hs+hr-ha
  change (u-(s*r+a))*(u-(s*r-a)) = 2*r*u*z^k
  calc
    _ = u^2-2*s*r*u+(s*r+a)*(s*r-a) := by ring
    _ = _ := by
      rw [hb]
      linear_combination hu+2*r*u*hv

/-- The exponent in the local contact sum is the power exponent times the
square-root valuation. -/
theorem odd_spectral_contact_valuation_sum {K : Type*} [Ring K]
    (val : AddValuation K (WithTop ℝ)) {u b b' r z : K} {A B R Z : ℝ} {k : ℕ}
    (hprod : (u-b)*(u-b') = 2*r*u*z^k) (h₂ : val 2 = 0) (hu : val u = 0)
    (hr : val r = R) (hz : val z = Z) (hA : val (u-b) = A) (hB : val (u-b') = B) :
    A+B = R+(k : ℝ)*Z := by
  have H := congrArg val hprod
  rw [val.map_mul, hA, hB, val.map_mul, val.map_mul, val.map_mul, h₂, hu, hr,
    val.map_pow, hz, zero_add, add_zero, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_eq_coe, nsmul_eq_mul] at H
  exact H

theorem odd_spectral_log_power_lower {z v s : ℝ} {k : ℕ}
    (hv : 1 < v) (hs : s ≤ 1) (he : v = z^k+s) : log (v-1) ≤ (k : ℝ)*log z := by
  have H := log_le_log (sub_pos.mpr hv) (show v-1 ≤ z^k by linarith)
  rwa [log_pow] at H

/-- Appendix G uses exactly the local-sum argument for a square-root
parameter of (z^{k/2}), with zero discriminant gain. -/
abbrev OddSpectralLocalSums (a : SpectralIndexCoefficients) (y v z u : ℝ) (k : ℕ) :=
  SpectralLocalSums {a with discriminantGain := 0} y v (z^((k : ℝ)/2)) u

/-- The exponent is removed from the lower bound by the exact logarithmic
identity for the square-root parameter. -/
theorem odd_spectral_index_inequality_of_local_sums {a : SpectralIndexCoefficients}
    {y v z u : ℝ} {k : ℕ} (hy : 0 < y) (hv : 1 < v) (hz : 0 < z)
    (ha : a.OddEnclosures) (S : OddSpectralLocalSums a y v z u k)
    (hu : log u ≤ log v+log (2*y)+log (1+1/(2*y^2)))
    (hzk : log (v-1) ≤ (k : ℝ)*log z) : a.OddIndexInequality y v := by
  have hZ : log (v-1)/2 ≤ log (z^((k : ℝ)/2)) := by
    rw [log_rpow hz]
    linarith only [hzk]
  have hG : 0 ≤ a.gain := by linarith only [ha.gain_gt]
  have hH : 0 ≤ a.heightMass := by linarith only [ha.heightMass_gt]
  have H := spectral_index_inequality_of_local_sums (a := {a with discriminantGain := 0})
    hy hv hG (show (0 : ℝ) ≤ 0 by rfl) hH S hu hZ
  simpa only [SpectralIndexCoefficients.IndexInequality, SpectralIndexCoefficients.OddIndexInequality,
    SpectralIndexCoefficients.logCoefficient, SpectralIndexCoefficients.heightMass,
    SpectralIndexCoefficients.parameterCoefficient,
    SpectralIndexCoefficients.constantTerm, SpectralIndexCoefficients.error,
    SpectralIndexCoefficients.oddParameterCoefficient, SpectralIndexCoefficients.oddConstantTerm,
    zero_div, zero_mul, sub_zero, add_zero] using H

end HaiWalsh
