import OML.HaiWalsh.Pell
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-! The Pell quantities and elementary estimates used by Appendix C. -/

namespace HaiWalsh

open Real

/-- The positive Pell unit in the real embedding used by the spectral proof. -/
noncomputable def spectralPellUnit (x y v : ℝ) : ℝ :=
  x + v * √(y^2+1)

/-- The product identity for the two contact factors in Appendix C. -/
theorem spectral_contact_product {x y z s v : ℝ}
    (he : x^2-1 = (y^2+1)*v^2) (hv : v = z^2+s) (hs : s^2 = 1) :
    let r := √(y^2+1)
    let a := √(y^2+2)
    let u := spectralPellUnit x y v
    (u-(s*r+a))*(u-(s*r-a)) = 2*r*u*z^2 := by
  let r := √(y^2+1)
  let a := √(y^2+2)
  let u := spectralPellUnit x y v
  have hr : r^2 = y^2+1 := sq_sqrt (by positivity)
  have ha : a^2 = y^2+2 := sq_sqrt (by positivity)
  have hu : u^2-2*r*v*u = 1 := by
    change (x+v*r)^2-2*r*v*(x+v*r) = 1
    linear_combination he - v^2*hr
  have hb : (s*r+a)*(s*r-a) = -1 := by
    linear_combination r^2*hs + hr - ha
  change (u-(s*r+a))*(u-(s*r-a)) = 2*r*u*z^2
  calc
    _ = u^2 - 2*s*r*u + (s*r+a)*(s*r-a) := by ring
    _ = _ := by
      rw [hb]
      linear_combination hu + 2*r*u*hv

/-- The ratio estimate obtained by comparing each of the two square roots
with (y+1/(2y)). -/
theorem spectral_pell_unit_ratio {x y v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hv : 2*y ≤ v) (he : x^2-1 = (y^2+1)*v^2) :
    spectralPellUnit x y v / v ≤ 2*y+1/y := by
  have hvpos : 0 < v := (by positivity : 0 < 2*y).trans_le hv
  have hs : √(y^2+1+v⁻¹^2) = x/v := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    linarith only [he]
  have htarget : (y+1/(2*y))^2 = y^2+1+(1/(2*y))^2 := by
    field_simp
    ring
  have hmag : v⁻¹ ^ 2 ≤ (1/(2*y))^2 := by
    rw [one_div]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hv) 2
  have hw : √(y^2+1+v⁻¹^2) ≤ y+1/(2*y) :=
    sqrt_le_iff.mpr ⟨by positivity, by rw [htarget]; linarith only [hmag]⟩
  have hr : √(y^2+1) ≤ y+1/(2*y) :=
    sqrt_le_iff.mpr ⟨by positivity, by rw [htarget]; exact le_add_of_nonneg_right (by positivity)⟩
  unfold spectralPellUnit
  rw [add_div, mul_comm v, mul_div_cancel_right₀ _ (ne_of_gt hvpos), ← hs]
  have hsum : (y+1/(2*y))+(y+1/(2*y)) = 2*y+1/y := by
    field_simp
    ring
  rw [← hsum]
  exact add_le_add hw hr

/-- The bound on the logarithm of the Pell unit and both lower estimates on
the logarithm of the shifted square root. -/
theorem spectral_pell_log_bounds {x y z s v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hv : 2*y ≤ v) (hv₂ : 2 ≤ v)
    (he : x^2-1 = (y^2+1)*v^2) (hshift : v = z^2+s) (hs : s ≤ 1) :
    log (spectralPellUnit x y v) ≤ log v + log (2*y) + log (1+1/(2*y^2)) ∧
      log (v-1)/2 ≤ log z ∧ log v/2 - 1/v ≤ log z := by
  have hvpos : 0 < v := by linarith
  have hup : 0 < spectralPellUnit x y v := by unfold spectralPellUnit; positivity
  have hr := spectral_pell_unit_ratio hx hy hv he
  have hfactor : 2*y+1/y = 2*y*(1+1/(2*y^2)) := by
    field_simp
  have hupper := log_le_log hup ((div_le_iff₀ hvpos).mp hr)
  rw [hfactor, mul_comm _ v, log_mul (ne_of_gt hvpos) (by positivity),
    log_mul (by positivity) (by positivity), ← add_assoc] at hupper
  have hzlow : log (v-1)/2 ≤ log z := by
    have hh := log_le_log (by linarith : 0 < v-1) (show v-1 ≤ z^2 by linarith)
    rw [log_pow] at hh
    norm_num at hh
    linarith only [hh]
  refine ⟨hupper, hzlow, ?_⟩
  have hv₁ : 0 < v-1 := by linarith
  have hh : log v - log (v-1) ≤ 2/v := by
    rw [← log_div (ne_of_gt hvpos) (ne_of_gt hv₁)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    have heq : v/(v-1)-1 = 1/(v-1) := by field_simp; ring
    rw [heq]
    exact (div_le_div_iff₀ hv₁ hvpos).mpr (by linarith)
  rw [show 2/v = 2*(1/v) by ring] at hh
  linarith only [hh, hzlow]

end HaiWalsh
