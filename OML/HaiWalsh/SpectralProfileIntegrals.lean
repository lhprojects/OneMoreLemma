import OML.HaiWalsh.SpectralGainIntegral
import OML.HaiWalsh.SpectralPivotBounds

/-! Piecewise affine integration of the order-one and order-two gain functions. -/

namespace HaiWalsh

open Real Set

/-- The order-one gain on a frequency interval after scaling its argument. -/
noncomputable def spectralGainOneIntegral (s a b : ℝ) : ℝ :=
  ∫ x in a..b, spectralGainOne (s*x)/x^2

/-- The order-two gain on a frequency interval. -/
noncomputable def spectralGainTwoIntegral (a b : ℝ) : ℝ :=
  ∫ x in a..b, spectralGainTwo x/x^2

theorem spectral_gain_one_integral_low {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 2/s) :
    spectralGainOneIntegral s a b = s/2*log (b/a) := by
  unfold spectralGainOneIntegral
  have H := spectral_affine_gain_integral (s/2) 0 ha hab
  simp only [zero_mul, add_zero] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  change spectralGainOne (s*x)/x^2 = (s/2*x)/x^2
  have h := (le_div_iff₀ hs).mp (hx.2.trans hb)
  rw [spectralGainOne, min_eq_left (show s*x/2 ≤ 2-s*x/2 by linarith)]
  ring

theorem spectral_gain_one_integral_high {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b)
    (ha' : 2/s ≤ a) :
    spectralGainOneIntegral s a b = -(s/2)*log (b/a)+2*(a⁻¹-b⁻¹) := by
  unfold spectralGainOneIntegral
  rw [← spectral_affine_gain_integral (-(s/2)) 2 ha hab]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  change spectralGainOne (s*x)/x^2 = (-(s/2)*x+2)/x^2
  have h := (div_le_iff₀ hs).mp (ha'.trans hx.1)
  rw [spectralGainOne, min_eq_right (show 2-s*x/2 ≤ s*x/2 by linarith)]
  ring

theorem spectral_gain_one_integral_split {s a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    (ha' : a ≤ 2/s) (hb : 2/s ≤ b) :
    spectralGainOneIntegral s a b = s/2*log ((2/s)/a) -
      s/2*log (b/(2/s))+2*((2/s)⁻¹-b⁻¹) := by
  have hq : 0 < 2/s := by positivity
  have hcont {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
      IntervalIntegrable (fun x => spectralGainOne (s*x)/x^2) MeasureTheory.volume c d := by
    have H : ContinuousOn (fun x => spectralGainOne (s*x)/x^2) (uIcc c d) := by
      unfold spectralGainOne
      have hne (x : ℝ) (hx : x ∈ uIcc c d) : x ≠ 0 := by
        rw [uIcc_of_le hcd] at hx
        exact (hc.trans_le hx.1).ne'
      have hnum : Continuous (fun x : ℝ => min (s*x/2) (2-s*x/2)) := by fun_prop
      exact hnum.continuousOn.div (continuous_id.pow 2).continuousOn
        (fun x hx => pow_ne_zero 2 (hne x hx))
    exact H.intervalIntegrable
  have h := intervalIntegral.integral_add_adjacent_intervals (hcont ha ha') (hcont hq hb)
  change spectralGainOneIntegral s a (2/s) + spectralGainOneIntegral s (2/s) b =
    spectralGainOneIntegral s a b at h
  rw [← h, spectral_gain_one_integral_low hs ha ha' le_rfl,
    spectral_gain_one_integral_high hs hq hb le_rfl]
  ring

theorem spectral_gain_two_integral_low {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    spectralGainTwoIntegral a b = log (b/a) := by
  unfold spectralGainTwoIntegral
  rw [show log (b/a) = 1*log (b/a)+0*(a⁻¹-b⁻¹) by ring,
    ← spectral_affine_gain_integral 1 0 ha hab]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  change spectralGainTwo x/x^2 = (1*x+0)/x^2
  have hx1 := hx.2.trans hb
  rw [spectralGainTwo, min_eq_left (show (1 : ℝ) ≤ 4-x by linarith), min_eq_left hx1]
  ring

theorem spectral_gain_two_integral_middle {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    spectralGainTwoIntegral a b = a⁻¹-b⁻¹ := by
  unfold spectralGainTwoIntegral
  rw [show a⁻¹-b⁻¹ = 0*log (b/a)+1*(a⁻¹-b⁻¹) by ring,
    ← spectral_affine_gain_integral 0 1 (by linarith) hab]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  change spectralGainTwo x/x^2 = (0*x+1)/x^2
  have hx1 := ha.trans hx.1
  have hx3 := hx.2.trans hb
  rw [spectralGainTwo, min_eq_left (show (1 : ℝ) ≤ 4-x by linarith), min_eq_right hx1]
  ring

theorem spectral_gain_two_integral_high {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    spectralGainTwoIntegral a b = -log (b/a)+4*(a⁻¹-b⁻¹) := by
  unfold spectralGainTwoIntegral
  rw [show -log (b/a) = (-1)*log (b/a) by ring,
    ← spectral_affine_gain_integral (-1) 4 (by linarith) hab]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  change spectralGainTwo x/x^2 = ((-1)*x+4)/x^2
  have hx3 := ha.trans hx.1
  rw [spectralGainTwo, min_eq_right (show 4-x ≤ 1 by linarith),
    min_eq_right (show 4-x ≤ x by linarith)]
  ring

theorem spectral_gain_two_integral_add {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    spectralGainTwoIntegral a b + spectralGainTwoIntegral b c = spectralGainTwoIntegral a c := by
  have hcont {e f : ℝ} (he : 0 < e) (hef : e ≤ f) :
      IntervalIntegrable (fun x => spectralGainTwo x/x^2) MeasureTheory.volume e f := by
    have H : ContinuousOn (fun x => spectralGainTwo x/x^2) (uIcc e f) := by
      unfold spectralGainTwo
      have hne (x : ℝ) (hx : x ∈ uIcc e f) : x ≠ 0 := by
        rw [uIcc_of_le hef] at hx
        exact (he.trans_le hx.1).ne'
      have hnum : Continuous (fun x : ℝ => min x (min 1 (4-x))) := by fun_prop
      exact hnum.continuousOn.div (continuous_id.pow 2).continuousOn
        (fun x hx => pow_ne_zero 2 (hne x hx))
    exact H.intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals (hcont ha hab) (hcont (ha.trans_le hab) hbc)

end HaiWalsh
