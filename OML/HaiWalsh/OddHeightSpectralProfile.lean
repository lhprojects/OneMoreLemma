import OML.HaiWalsh.SpectralProfileIntegrals
import OML.HaiWalsh.SpectralOrderMasses
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The exact single profile and the two integrated gains of Appendix J. -/

namespace HaiWalsh

open Real Set MeasureTheory

/-- The order profile for the rational frame in Appendix J. -/
def oddHeightSpectralProfile : List SpectralOrderInterval :=
  [⟨3/4,11/10,1⟩, ⟨11/10,14/5,2⟩, ⟨14/5,16/5,1⟩]

def oddHeightSpectralRationalMass : ℚ :=
  (oddHeightSpectralProfile.map (fun I => (I.order : ℚ)*I.reciprocalLength)).sum

def oddHeightSpectralSecondMass : ℚ :=
  ((oddHeightSpectralProfile.filter (fun I => I.order = 2)).map
    SpectralOrderInterval.reciprocalLength).sum

theorem odd_height_spectral_masses_exact :
    oddHeightSpectralRationalMass = 5813/3696 ∧ oddHeightSpectralSecondMass = 85/154 := by
  norm_num [oddHeightSpectralRationalMass,oddHeightSpectralSecondMass,oddHeightSpectralProfile,
    SpectralOrderInterval.reciprocalLength]

/-- The order-two gain with a variable middle plateau. -/
noncomputable def spectralPlateauGain (β f : ℝ) : ℝ :=
  min f (min β (4-f))

/-- The three affine pieces integrate exactly when both breakpoints
lie in the given positive interval. -/
theorem spectral_plateau_integral {β a b : ℝ} (ha : 0 < a) (haβ : a ≤ β)
    (hmid : β ≤ 4-β) (hb : 4-β ≤ b) :
    (∫ x in a..b, spectralPlateauGain β x/x^2) =
      log (β/a)+β*(β⁻¹-(4-β)⁻¹)-log (b/(4-β))+4*((4-β)⁻¹-b⁻¹) := by
  let f := fun x : ℝ => spectralPlateauGain β x/x^2
  have hβ : 0 < β := ha.trans_le haβ
  have hγ : 0 < 4-β := hβ.trans_le hmid
  have hint {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) : IntervalIntegrable f volume c d := by
    have H : Continuous (spectralPlateauGain β) := by unfold spectralPlateauGain; fun_prop
    exact (H.continuousOn.div (continuous_id.pow 2).continuousOn (fun x hx => by
      rw [uIcc_of_le hcd] at hx
      exact pow_ne_zero 2 (hc.trans_le hx.1).ne')).intervalIntegrable
  have h₁ : (∫ x in a..β, f x) = log (β/a) := by
    have H := spectral_affine_gain_integral 1 0 ha haβ
    simp only [one_mul, zero_mul, add_zero] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le haβ]
    intro x hx
    change spectralPlateauGain β x/x^2 = x/x^2
    have h := hx.2
    rw [spectralPlateauGain, min_eq_left (show β ≤ 4-x by linarith), min_eq_left h]
  have h₂ : (∫ x in β..(4-β), f x) = β*(β⁻¹-(4-β)⁻¹) := by
    have H := spectral_affine_gain_integral 0 β hβ hmid
    simp only [zero_mul, zero_add] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hmid]
    intro x hx
    change spectralPlateauGain β x/x^2 = β/x^2
    rw [spectralPlateauGain, min_eq_left (show β ≤ 4-x by linarith only [hx.2]), min_eq_right hx.1]
  have h₃ : (∫ x in (4-β)..b, f x) = -log (b/(4-β))+4*((4-β)⁻¹-b⁻¹) := by
    have H := spectral_affine_gain_integral (-1) 4 hγ hb
    simp only [neg_one_mul] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    intro x hx
    change spectralPlateauGain β x/x^2 = (-x+4)/x^2
    have h := hx.1
    rw [spectralPlateauGain, min_eq_right (show 4-x ≤ β by linarith),
      min_eq_right (show 4-x ≤ x by linarith)]
    ring
  change (∫ x in a..b, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint ha haβ) (hint hβ (hmid.trans hb)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint hβ hmid) (hint hγ hb), h₁, h₂, h₃]
  ring

/-- The integrated gain before subtracting the explicit flag cost. -/
noncomputable def oddHeightSpectralGain (β : ℝ) : ℝ :=
  (((oddHeightSpectralProfile.map (fun I =>
      if I.order = 1 then spectralGainOneIntegral 1 I.lower I.upper
      else ∫ f in (I.lower : ℝ)..(I.upper : ℝ), spectralPlateauGain β f/f^2)).sum)/2)-log 2/4

private theorem odd_height_combine_logs_five :
    log (384/385) = log (22/15)+2*log (16/11)-2*log (7/6)-log (8/7)-log 2 := by
  let P : List ℝ := [22/15,16/11,16/11]
  let Q : List ℝ := [7/6,7/6,8/7,2]
  have hP : ∀ x ∈ P, x ≠ 0 := by norm_num [P]
  have hQ : ∀ x ∈ Q, x ≠ 0 := by norm_num [Q]
  rw [show (384/385 : ℝ) = P.prod/Q.prod by norm_num [P,Q],
    log_div (List.prod_ne_zero (fun h => hP 0 h rfl)) (List.prod_ne_zero (fun h => hQ 0 h rfl)),
    log_list_prod hP, log_list_prod hQ]
  simp only [P,Q,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem odd_height_combine_logs_large :
    log (192000/184877) = log (22/15)+2*log (120/77)-2*log (49/40)-log (8/7)-log 2 := by
  let P : List ℝ := [22/15,120/77,120/77]
  let Q : List ℝ := [49/40,49/40,8/7,2]
  have hP : ∀ x ∈ P, x ≠ 0 := by norm_num [P]
  have hQ : ∀ x ∈ Q, x ≠ 0 := by norm_num [Q]
  rw [show (192000/184877 : ℝ) = P.prod/Q.prod by norm_num [P,Q],
    log_div (List.prod_ne_zero (fun h => hP 0 h rfl)) (List.prod_ne_zero (fun h => hQ 0 h rfl)),
    log_list_prod hP, log_list_prod hQ]
  simp only [P,Q,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem odd_height_spectral_gain_five_exact :
    oddHeightSpectralGain (8/5) = 37/112+log (384/385)/4 := by
  simp [oddHeightSpectralGain,oddHeightSpectralProfile]
  rw [spectral_gain_one_integral_low (s := 1) (a := 3/4) (b := 11/10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_high (s := 1) (a := 14/5) (b := 16/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_plateau_integral (β := 8/5) (a := 11/10) (b := 14/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    odd_height_combine_logs_five]
  norm_num
  ring

theorem odd_height_spectral_gain_large_exact :
    oddHeightSpectralGain (12/7) = 37/112+log (192000/184877)/4 := by
  simp [oddHeightSpectralGain,oddHeightSpectralProfile]
  rw [spectral_gain_one_integral_low (s := 1) (a := 3/4) (b := 11/10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_high (s := 1) (a := 14/5) (b := 16/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_plateau_integral (β := 12/7) (a := 11/10) (b := 14/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    odd_height_combine_logs_large]
  norm_num
  ring

theorem odd_height_spectral_gain_enclosures :
    (0.32970 < oddHeightSpectralGain (8/5) ∧ oddHeightSpectralGain (8/5) < 0.32971) ∧
    (0.33980 < oddHeightSpectralGain (12/7) ∧ oddHeightSpectralGain (12/7) < 0.33981) := by
  let x : ℝ := 1/769
  let y : ℝ := 7123/376877
  have hx : (384/385 : ℝ) = ((1+x)/(1-x))⁻¹ := by norm_num [x]
  have hy : (192000/184877 : ℝ) = (1+y)/(1-y) := by norm_num [y]
  have hxl := sum_range_le_log_div (x := x) (by norm_num [x]) (by norm_num [x]) 2
  have hxu := log_div_le_sum_range_add (x := x) (by norm_num [x]) (by norm_num [x]) 2
  have hyl := sum_range_le_log_div (x := y) (by norm_num [y]) (by norm_num [y]) 2
  have hyu := log_div_le_sum_range_add (x := y) (by norm_num [y]) (by norm_num [y]) 2
  rw [odd_height_spectral_gain_five_exact, odd_height_spectral_gain_large_exact, hx, hy, log_inv]
  norm_num [Finset.sum_range_succ, x, y] at *
  exact ⟨⟨by linarith only [hxu], by linarith only [hxl]⟩,
    ⟨by linarith only [hyl], by linarith only [hyu]⟩⟩

end HaiWalsh
