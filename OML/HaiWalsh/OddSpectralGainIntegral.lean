import OML.HaiWalsh.OddSpectralCoefficient
import OML.HaiWalsh.OddSpectralProfile
import OML.HaiWalsh.SpectralProfileIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact integration of the Appendix G gain profile. -/

namespace HaiWalsh

open Real Set MeasureTheory

private theorem odd_gain_two_profile_integral :
    (∫ x in (0.62 : ℝ)..3.38, oddSpectralGainTwo x/x^2) =
      log (200/93) + 1/2 - log (507/400) + 4*(3/8-50/169) := by
  let f := fun x : ℝ => oddSpectralGainTwo x/x^2
  have hint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    have hc : Continuous (fun x : ℝ => oddSpectralGainTwo x) := by unfold oddSpectralGainTwo; fun_prop
    exact (hc.continuousOn.div (continuous_id.pow 2).continuousOn (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact pow_ne_zero 2 (ha.trans_le hx.1).ne')).intervalIntegrable
  have h₁ : (∫ x in (0.62 : ℝ)..(4/3), f x) = log (200/93) := by
    have H := spectral_affine_gain_integral 1 0 (c := (0.62 : ℝ)) (d := 4/3) (by norm_num) (by norm_num)
    norm_num at H ⊢
    rw [← H]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    change oddSpectralGainTwo x/x^2 = x/x^2
    have h := hx.2
    simp only [oddSpectralGainTwo, min_eq_left (show (4/3 : ℝ) ≤ 4-x by linarith),
      min_eq_left h]
  have h₂ : (∫ x in (4/3 : ℝ)..(8/3), f x) = 1/2 := by
    have H := spectral_affine_gain_integral 0 (4/3) (c := (4/3 : ℝ)) (d := 8/3)
      (by norm_num) (by norm_num)
    norm_num at H
    rw [← H]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    change oddSpectralGainTwo x/x^2 = (4/3)/x^2
    have hlo := hx.1
    have hhi := hx.2
    simp only [oddSpectralGainTwo, min_eq_left (show (4/3 : ℝ) ≤ 4-x by linarith),
      min_eq_right hlo]
  have h₃ : (∫ x in (8/3 : ℝ)..3.38, f x) = -log (507/400)+4*(3/8-50/169) := by
    have H := spectral_affine_gain_integral (-1) 4 (c := (8/3 : ℝ)) (d := 3.38)
      (by norm_num) (by norm_num)
    norm_num at H ⊢
    convert H using 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    change oddSpectralGainTwo x/x^2 = (-x+4)/x^2
    have hlo := hx.1
    rw [oddSpectralGainTwo, min_eq_right (show 4-x ≤ 4/3 by linarith),
      min_eq_right (show 4-x ≤ x by linarith)]
    ring
  change (∫ x in (0.62 : ℝ)..(3.38 : ℝ), f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint (a := 0.62) (b := 4/3) (by norm_num) (by norm_num))
    (hint (a := 4/3) (b := 3.38) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hint (a := 4/3) (b := 8/3) (by norm_num) (by norm_num))
    (hint (a := 8/3) (b := 3.38) (by norm_num) (by norm_num)), h₁, h₂, h₃]
  ring

/-- The order profile integral for Appendix G. -/
noncomputable def oddSpectralIntegratedGain : ℝ :=
  (∑ i ∈ spectralEmbeddings, ((oddSpectralProfile i).map fun I =>
    if I.order = 1 then spectralGainOneIntegral 1 I.lower I.upper
    else ∫ f in (I.lower : ℝ)..(I.upper : ℝ), oddSpectralGainTwo f/f^2).sum) - 2*log 2

private theorem odd_gain_log_combination :
    log (400000000000000000000/398497426023254316759) =
      log (31/7)+2*log (200/93)-2*log (507/400)-log (193/169)+
      log (100/49)-log (151/100)+log (100/77)-log (123/100)+
      log (100/91)-log (109/100)-4*log 2 := by
  let P : List ℝ := [31/7,200/93,200/93,100/49,100/77,100/91]
  let Q : List ℝ := [507/400,507/400,193/169,151/100,123/100,109/100,2,2,2,2]
  have hP : ∀ x ∈ P, x ≠ 0 := by norm_num [P]
  have hQ : ∀ x ∈ Q, x ≠ 0 := by norm_num [Q]
  rw [show (400000000000000000000/398497426023254316759 : ℝ) = P.prod/Q.prod by
    norm_num [P,Q], log_div (List.prod_ne_zero (fun h => hP 0 h rfl))
      (List.prod_ne_zero (fun h => hQ 0 h rfl)), log_list_prod hP, log_list_prod hQ]
  simp only [P,Q,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem odd_spectral_integrated_gain_exact :
    oddSpectralIntegratedGain =
      98879740145/66031713969+log (400000000000000000000/398497426023254316759)/2 := by
  simp [oddSpectralIntegratedGain,spectralEmbeddings,oddSpectralProfile]
  rw [odd_gain_two_profile_integral,
    spectral_gain_one_integral_low (s := 1) (a := 0.14) (b := 0.62)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_high (s := 1) (a := 3.38) (b := 3.86)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 0.98) (b := 3.02)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 1.54) (b := 2.46)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 1.82) (b := 2.18)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    odd_gain_log_combination]
  norm_num
  ring

theorem odd_spectral_integrated_gain_enclosure :
    1.49934 < oddSpectralIntegratedGain ∧ oddSpectralIntegratedGain < 1.49935 := by
  let x : ℝ := 1502573976745683241/798497426023254316759
  have hx : (400000000000000000000/398497426023254316759 : ℝ) = (1+x)/(1-x) := by norm_num [x]
  have hlo := sum_range_le_log_div (x := x) (by norm_num [x]) (by norm_num [x]) 2
  have hhi := log_div_le_sum_range_add (x := x) (by norm_num [x]) (by norm_num [x]) 2
  rw [odd_spectral_integrated_gain_exact, hx]
  norm_num [Finset.sum_range_succ, x] at *
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

end HaiWalsh
