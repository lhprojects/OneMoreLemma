import OML.HaiWalsh.SpectralProfileIntegrals
import OML.HaiWalsh.SpectralOrderMasses
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact evaluations and bounds for the two integrated profile gains. -/

namespace HaiWalsh

open Real

/-- The order profile integral for the ordinary flag, including its cost. -/
noncomputable def spectralIntegratedGain : ℝ :=
  (∑ k ∈ spectralEmbeddings, ((spectralOrderProfile k).map fun I =>
    if I.order = 1 then spectralGainOneIntegral 1 I.lower I.upper
    else spectralGainTwoIntegral I.lower I.upper).sum) - 2*log 2

/-- The rescaled order-one profile integral, including the rescaled flag cost. -/
noncomputable def spectralIntegratedDiscriminantGain : ℝ :=
  (∑ k ∈ spectralEmbeddings, ((spectralOrderProfile k).map fun I =>
    if I.order = 1 then spectralGainOneIntegral (7/8) I.lower I.upper else 0).sum) -
      2*(7/8)*log 2

private theorem spectral_gain_two_first_profile :
    spectralGainTwoIntegral 0.49 1.49 = log (100/49)+1-(100/149) := by
  rw [← spectral_gain_two_integral_add (b := 1) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_two_integral_low (by norm_num) (by norm_num) le_rfl,
    spectral_gain_two_integral_middle le_rfl (by norm_num) (by norm_num)]
  norm_num
  ring

private theorem spectral_gain_two_second_profile :
    spectralGainTwoIntegral 2.53 3.49 =
      100/253-1/3-log (349/300)+4*(1/3-100/349) := by
  rw [← spectral_gain_two_integral_add (b := 3) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_two_integral_middle (by norm_num) (by norm_num) le_rfl,
    spectral_gain_two_integral_high le_rfl (by norm_num)]
  norm_num
  ring

private theorem spectral_gain_log_combination :
    log (512000000000000000000000000/516195072277266598647063633) =
      log (98/27)+2*log (100/49)+log (200/149)-log (253/200)
        -2*log (349/300)-log (773/698)+log (400/189)-log (613/400)
        +log (400/297)-log (253/200)+log (400/351)-log (113/100)-4*log 2 := by
  let P : List ℝ := [98/27,100/49,100/49,200/149,400/189,400/297,400/351]
  let Q : List ℝ := [253/200,349/300,349/300,773/698,613/400,253/200,113/100,2,2,2,2]
  have hP : ∀ x ∈ P, x ≠ 0 := by norm_num [P]
  have hQ : ∀ x ∈ Q, x ≠ 0 := by norm_num [Q]
  rw [show (512000000000000000000000000/516195072277266598647063633 : ℝ) = P.prod/Q.prod by
    norm_num [P,Q], log_div (List.prod_ne_zero (fun h => hP 0 h rfl)) (List.prod_ne_zero (fun h => hQ 0 h rfl)),
    log_list_prod hP, log_list_prod hQ]
  simp only [P,Q,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem spectral_discriminant_log_combination :
    log (5293144539136000000000000/5772295734317381393193069) =
      log (98/27)+log (1600/1043)-log (1771/1600)-log (773/698)
        +log (3200/1323)-log (4291/3200)+log (3200/2079)-log (1771/1600)
        +log (452/351)-4*log 2 := by
  let P : List ℝ := [98/27,1600/1043,3200/1323,3200/2079,452/351]
  let Q : List ℝ := [1771/1600,773/698,4291/3200,1771/1600,2,2,2,2]
  have hP : ∀ x ∈ P, x ≠ 0 := by norm_num [P]
  have hQ : ∀ x ∈ Q, x ≠ 0 := by norm_num [Q]
  rw [show (5293144539136000000000000/5772295734317381393193069 : ℝ) = P.prod/Q.prod by
    norm_num [P,Q], log_div (List.prod_ne_zero (fun h => hP 0 h rfl)) (List.prod_ne_zero (fun h => hQ 0 h rfl)),
    log_list_prod hP, log_list_prod hQ]
  simp only [P,Q,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem spectral_integrated_gain_exact :
    spectralIntegratedGain = 1067294773597266/704450738041061 +
      log (512000000000000000000000000/516195072277266598647063633)/2 := by
  simp [spectralIntegratedGain, spectralEmbeddings, spectralOrderProfile]
  rw [spectral_gain_two_first_profile, spectral_gain_two_second_profile,
    spectral_gain_one_integral_low (s := 1) (a := 0.135) (b := 0.49)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_high (s := 1) (a := 3.49) (b := 3.865)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 1.49) (b := 2.53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 0.945) (b := 3.065)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 1.485) (b := 2.53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 1) (a := 1.755) (b := 2.26)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), spectral_gain_log_combination]
  norm_num
  ring

theorem spectral_integrated_discriminant_gain_exact :
    spectralIntegratedDiscriminantGain = 149633005813/334715561224 +
      (7/16)*log (5293144539136000000000000/5772295734317381393193069) := by
  simp [spectralIntegratedDiscriminantGain, spectralEmbeddings, spectralOrderProfile]
  rw [spectral_gain_one_integral_low (s := 7/8) (a := 0.135) (b := 0.49)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_high (s := 7/8) (a := 3.49) (b := 3.865)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 7/8) (a := 1.49) (b := 2.53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 7/8) (a := 0.945) (b := 3.065)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_split (s := 7/8) (a := 1.485) (b := 2.53)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_gain_one_integral_low (s := 7/8) (a := 1.755) (b := 2.26)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    spectral_discriminant_log_combination]
  norm_num
  ring

theorem spectral_integrated_gain_enclosures :
    (1.51099 < spectralIntegratedGain ∧ spectralIntegratedGain < 1.51100) ∧
    (0.40913 < spectralIntegratedDiscriminantGain ∧ spectralIntegratedDiscriminantGain < 0.40914) := by
  let x : ℝ := 4195072277266598647063633/1028195072277266598647063633
  let y : ℝ := 479151195181381393193069/11065440273453381393193069
  have hx : (512000000000000000000000000/516195072277266598647063633 : ℝ) =
      ((1+x)/(1-x))⁻¹ := by norm_num [x]
  have hy : (5293144539136000000000000/5772295734317381393193069 : ℝ) =
      ((1+y)/(1-y))⁻¹ := by norm_num [y]
  have hxl := sum_range_le_log_div (x := x) (by norm_num [x]) (by norm_num [x]) 2
  have hxu := log_div_le_sum_range_add (x := x) (by norm_num [x]) (by norm_num [x]) 2
  have hyl := sum_range_le_log_div (x := y) (by norm_num [y]) (by norm_num [y]) 3
  have hyu := log_div_le_sum_range_add (x := y) (by norm_num [y]) (by norm_num [y]) 3
  rw [spectral_integrated_gain_exact, spectral_integrated_discriminant_gain_exact,
    hx, hy, log_inv, log_inv]
  norm_num [Finset.sum_range_succ, x, y] at *
  exact ⟨⟨by linarith only [hxu], by linarith only [hxl]⟩,
    ⟨by linarith only [hyu], by linarith only [hyl]⟩⟩

end HaiWalsh
