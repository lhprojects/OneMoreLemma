import OML.HaiWalsh.OddHeightSpectralScalar
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two archimedean costs of the Appendix J rational frame. -/

namespace HaiWalsh

open Real

theorem odd_height_spectral_same_mark_exact :
    oddHeightSpectralSameMarkCost =
      (5/224)*log (5/112)-(5/32)*log (5/16)-(15/28)*log (5/14) +
      (7/33)*log (14/33)-(85/308)*log (85/154)-(105/352)*log (105/176) +
      (15/11)*log (10/11)-(41/84)*log (41/42)-(49/96)*log (49/48) +
      (2/3)*log (4/3)-(9893/7392)*(eulerMascheroniConstant+log (2*π)) := by
  norm_num [oddHeightSpectralSameMarkCost, spectralSameMarkCostOfIntervals,
    oddHeightSpectralReciprocalProfile, oddHeightSpectralProfile, spectralSameMarkDiagonal,
    spectralSameMarkOffDiagonal, spectralLogPrimitive]
  ring

theorem odd_height_spectral_reflection_exact :
    oddHeightSpectralReflectionCost =
      (5/32)*log (5/8)+(75/224)*log (75/112)+(5/28)*log (5/7) -
      (215/352)*log (215/176)-(195/308)*log (195/154)-(79/96)*log (79/48) -
      (71/84)*log (71/42)+(5/11)*log (20/11)+(37/33)*log (74/33)+(2/3)*log (8/3) := by
  norm_num [oddHeightSpectralReflectionCost, spectralReflectionCostOfIntervals,
    oddHeightSpectralReciprocalProfile, oddHeightSpectralProfile, spectralReflectionPair,
    spectralLogPrimitive]
  ring

private theorem log_rational_of_series {q x lo hi : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hq : q = (1+x)/(1-x))
    (hlo : lo < 2*(∑ i ∈ Finset.range 13, x^(2*i+1)/(2*i+1)))
    (hhi : 2*((∑ i ∈ Finset.range 13, x^(2*i+1)/(2*i+1)) + x^27/(1-x^2)) < hi) :
    lo < log q ∧ log q < hi := by
  have H := sum_range_le_log_div hx₀ hx₁ 13
  have J := log_div_le_sum_range_add hx₀ hx₁ 13
  rw [hq]
  constructor <;> linarith

private theorem log_rational_inv_of_series {q x lo hi : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hq : q = ((1+x)/(1-x))⁻¹)
    (hlo : -hi < 2*(∑ i ∈ Finset.range 13, x^(2*i+1)/(2*i+1)))
    (hhi : 2*((∑ i ∈ Finset.range 13, x^(2*i+1)/(2*i+1)) + x^27/(1-x^2)) < -lo) :
    lo < log q ∧ log q < hi := by
  obtain ⟨hl,hh⟩ := log_rational_of_series hx₀ hx₁ rfl hlo hhi
  rw [hq, log_inv]
  constructor <;> linarith

private theorem log_two_pi_gt : 1.8378 < log (2*π) := by
  have h1 : 0.4515816 < log (314159/200000) ∧ log (314159/200000) < 0.4515821 :=
    log_rational_of_series (x := 114159/514159) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hq : (314159/200000 : ℝ)*2^2 < 2*π := by linarith only [pi_gt_d6]
  have hlog := log_lt_log (by positivity) hq
  rw [log_mul (by norm_num) (by norm_num), log_pow] at hlog
  norm_num at hlog
  linarith only [h1.1, hlog, log_two_gt_d9]

theorem odd_height_spectral_same_mark_lt_of_euler (hγ : 0.5768 < eulerMascheroniConstant) :
    oddHeightSpectralSameMarkCost < -2.36755 := by
  have h1 : -0.3364725 < log (5/7) ∧ log (5/7) < -0.3364720 :=
    log_rational_inv_of_series (x := 1/6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h2 : -1.1631511 < log (5/16) ∧ log (5/16) < -1.1631506 :=
    log_rational_inv_of_series (x := 11/21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h3 : -1.0296197 < log (5/14) ∧ log (5/14) < -1.0296192 :=
    log_rational_inv_of_series (x := 9/19) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h4 : -0.8574505 < log (14/33) ∧ log (14/33) < -0.8574500 :=
    log_rational_inv_of_series (x := 19/47) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h5 : -0.5943016 < log (85/154) ∧ log (85/154) < -0.5943011 :=
    log_rational_inv_of_series (x := 69/239) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h6 : -0.5165239 < log (105/176) ∧ log (105/176) < -0.5165234 :=
    log_rational_inv_of_series (x := 71/281) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h7 : -0.0953104 < log (10/11) ∧ log (10/11) < -0.0953099 :=
    log_rational_inv_of_series (x := 1/21) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h8 : -0.0240978 < log (41/42) ∧ log (41/42) < -0.0240973 :=
    log_rational_inv_of_series (x := 1/83) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h9 : 0.0206190 < log (49/48) ∧ log (49/48) < 0.0206195 :=
    log_rational_of_series (x := 1/97) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h10 : 0.2876818 < log (4/3) ∧ log (4/3) < 0.2876823 :=
    log_rational_of_series (x := 1/7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hex : (5/112 : ℝ) = (5/7)/2^4 := by norm_num
  rw [odd_height_spectral_same_mark_exact, hex, log_div (by norm_num) (by norm_num), log_pow]
  norm_num
  linarith only [h1.2, h2.1, h3.1, h4.2, h5.1, h6.1, h7.2, h8.1, h9.1, h10.2,
    log_two_gt_d9, hγ, log_two_pi_gt]

theorem odd_height_spectral_reflection_lt : oddHeightSpectralReflectionCost < 0.43782 := by
  have h1 : -0.4700039 < log (5/8) ∧ log (5/8) < -0.4700034 :=
    log_rational_inv_of_series (x := 3/13) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h2 : -0.4010110 < log (75/112) ∧ log (75/112) < -0.4010105 :=
    log_rational_inv_of_series (x := 37/187) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h3 : -0.3364725 < log (5/7) ∧ log (5/7) < -0.3364720 :=
    log_rational_inv_of_series (x := 1/6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h4 : 0.2001538 < log (215/176) ∧ log (215/176) < 0.2001543 :=
    log_rational_of_series (x := 39/391) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h5 : 0.2360467 < log (195/154) ∧ log (195/154) < 0.2360472 :=
    log_rational_of_series (x := 41/349) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h6 : 0.4982466 < log (79/48) ∧ log (79/48) < 0.4982471 :=
    log_rational_of_series (x := 31/127) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h7 : 0.5250100 < log (71/42) ∧ log (71/42) < 0.5250105 :=
    log_rational_of_series (x := 29/113) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h8 : 0.5978368 < log (20/11) ∧ log (20/11) < 0.5978373 :=
    log_rational_of_series (x := 9/31) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h9 : 0.8075573 < log (74/33) ∧ log (74/33) < 0.8075578 :=
    log_rational_of_series (x := 41/107) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have h10 : 0.9808290 < log (8/3) ∧ log (8/3) < 0.9808295 :=
    log_rational_of_series (x := 5/11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [odd_height_spectral_reflection_exact]
  linarith only [h1.2, h2.2, h3.2, h4.1, h5.1, h6.1, h7.1, h8.2, h9.2, h10.2]

open Filter Topology

private theorem log_succ_ratio_le_trapezoid {a : ℝ} (ha : 0 < a) :
    log ((a+1)/a) ≤ (1/a+1/(a+1))/2 := by
  let x : ℝ := 1/(2*a+1)
  have hp : 0 < 2*a+1 := by positivity
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x < 1 := (div_lt_one hp).2 (by linarith)
  have hx : (1+x)/(1-x) = (a+1)/a := by
    dsimp [x]
    field_simp
    ring
  have h := log_div_le_sum_range_add hx₀ hx₁ 0
  rw [hx] at h
  simp at h
  have ht : x/(1-x^2) = (1/a+1/(a+1))/4 := by
    have H : 1-x^2 ≠ 0 := by
      have hh := mul_nonneg hx₀ (sub_nonneg.mpr hx₁.le)
      nlinarith
    have h₁ : a+1 ≠ 0 := by positivity
    apply (div_eq_iff H).2
    dsimp [x]
    field_simp [ha.ne', h₁, hp.ne']
    ring
  rw [ht] at h
  linarith

private noncomputable def lowerEulerSequence (n : ℕ) : ℝ :=
  harmonic (n+1)-log ((n:ℝ)+1)-(2*((n:ℝ)+1))⁻¹

private theorem lower_euler_sequence_monotone : Monotone lowerEulerSequence := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  have ha : 0 < (n : ℝ)+1 := by positivity
  have hstep := log_succ_ratio_le_trapezoid ha
  rw [log_div (by positivity) ha.ne'] at hstep
  unfold lowerEulerSequence
  rw [harmonic_succ (n+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  push_cast
  simp only [one_div, mul_inv_rev] at hstep ⊢
  ring_nf at hstep ⊢
  linarith only [hstep]

private theorem lower_euler_sequence_limit :
    Tendsto lowerEulerSequence atTop (𝓝 eulerMascheroniConstant) := by
  have H := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa [Function.comp_def, Nat.cast_add] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have J := (tendsto_inv_atTop_zero.comp hNat).const_mul ((2 : ℝ)⁻¹)
  have h := H.sub J
  rw [mul_zero, sub_zero] at h
  apply h.congr
  intro n
  unfold lowerEulerSequence
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_inv_rev, mul_comm]

private theorem euler_gt_odd_height_constant : 0.5768 < eulerMascheroniConstant := by
  have h := lower_euler_sequence_monotone.ge_of_tendsto lower_euler_sequence_limit 15
  have hlog : log 16 = 4*log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, log_pow]
    norm_num
  norm_num [lowerEulerSequence, harmonic, Finset.sum_range_succ] at h
  rw [hlog] at h
  linarith only [h, log_two_lt_d9]

theorem odd_height_spectral_same_mark_lt : oddHeightSpectralSameMarkCost < -2.36755 :=
  odd_height_spectral_same_mark_lt_of_euler euler_gt_odd_height_constant

theorem odd_height_spectral_total_cost_lt :
    (oddHeightSpectralSameMarkCost+oddHeightSpectralReflectionCost+oddHeightSpectralScalarCost)/2 <
      -0.524 := by
  linarith only [odd_height_spectral_same_mark_lt, odd_height_spectral_reflection_lt,
    odd_height_spectral_scalar_cost_lt]

end HaiWalsh
