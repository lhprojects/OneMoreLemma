import OML.HaiWalsh.SpectralIndexError

/-! The analytical index cutoff of Appendix G for all exponents at least three. -/

namespace HaiWalsh.SpectralIndexCoefficients

open Real

/-- The enclosures printed in Appendix G. Its profile and gain differ
from those used for the square-root shift. -/
structure OddEnclosures (a : SpectralIndexCoefficients) : Prop where
  mass_nonneg : ∀ i ∈ spectralEmbeddings, 0 ≤ a.mass i
  totalMass_gt : 9.22369 < a.totalMass
  totalMass_lt : a.totalMass < 9.22370
  heightMass_gt : 16.87667 < a.heightMass
  heightMass_lt : a.heightMass < 16.87668
  secondOrderMass_gt : 1.31704 < a.secondOrderMass
  secondOrderMass_lt : a.secondOrderMass < 1.31705
  gain_gt : 1.49934 < a.gain
  gain_lt : a.gain < 1.49935
  gainTwo_gt : 0.148 < a.gainTwo
  gainThree_gt : 0.273 < a.gainThree
  gainThree_lt : a.gainThree < 0.382
  gainFive_gt : 0.445 < a.gainFive
  gainFive_lt : a.gainFive < 0.493
  frobeniusGain_gt : 2.156 < a.frobeniusGain
  cost_lt : a.cost < 1.589

/-- The parameter coefficient has no discriminant-contact subtraction. -/
noncomputable def oddParameterCoefficient (a : SpectralIndexCoefficients) : ℝ :=
  2*a.secondOrderMass+a.heightMass/60

/-- The constant term has no discriminant-contact allowance. -/
noncomputable def oddConstantTerm (a : SpectralIndexCoefficients) : ℝ :=
  a.cost+a.secondOrderMass*log 15-a.frobeniusGain-a.gainTwo-a.gainThree-a.gainFive

def OddIndexInequality (a : SpectralIndexCoefficients) (y v : ℝ) : Prop :=
  a.logCoefficient*log v ≤ a.oddParameterCoefficient*log (2*y)+a.oddConstantTerm+a.error y v

theorem odd_rounded_index_coefficients {a : SpectralIndexCoefficients} (h : a.OddEnclosures) :
    0.09355 < a.logCoefficient ∧ a.oddParameterCoefficient < 2.916 ∧ a.oddConstantTerm < 2.14 := by
  have h15 : log 15 < 2.709 := by
    have H : log 15 = log 3+log 5 := by
      rw [← log_mul (show (3 : ℝ) ≠ 0 by norm_num) (show (5 : ℝ) ≠ 0 by norm_num)]
      norm_num
    linarith only [H, log_three_lt_d9, log_five_lt_d9]
  have hlog := mul_le_mul h.secondOrderMass_lt.le h15.le (show 0 ≤ log 15 by positivity)
    (show (0 : ℝ) ≤ 1.31705 by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold logCoefficient
    linarith only [h.gain_gt, h.heightMass_lt]
  · unfold oddParameterCoefficient
    linarith only [h.secondOrderMass_lt, h.heightMass_lt]
  · unfold oddConstantTerm
    linarith only [h.cost_lt, hlog, h.frobeniusGain_gt, h.gainTwo_gt, h.gainThree_gt, h.gainFive_gt]

theorem odd_error_lt_uniform {a : SpectralIndexCoefficients} (h : a.OddEnclosures)
    {y v : ℝ} (hy : 1 ≤ y) (hv : 2^33 ≤ v) : a.error y v < 2.6 := by
  have hy' : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hv' : 1 < v := lt_of_lt_of_le (by norm_num) hv
  have hi : y⁻¹ ≤ 1 := (inv_le_one₀ hy').mpr hy
  have hi₂ : y⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hi
  have he : log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) ≤ 1.792 := by
    have hprod : (1+y⁻¹^2)*(1+2*y⁻¹^2) ≤ (6 : ℝ) :=
      (mul_le_mul (by linarith only [hi₂] : 1+y⁻¹^2 ≤ 2)
        (by linarith only [hi₂] : 1+2*y⁻¹^2 ≤ 3) (by positivity) (by norm_num)).trans (by norm_num)
    have h6 : log 6 = log 2 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    linarith only [h6, log_le_log (by positivity) hprod, log_two_lt_d9, log_three_lt_d9]
  have hb : log (v/(v-1)) ≤ 0.000001 :=
    (log_ratio_le_inv hv').trans ((div_le_iff₀ (by linarith)).mpr (by linarith only [hv]))
  have harg : 1+1/(2*y^2) ≤ (3/2 : ℝ) := by
    have hy₂ : 1 ≤ y^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hy 2
    have hd : 1/(2*y^2) ≤ (1/2 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hc : log (1+1/(2*y^2)) ≤ 0.406 := by
    have hd := log_le_log (by positivity) harg
    rw [log_div (by norm_num) (by norm_num)] at hd
    linarith only [hd, log_three_lt_d9, log_two_gt_d9]
  have htail : 2/v ≤ (1/4 : ℝ)^15 :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hv).trans (by norm_num)
  have hcR : a.secondOrderMass/2 ≤ 0.66 := by linarith only [h.secondOrderMass_lt]
  have hcH : a.heightMass/60 ≤ 0.29 := by linarith only [h.heightMass_lt]
  have hcG : a.gain/4 ≤ 1 := by linarith only [h.gain_lt]
  have hR : a.totalMass ≤ 10 := by linarith only [h.totalMass_lt]
  have H := error_le_of_log_caps h.mass_nonneg hR hcG (by norm_num) (by norm_num)
    hcR hcH hy' hv' (ρ := 1/4) (by norm_num) (by norm_num) he hb hc htail
  linarith only [H]

theorem odd_error_lt_large_parameter {a : SpectralIndexCoefficients} (h : a.OddEnclosures)
    {y v : ℝ} (hy : 5000 ≤ y) (hv : 10000^16 ≤ v) : a.error y v < 0.001 :=
  error_lt_short_sieve_parameter_of_caps h.mass_nonneg (by linarith only [h.totalMass_lt])
    (by linarith only [h.gain_lt]) (by linarith only [h.secondOrderMass_lt])
    (by linarith only [h.heightMass_lt]) hy hv

/-- The analytical cutoff and the two finite parameter ranges in Appendix G. -/
theorem odd_spectral_cutoffs_of_inequality {a : SpectralIndexCoefficients} (h : a.OddEnclosures)
    {y v : ℝ} {m : ℕ} (hy : 1 ≤ y) (hm : 17 ≤ m) (hv : (2*y)^(2*m-1) ≤ v)
    (hindex : a.OddIndexInequality y v) :
    m ≤ 53 ∧ (m = 17 → y < 160000) ∧ (18 ≤ m → y < 5000) := by
  let T := log (2*y)
  have hy₂ : (2 : ℝ) ≤ 2*y := by linarith
  have hT₀ : log 2 ≤ T := log_le_log (by norm_num) hy₂
  have hT : 0 < T := by linarith only [hT₀, log_two_gt_d9]
  have hv₃₃ : (2 : ℝ)^33 ≤ v :=
    (pow_le_pow_left₀ (by norm_num) hy₂ 33).trans
      ((pow_le_pow_right₀ (by linarith) (show 33 ≤ 2*m-1 by omega)).trans hv)
  have hlogv : (2*(m : ℝ)-1)*T ≤ log v := by
    have H := log_le_log (by positivity : 0 < (2*y)^(2*m-1)) hv
    rw [log_pow, Nat.cast_sub (show 1 ≤ 2*m by omega)] at H
    push_cast at H
    exact H
  have hlogv₀ : 0 ≤ log v :=
    log_nonneg ((by norm_num : (1 : ℝ) ≤ 2^33).trans hv₃₃)
  obtain ⟨hA, hB, hK⟩ := odd_rounded_index_coefficients h
  have hmain : (0.09355*(2*(m : ℝ)-1)-2.916)*T < 2.14+a.error y v := by
    have H₁ := mul_le_mul_of_nonneg_right hA.le hlogv₀
    have H₂ := mul_le_mul_of_nonneg_right hB.le hT.le
    have H₃ := mul_le_mul_of_nonneg_left hlogv (by norm_num : (0 : ℝ) ≤ 0.09355)
    change a.logCoefficient*log v ≤ a.oddParameterCoefficient*T+a.oddConstantTerm+a.error y v at hindex
    linarith only [H₁, H₂, H₃, hK, hindex]
  have h54 : m ≤ 53 := by
    by_contra! hn
    have hm' : (54 : ℝ) ≤ m := by exact_mod_cast hn
    have H := mul_le_mul_of_nonneg_right
      (show 107*0.09355-2.916 ≤ 0.09355*(2*(m : ℝ)-1)-2.916 by linarith) hT.le
    have H' := mul_le_mul_of_nonneg_left hT₀ (by norm_num : (0 : ℝ) ≤ 107*0.09355-2.916)
    have hlarge : (4.74 : ℝ) < (107*0.09355-2.916)*log 2 := by linarith only [log_two_gt_d9]
    linarith only [H, H', hlarge, hmain, odd_error_lt_uniform h hy hv₃₃]
  have hsmallError (hy' : 5000 ≤ y) : a.error y v < 0.001 := by
    have H : (10000 : ℝ)^16 ≤ v :=
      (pow_le_pow_left₀ (by norm_num) (show (10000 : ℝ) ≤ 2*y by linarith) 16).trans
        ((pow_le_pow_right₀ (by linarith) (show 16 ≤ 2*m-1 by omega)).trans hv)
    exact odd_error_lt_large_parameter h hy' H
  have hlog320000 : log (320000 : ℝ) = 9*log 2+4*log 5 := by
    rw [← show (2 : ℝ)^9*5^4 = 320000 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  have hlog10000 : log (10000 : ℝ) = 4*log 2+4*log 5 := by
    rw [← show (2 : ℝ)^4*5^4 = 10000 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  refine ⟨h54, ?_, ?_⟩
  · intro hm'
    by_contra! hY
    have hTY : log (320000 : ℝ) ≤ T := log_le_log (by norm_num) (by linarith only [hY])
    have H := mul_le_mul_of_nonneg_left hTY (by norm_num : (0 : ℝ) ≤ 33*0.09355-2.916)
    have H' : (2.141 : ℝ) < (33*0.09355-2.916)*log 320000 := by
      linarith only [hlog320000, log_two_gt_d9, log_five_gt_d9]
    rw [hm'] at hmain
    norm_num at hmain
    linarith only [hmain, H, H', hsmallError (by linarith)]
  · intro hm'
    by_contra! hY
    have hTY : log (10000 : ℝ) ≤ T := log_le_log (by norm_num) (by linarith only [hY])
    have hm₁₈ : (18 : ℝ) ≤ m := by exact_mod_cast hm'
    have H := mul_le_mul_of_nonneg_left hTY (by norm_num : (0 : ℝ) ≤ 35*0.09355-2.916)
    have H' := mul_le_mul_of_nonneg_right
      (show 35*0.09355-2.916 ≤ 0.09355*(2*(m : ℝ)-1)-2.916 by linarith) hT.le
    have H'' : (2.141 : ℝ) < (35*0.09355-2.916)*log 10000 := by
      linarith only [hlog10000, log_two_gt_d9, log_five_gt_d9]
    linarith only [hmain, H, H', H'', hsmallError hY]

end HaiWalsh.SpectralIndexCoefficients
