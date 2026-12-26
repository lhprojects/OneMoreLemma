import OML.HaiWalsh.SpectralIndexCost

/-! The two estimates on the explicit error in the spectral index inequality. -/

namespace HaiWalsh.SpectralIndexCoefficients

open Real

/-- Sum the four error terms under explicit bounds for the coefficient and
logarithmic factors. -/
theorem error_le_of_log_caps {a : SpectralIndexCoefficients}
    (hMass : ∀ k ∈ spectralEmbeddings, 0 ≤ a.mass k) (hTotal : a.totalMass ≤ 10)
    (hGain : a.gain/4 ≤ 1) {r H : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hrCap : a.secondOrderMass/2 ≤ r) (hHCap : a.heightMass/60 ≤ H)
    {y v e b c ρ : ℝ} (hy : 0 < y) (hv : 1 < v) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (he : log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) ≤ e)
    (hb : log (v/(v-1)) ≤ b) (hc : log (1+1/(2*y^2)) ≤ c)
    (htail : 2/v ≤ ρ^15) :
    a.error y v ≤ r*e + b + H*c + 5*ρ := by
  have he₀ : 0 ≤ log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  have hb₀ : 0 ≤ log (v/(v-1)) := log_nonneg ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hc₀ : 0 ≤ log (1+1/(2*y^2)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have he' : a.secondOrderMass * (log ((1+y⁻¹^2)*(1+2*y⁻¹^2))/2) ≤ r*e := by
    calc
      _ = (a.secondOrderMass/2) * log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) := by ring
      _ ≤ _ := mul_le_mul hrCap he he₀ hr
  have hb' : a.gain/4 * log (v/(v-1)) ≤ b := by
    simpa only [one_mul] using mul_le_mul hGain
      hb hb₀ (by norm_num : (0 : ℝ) ≤ 1)
  have hc' : a.heightMass/60 * log (1+1/(2*y^2)) ≤ H*c :=
    mul_le_mul hHCap hc hc₀ hH
  have hv₀ : 0 < v := by linarith
  have hbase : 2/v ≤ (1 : ℝ) := htail.trans (pow_le_one₀ hρ.le hρ₁)
  have hterms : (∑ k ∈ spectralEmbeddings, a.mass k * (2/v)^((k : ℝ)/15)) ≤ 10*ρ := by
    calc
      _ ≤ ∑ k ∈ spectralEmbeddings, a.mass k * ρ := by
        apply Finset.sum_le_sum
        intro k hk
        have hk₁ : 1 ≤ k := by
          simp [spectralEmbeddings] at hk
          omega
        have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
        apply mul_le_mul_of_nonneg_left _ (hMass k hk)
        calc
          _ ≤ (2/v)^(15⁻¹ : ℝ) :=
            rpow_le_rpow_of_exponent_ge (by positivity) hbase (by linarith)
          _ ≤ (ρ^15)^(15⁻¹ : ℝ) := rpow_le_rpow (by positivity) htail (by positivity)
          _ = ρ := by simpa only [Nat.cast_ofNat] using
            (pow_rpow_inv_natCast hρ.le (n := 15) (by decide))
      _ = a.totalMass*ρ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hTotal hρ.le
  unfold error
  linarith only [he', hb', hc', hterms]

private theorem error_le_caps {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {y v e b c ρ : ℝ} (hy : 0 < y) (hv : 1 < v) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (he : log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) ≤ e)
    (hb : log (v/(v-1)) ≤ b) (hc : log (1+1/(2*y^2)) ≤ c)
    (htail : 2/v ≤ ρ^15) :
    a.error y v ≤ 0.74*e + b + 0.31*c + 5*ρ :=
  error_le_of_log_caps h.mass_nonneg h.totalMass_lt.le (by linarith only [h.gain_lt])
    (by norm_num) (by norm_num) (by linarith only [h.secondOrderMass_lt])
    (by linarith only [h.heightMass_lt]) hy hv hρ hρ₁ he hb hc htail

theorem log_ratio_le_inv {v : ℝ} (hv : 1 < v) :
    log (v/(v-1)) ≤ 1/(v-1) := by
  refine (log_le_sub_one_of_pos (by positivity : 0 < v/(v-1))).trans ?_
  have hv' : v-1 ≠ 0 := by linarith
  rw [show v/(v-1)-1 = 1/(v-1) by field_simp; ring]

/-- The uniform error estimate used when the index is at least twenty-four. -/
theorem error_lt_uniform {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {y v : ℝ} (hy : 1 ≤ y) (hv : 2^47 ≤ v) : a.error y v < 2.1 := by
  have hv' : 1 < v := lt_of_lt_of_le (by norm_num) hv
  have hy' : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hi : y⁻¹ ≤ 1 := (inv_le_one₀ hy').mpr hy
  have hi₂ : y⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hi
  have he : log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) ≤ 1.792 := by
    have hprod : (1+y⁻¹^2)*(1+2*y⁻¹^2) ≤ (6 : ℝ) := by
      exact (mul_le_mul (by linarith only [hi₂] : 1+y⁻¹^2 ≤ 2)
        (by linarith only [hi₂] : 1+2*y⁻¹^2 ≤ 3) (by positivity) (by norm_num)).trans (by norm_num)
    have h6 : log 6 = log 2 + log 3 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    have hh := log_le_log (by positivity) hprod
    linarith only [h6, hh, log_two_lt_d9, log_three_lt_d9]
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
  have htail : 2/v ≤ (1/8 : ℝ)^15 :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hv).trans (by norm_num)
  have herr := error_le_caps h hy' hv' (ρ := 1/8) (by norm_num) (by norm_num) he hb hc htail
  linarith only [herr]

/-- The short-range error estimate only needs upper bounds on the error coefficients. -/
theorem error_lt_short_sieve_parameter_of_caps {a : SpectralIndexCoefficients}
    (hMass : ∀ k ∈ spectralEmbeddings, 0 ≤ a.mass k) (hTotal : a.totalMass ≤ 10)
    (hGain : a.gain/4 ≤ 1) (hSecond : a.secondOrderMass/2 ≤ 0.74)
    (hHeight : a.heightMass/60 ≤ 0.31)
    {y v : ℝ} (hy : 5000 ≤ y) (hv : 10000^16 ≤ v) :
    a.error y v < 0.001 := by
  have hy' : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hv' : 1 < v := lt_of_lt_of_le (by norm_num) hv
  have hi : y⁻¹ ≤ (1/5000 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hy
  have hi₂ := pow_le_pow_left₀ (inv_nonneg.mpr hy'.le) hi 2
  have he : log ((1+y⁻¹^2)*(1+2*y⁻¹^2)) ≤ 0.000001 := by
    rw [log_mul (by positivity) (by positivity)]
    have h1 := log_le_sub_one_of_pos (show 0 < 1+y⁻¹^2 by positivity)
    have h2 := log_le_sub_one_of_pos (show 0 < 1+2*y⁻¹^2 by positivity)
    linarith only [hi₂, h1, h2]
  have hb : log (v/(v-1)) ≤ 0.000001 :=
    (log_ratio_le_inv hv').trans ((div_le_iff₀ (by linarith)).mpr (by linarith only [hv]))
  have hc : log (1+1/(2*y^2)) ≤ 0.000001 := by
    have hy₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5000) hy 2
    have hd : 1/(2*y^2) ≤ (0.000001 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith only [hd, log_le_sub_one_of_pos (show 0 < 1+1/(2*y^2) by positivity)]
  have htail : 2/v ≤ (1/10000 : ℝ)^15 :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hv).trans (by norm_num)
  have herr := error_le_of_log_caps hMass hTotal hGain (by norm_num) (by norm_num)
    hSecond hHeight hy' hv' (ρ := 1/10000) (by norm_num) (by norm_num) he hb hc htail
  linarith only [herr]

/-- The error estimate used in the revised short sieve. -/
theorem error_lt_short_sieve_parameter {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {y v : ℝ} (hy : 5000 ≤ y) (hv : 10000^16 ≤ v) : a.error y v < 0.001 :=
  error_lt_short_sieve_parameter_of_caps h.mass_nonneg h.totalMass_lt.le
    (by linarith only [h.gain_lt]) (by linarith only [h.secondOrderMass_lt])
    (by linarith only [h.heightMass_lt]) hy hv

/-- The error estimate for parameters above one billion. The lower bound on
the Pell coefficient used here is already available from its seventh power bound. -/
theorem error_lt_large_parameter {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {y v : ℝ} (hy : 1000000000 ≤ y) (hv : (2*1000000000)^7 ≤ v) :
    a.error y v < 0.001 :=
  error_lt_short_sieve_parameter h ((by norm_num : (5000 : ℝ) ≤ 1000000000).trans hy)
    ((by norm_num : (10000 : ℝ)^16 ≤ (2*1000000000)^7).trans hv)

end HaiWalsh.SpectralIndexCoefficients
