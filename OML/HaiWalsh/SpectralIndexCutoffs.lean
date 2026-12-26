import OML.HaiWalsh.Pell
import OML.HaiWalsh.SpectralIndexError

/-! The two index cutoffs from the spectral index inequality and its error bounds. -/

namespace HaiWalsh

open Real

namespace SpectralIndexCoefficients

/-- The arithmetic deduction of the uniform analytical cutoff and the sharper
cutoff for large parameters. -/
theorem index_cutoffs_of_inequality {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {y v : ℝ} {m : ℕ} (hy : 1 ≤ y) (hm : 24 ≤ m) (hv : (2*y)^(2*m-1) ≤ v)
    (hs : a.IndexInequality y v) :
    m ≤ 80 ∧ (1000000000 < y → m ≤ 23) := by
  let T := log (2*y)
  have hy2 : (2 : ℝ) ≤ 2*y := by linarith
  have hT₂ : log 2 ≤ T := log_le_log (by norm_num) hy2
  have hT : 0 < T := by linarith only [hT₂, log_two_gt_d9]
  have hv₄₇ : (2 : ℝ)^47 ≤ v :=
    (pow_le_pow_left₀ (by norm_num) hy2 47).trans
      ((pow_le_pow_right₀ (by linarith) (show 47 ≤ 2*m-1 by omega)).trans hv)
  have hlogv : (2*(m : ℝ)-1)*T ≤ log v := by
    have hh := log_le_log (by positivity : 0 < (2*y)^(2*m-1)) hv
    rw [log_pow, Nat.cast_sub (show 1 ≤ 2*m by omega)] at hh
    push_cast at hh
    exact hh
  have hlogv₀ : 0 ≤ log v := log_nonneg ((by norm_num : (1 : ℝ) ≤ 2^47).trans hv₄₇)
  have hmain : 0.06999*(2*(m : ℝ)-1)*T <
      3.163*T + 2.45 + a.error y v := by
    unfold IndexInequality at hs
    have ha := mul_le_mul_of_nonneg_right (rounded_log_coefficient h).le hlogv₀
    have hb := mul_le_mul_of_nonneg_right (rounded_parameter_coefficient h).le hT.le
    have hc := rounded_constant_term h
    have hd := mul_le_mul_of_nonneg_left hlogv (by norm_num : (0 : ℝ) ≤ 0.06999)
    rw [← mul_assoc] at hd
    change a.logCoefficient * log v ≤ a.parameterCoefficient*T + a.constantTerm + a.error y v at hs
    linarith only [hs, ha, hb, hc, hd]
  have normalized {E : ℝ} (hE : a.error y v ≤ E) :
      0.06999*(2*(m : ℝ)-1) < 3.163+(2.45+E)/T := by
    have ht : 0.06999*(2*(m : ℝ)-1)*T < 3.163*T + (2.45+E) := by
      linarith only [hmain, hE]
    calc
      _ < (3.163*T+(2.45+E))/T := (lt_div_iff₀ hT).mpr ht
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hT)]
  constructor
  · have hh := normalized (error_lt_uniform h hy hv₄₇).le
    have hd : (2.45+2.1)/T ≤ (2.45+2.1)/(0.693 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hT₂, log_two_gt_d9])
    have hm' : (m : ℝ) < 81 := by linarith only [hh, hd]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hm')
  · intro hybig
    have hTbig : 21.4 < T := by
      have hh := log_le_log (by norm_num : (0 : ℝ) < 2*1000000000)
        (show 2*1000000000 ≤ 2*y by linarith)
      have he : log (2*1000000000) = log 2 + 9 * log 10 := by
        rw [← show (10 : ℝ)^9 = 1000000000 by norm_num,
          log_mul (by norm_num) (by positivity), log_pow]
        norm_num
      rw [he, log_ten_eq] at hh
      linarith only [hh, log_two_gt_d9, log_five_gt_d9]
    have hvbig : (2*1000000000 : ℝ)^7 ≤ v :=
      (pow_le_pow_left₀ (by norm_num) (show 2*1000000000 ≤ 2*y by linarith) 7).trans
        ((pow_le_pow_right₀ (by linarith) (show 7 ≤ 2*m-1 by omega)).trans hv)
    have hh := normalized (error_lt_large_parameter h hybig.le hvbig).le
    have hd : (2.45+0.001)/T ≤ (2.45+0.001)/(21.4 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTbig.le
    have hm' : (m : ℝ) < 24 := by linarith only [hh, hd]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hm')

end SpectralIndexCoefficients

/-- The two analytical cutoffs for the actual Hai–Walsh Pell coefficient. -/
theorem haiWalsh_index_cutoffs_of_spectral {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {x y z s : ℤ} {m : ℕ} (hsol : IsSolution x y z s) (hm : 0 < m)
    (hv : z^2+s = V y m) (hs : 24 ≤ m → a.IndexInequality y (↑(z^2+s) : ℝ)) :
    m ≤ 80 ∧ (1000000000 < y → m ≤ 23) := by
  by_cases hm' : 24 ≤ m
  · have hy : 1 ≤ y := by have := hsol.2.1; omega
    have hv' := V_growth (by omega : (0 : ℤ) ≤ y) hm
    rw [← hv] at hv'
    obtain ⟨hb, hl⟩ := SpectralIndexCoefficients.index_cutoffs_of_inequality h
      (show (1 : ℝ) ≤ y by exact_mod_cast hy) hm'
      (by exact_mod_cast hv') (hs hm')
    exact ⟨hb, fun hh => hl (by exact_mod_cast hh)⟩
  · exact ⟨by omega, fun _ => by omega⟩

/-- The sharper large-parameter cutoff and the finite-interval classification
give the overall bound of 23. -/
theorem haiWalsh_index_bound_of_spectral {a : SpectralIndexCoefficients} (h : a.Enclosures)
    {x y z s : ℤ} {m : ℕ} (hsol : IsSolution x y z s) (hm : 0 < m)
    (hv : z^2+s = V y m) (hs : 24 ≤ m → a.IndexInequality y (↑(z^2+s) : ℝ))
    (hsmall : y ≤ 1000000000 → 2 ≤ m → m ≤ 80 →
      m = 2 ∧ x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1) :
    m ≤ 23 := by
  obtain ⟨h₈₀, hlarge⟩ := haiWalsh_index_cutoffs_of_spectral h hsol hm hv hs
  by_cases hy : y ≤ 1000000000
  · by_contra hn
    have h2 := (hsmall hy (by omega) h₈₀).1
    omega
  · exact hlarge (lt_of_not_ge hy)

end HaiWalsh
