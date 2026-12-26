import OML.HaiWalsh.Pell
import OML.HaiWalsh.SpectralIndexError

/-! The analytical reductions for the short index sieve of Appendix C. -/

namespace HaiWalsh

open Real

namespace SpectralIndexCoefficients

/-- The numerical enclosures with the revised bound on the combined spectral cost. -/
structure ShortSieveEnclosures (a : SpectralIndexCoefficients) extends a.Enclosures where
  short_cost_lt : a.cost < 1.559

theorem short_parameter_coefficient {a : SpectralIndexCoefficients} (h : a.Enclosures) :
    a.parameterCoefficient < 3.1623 := by
  unfold parameterCoefficient
  linarith only [h.secondOrderMass_lt, h.heightMass_lt, h.discriminantGain_gt]

theorem short_constant_term {a : SpectralIndexCoefficients} (h : a.ShortSieveEnclosures) :
    a.constantTerm < 2.43 := by
  have h15 : log 15 < 2.709 := by
    have he : log 15 = log 3 + log 5 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    linarith only [he, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have h40 : log 40 < 3.689 := by
    have he : log 40 = 3*log 2 + log 5 := by
      rw [← show (2 : ℝ)^3 * 5 = 40 by norm_num, log_mul (by positivity) (by norm_num), log_pow]
      norm_num
    linarith only [he, Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h1 : a.secondOrderMass * log 15 ≤ 1.47840 * 2.709 :=
    mul_le_mul h.secondOrderMass_lt.le h15.le (by positivity) (by norm_num)
  have h2 : a.discriminantGain/8 * log 40 ≤ 0.40914/8 * 3.689 :=
    mul_le_mul (by linarith only [h.discriminantGain_lt]) h40.le (by positivity) (by norm_num)
  unfold constantTerm
  linarith only [h.short_cost_lt, h1, h2, h.frobeniusGain_gt,
    h.gainTwo_gt, h.gainThree_gt, h.gainFive_gt]

/-- The uniform analytical cutoff and the two parameter intervals tested by the short sieve. -/
theorem short_sieve_cutoffs_of_inequality {a : SpectralIndexCoefficients} (h : a.ShortSieveEnclosures)
    {y v : ℝ} {m : ℕ} (hy : 1 ≤ y) (hm : 24 ≤ m) (hv : (2*y)^(2*m-1) ≤ v)
    (hs : a.IndexInequality y v) :
    m ≤ 69 ∧ (m = 24 → y < 100000000) ∧ (25 ≤ m → y < 5000) := by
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
  have hv₀ : 0 ≤ log v := log_nonneg ((by norm_num : (1 : ℝ) ≤ 2^47).trans hv₄₇)
  have hmain : (0.06999*(2*(m : ℝ)-1)-3.1623)*T < 2.43 + a.error y v := by
    have hl := mul_le_mul_of_nonneg_right (rounded_log_coefficient h.toEnclosures).le hv₀
    have hp := mul_le_mul_of_nonneg_right (short_parameter_coefficient h.toEnclosures).le hT.le
    have hc := short_constant_term h
    have hg := mul_le_mul_of_nonneg_left hlogv (by norm_num : (0 : ℝ) ≤ 0.06999)
    change a.logCoefficient * log v ≤ a.parameterCoefficient*T + a.constantTerm + a.error y v at hs
    linarith only [hs, hl, hp, hc, hg]
  have exclude (i : ℕ) {u e : ℝ} (hi : i ≤ m) (hu : u ≤ T)
      (hn : 0 ≤ 0.06999*(2*(i : ℝ)-1)-3.1623)
      (hcut : 2.43+e ≤ (0.06999*(2*(i : ℝ)-1)-3.1623)*u) (herror : a.error y v ≤ e) :
      False := by
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
    have h1 := mul_le_mul_of_nonneg_left hu hn
    have h2 := mul_le_mul_of_nonneg_right
      (show 0.06999*(2*(i : ℝ)-1)-3.1623 ≤ 0.06999*(2*(m : ℝ)-1)-3.1623 by linarith) hT.le
    linarith only [hmain, hcut, herror, h1, h2]
  have herror (hy₅ : 5000 ≤ y) : a.error y v < 0.001 := by
    have hbase : (10000 : ℝ) ≤ 2*y := by linarith
    have hv₁₆ : (10000 : ℝ)^16 ≤ v :=
      (pow_le_pow_left₀ (by norm_num) hbase 16).trans
        ((pow_le_pow_right₀ (by linarith) (show 16 ≤ 2*m-1 by omega)).trans hv)
    exact error_lt_short_sieve_parameter h.toEnclosures hy₅ hv₁₆
  have h69 : m ≤ 69 := by
    by_contra hn
    exact exclude 70 (e := 2.1) (by omega) hT₂ (by norm_num)
      (by linarith only [log_two_gt_d9]) (error_lt_uniform h.toEnclosures hy hv₄₇).le
  refine ⟨h69, ?_, ?_⟩
  · intro hm₂₄
    by_contra hn
    have hybig : (100000000 : ℝ) ≤ y := le_of_not_gt hn
    have hlog : log 2+8*log 10 ≤ T := by
      have hh := log_le_log (by norm_num : (0 : ℝ) < 2*10^8)
        (show 2*10^8 ≤ 2*y by linarith)
      rw [log_mul (by norm_num) (by positivity), log_pow] at hh
      simpa using hh
    apply exclude 24 (e := 0.001) (by omega) hlog (by norm_num) ?_
      (herror (by linarith)).le
    rw [log_ten_eq]
    linarith only [log_two_gt_d9, log_five_gt_d9]
  · intro hm₂₅
    by_contra hn
    have hybig : (5000 : ℝ) ≤ y := le_of_not_gt hn
    have hlog : 4*log 10 ≤ T := by
      have hh := log_le_log (by norm_num : (0 : ℝ) < 10^4)
        (show 10^4 ≤ 2*y by linarith)
      rw [log_pow] at hh
      simpa using hh
    apply exclude 25 (e := 0.001) hm₂₅ hlog (by norm_num) ?_ (herror hybig).le
    rw [log_ten_eq]
    linarith only [log_two_gt_d9, log_five_gt_d9]

end SpectralIndexCoefficients

/-- The revised analytical cutoffs for the actual Hai–Walsh Pell coefficient. -/
theorem haiWalsh_short_sieve_cutoffs_of_spectral {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) {x y z s : ℤ} {m : ℕ}
    (hsol : IsSolution x y z s) (hm : 0 < m) (hv : z^2+s = V y m)
    (hs : 24 ≤ m → a.IndexInequality y (↑(z^2+s) : ℝ)) :
    m ≤ 69 ∧ (m = 24 → y < 100000000) ∧ (25 ≤ m → y < 5000) := by
  by_cases hm' : 24 ≤ m
  · have hy : 1 ≤ y := by have := hsol.2.1; omega
    have hv' := V_growth (by omega : (0 : ℤ) ≤ y) hm
    rw [← hv] at hv'
    obtain ⟨hb, h24, h25⟩ := SpectralIndexCoefficients.short_sieve_cutoffs_of_inequality h
      (show (1 : ℝ) ≤ y by exact_mod_cast hy) hm' (by exact_mod_cast hv') (hs hm')
    exact ⟨hb, fun hh => by exact_mod_cast h24 hh, fun hh => by exact_mod_cast h25 hh⟩
  · exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩

end HaiWalsh
