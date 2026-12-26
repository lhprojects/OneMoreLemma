import OML.HaiWalsh.OddPlusHeightMark

/-! The weighted archimedean and finite terms in the Appendix J marked height. -/

namespace HaiWalsh

open Real

theorem odd_height_mark_bound_of_norm_data {ι : Type*} (A : Finset ι)
    (weight numerator denominator rootNorm : ι → ℝ) {L finite mark : ℝ} (hL : 40 ≤ L)
    (hweight : ∀ i ∈ A, 0 ≤ weight i) (hWeights : ∑ i ∈ A, weight i = 1)
    (hnum : ∀ i ∈ A, 0 < numerator i) (hden : ∀ i ∈ A, 0 < denominator i)
    (hroot : ∀ i ∈ A, 0 ≤ rootNorm i)
    (hpow : ∀ i ∈ A, rootNorm i^6 = numerator i/denominator i)
    (hlarge : ∀ i ∈ A, (exp L-4)/4 ≤ rootNorm i^6)
    (hnorm : ∑ i ∈ A, weight i*log (numerator i) = L)
    (hfinite : finite ≤ (∑ i ∈ A, weight i*log (denominator i))/6)
    (hmark : mark ≤ finite+log 3/4+∑ i ∈ A, weight i*(log (1+rootNorm i^2)/2)) :
    mark ≤ L/6+0.001+log 3/4 ∧ mark < L/6+0.28 := by
  have H (i : ι) (hi : i ∈ A) :
      weight i*log (rootNorm i) =
        (weight i*log (numerator i)-weight i*log (denominator i))/6 := by
    have H := congrArg log (hpow i hi)
    rw [log_pow, log_div (hnum i hi).ne' (hden i hi).ne'] at H
    norm_num at H
    linarith only [congrArg (weight i*·) H]
  have hmean := Finset.sum_congr (s₁ := A) rfl H
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, hnorm] at hmean
  have hcorrection := Finset.sum_le_sum (s := A) (fun i hi =>
    mul_le_mul_of_nonneg_left
      (odd_plus_mark_archimedean_correction (hroot i hi) hL (hlarge i hi)).2.le (hweight i hi))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hWeights, one_mul] at hcorrection
  have h₀ : mark ≤ L/6+0.001+log 3/4 := by
    linarith only [hmean, hcorrection, hfinite, hmark]
  exact ⟨h₀, by linarith only [h₀, log_three_lt_d9]⟩

end HaiWalsh
