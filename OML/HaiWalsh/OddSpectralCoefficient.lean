import OML.HaiWalsh.SpectralPivotBounds

/-! The improved normalized local coefficient loss for exponents at least three. -/

namespace HaiWalsh

/-- At the large primes the valuation estimate (c-1) gives the improved
coefficient as soon as either the contact is at least three or the
discriminant-product exponent is at least two. -/
theorem odd_spectral_large_prime_coefficient {j : ℕ} {c q : ℝ} (hc : 0 ≤ c)
    (hzero : c = 0 → -(j : ℝ)/2 ≤ q) (hbound : 0 < c → c-1 ≤ q)
    (hgap : 0 < c → 3 ≤ c ∨ 2 ≤ j) :
    2*c/3-(j : ℝ)/2 ≤ q := by
  rcases hc.eq_or_lt with h | h
  · have hh := hzero h.symm
    rw [← h]
    linarith only [hh]
  · have H := hbound h
    rcases hgap h with hc' | hj
    · have hJ : (0 : ℝ) ≤ j := by positivity
      linarith only [H, hc', hJ]
    · have hJ : (2 : ℝ) ≤ j := by exact_mod_cast hj
      linarith only [H, hc, hJ]

/-- At three the smallest discriminant-product exponent uses the tame
bound in the positive-contact case. The larger exponents use the
(1/3,2/3) interpolation of the two uniformizer estimates. -/
theorem odd_spectral_three_coefficient {j : ℕ} (hj : 2 ≤ j) {c q : ℝ}
    (hc : 0 ≤ c) (hconst : -1 ≤ q) (hlinear : c-2 ≤ q)
    (htame : j = 2 → 0 < c → c-1 ≤ q) :
    let B : ℝ := if j = 2 then 1 else 5/3
    1/2 ≤ B ∧ 2*c/3-B ≤ q ∧ (j : ℝ)/2+1-B ≥ 5/6 := by
  dsimp only
  by_cases h : j = 2
  · subst j
    rw [ite_eq_left rfl]
    refine ⟨by norm_num, ?_, by norm_num⟩
    rcases hc.eq_or_lt with h | h
    · rw [← h]
      linarith only [hconst]
    · linarith only [htame rfl h, h]
  · rw [ite_eq_right h]
    have hj' : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    exact ⟨by norm_num, by linarith only [hconst, hlinear], by linarith only [hj']⟩

/-- At five the two normalized coefficient bounds cover the relative
different as well as the strengthened contact estimate. -/
theorem odd_spectral_five_coefficient {c q : ℝ} (hc : 0 ≤ c)
    (hgap : 0 < c → 5/2 ≤ c) (hbound : 0 < c → c-1 ≤ q)
    (hzero : c = 0 → -(3/2) ≤ q) :
    let B : ℝ := if 0 < c then 3/4 else 3/2
    3/4 ≤ B ∧ 2*c/3-B ≤ q := by
  dsimp only
  by_cases h : 0 < c
  · rw [ite_eq_left h]
    exact ⟨le_rfl, by linarith only [hgap h, hbound h]⟩
  · rw [ite_eq_right h]
    have he := le_antisymm (le_of_not_gt h) hc
    exact ⟨by norm_num, by linarith only [he, hzero he]⟩

/-- The order-two gain in Appendix G. -/
noncomputable def oddSpectralGainTwo (f : ℝ) : ℝ :=
  min f (min (4/3) (4-f))

/-- The stronger coefficient estimate raises the plateau of the
second-order gain from one to four thirds. -/
theorem odd_spectral_second_pivot_gain {c f q d B : ℝ} (hc : 0 ≤ c) (hq : c ≤ q)
    (hB : 0 ≤ B) (hd : 2*c/3-B ≤ d) :
    c/2*oddSpectralGainTwo f-B ≤ min (f*c/2) (min (2*q-f*c/2) d) := by
  unfold oddSpectralGainTwo
  have hn : 0 ≤ c/2 := by positivity
  have hf := mul_le_mul_of_nonneg_left (min_le_left f (min (4/3) (4-f))) hn
  have hmid := mul_le_mul_of_nonneg_left
    ((min_le_right f (min (4/3) (4-f))).trans (min_le_left (4/3) (4-f))) hn
  have h₄ := mul_le_mul_of_nonneg_left
    ((min_le_right f (min (4/3) (4-f))).trans (min_le_right (4/3) (4-f))) hn
  exact le_min (by linarith only [hf, hB])
    (le_min (by linarith only [h₄, hq, hB]) (by linarith only [hmid, hd]))

end HaiWalsh
