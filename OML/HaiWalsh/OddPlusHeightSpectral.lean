import OML.HaiWalsh.OddPlusHeightPreliminary
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The final real inequality in the explicit odd-power height argument. -/

namespace HaiWalsh

/-- The order-weighted total mass for the Appendix J profile. -/
noncomputable def oddHeightSpectralMass : ℝ := 5813/3696

/-- The measure of the order-two interval for the Appendix J profile. -/
noncomputable def oddHeightSpectralOrderTwoMass : ℝ := 85/154

private theorem log_six_lt : Real.log 6 < 1.8 := by
  rw [show (6 : ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- The concluding inequality of Appendix J gives all three upper height
bounds, using the explicit two ranges for the discriminant term. -/
theorem odd_plus_height_upper_of_spectral {p d : ℕ} {L gain B : ℝ}
    (hp : p = 5 ∨ 7 ≤ p) (hd : d = 3 ∨ 5 ≤ d) (hL : 0 ≤ L)
    (hgainFive : p = 5 → 0.32970 ≤ gain) (hgainSeven : 7 ≤ p → 0.33980 ≤ gain)
    (hB : B < 8.24) (hBThree : d = 3 → B < 2.61)
    (h : (gain-oddHeightSpectralMass/6-
      (if p = 5 then oddHeightSpectralOrderTwoMass/30 else 0))*L <
      -0.524+0.28*oddHeightSpectralMass+
        oddHeightSpectralOrderTwoMass*(Real.log 6+B)+0.51*Real.log 3/(d : ℝ)) :
    L < 120 ∧ (d = 3 → p = 5 → L < 60) ∧ (d = 3 → 7 ≤ p → L < 40) := by
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by omega)
  have hc : (0.51 : ℝ)*Real.log 3 < 0.561 := by linarith only [Real.log_three_lt_d9]
  have hcase : (d = 3 ∧ 0.51*Real.log 3/(d : ℝ) < 0.1871 ∧ B < 2.61) ∨
      (5 ≤ d ∧ 0.51*Real.log 3/(d : ℝ) < 0.1123 ∧ B < 8.24) := by
    rcases hd with hd | hd
    · refine Or.inl ⟨hd, ?_, hBThree hd⟩
      rw [hd, div_lt_iff₀ (by norm_num : (0 : ℝ) < (3 : ℕ))]
      norm_num
      linarith
    · have hD : (5 : ℝ) ≤ d := by exact_mod_cast hd
      exact Or.inr ⟨hd, (div_lt_iff₀ hdpos).mpr (by linarith), hB⟩
  have h6 := log_six_lt
  rcases hp with rfl | hp
  · have hg := mul_le_mul_of_nonneg_right (hgainFive rfl) hL
    norm_num [oddHeightSpectralMass, oddHeightSpectralOrderTwoMass] at h
    rcases hcase with ⟨hd, hcorr, hB'⟩ | ⟨hd, hcorr, hB'⟩
    · exact ⟨by linarith, fun _ _ => by linarith, fun _ h => by omega⟩
    · exact ⟨by linarith, fun h _ => by omega, fun h _ => by omega⟩
  · have hpFive : p ≠ 5 := by omega
    have hg := mul_le_mul_of_nonneg_right (hgainSeven hp) hL
    simp only [hpFive, ite_false, sub_zero] at h
    norm_num [oddHeightSpectralMass, oddHeightSpectralOrderTwoMass] at h
    rcases hcase with ⟨hd, hcorr, hB'⟩ | ⟨hd, hcorr, hB'⟩
    · exact ⟨by linarith, fun _ hp' => (hpFive hp').elim, fun _ _ => by linarith⟩
    · exact ⟨by linarith, fun _ hp' => (hpFive hp').elim, fun h _ => by omega⟩

/-- The remaining outputs of the two-root spectral argument. The discriminant
bounds and the spectral inequality are stated at the given solution. -/
def OddPlusHeightSpectralData : Prop :=
  ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p →
    a ≠ 0 → Even a → (shiftedPellCurve m).eval a = w^p →
    let d := 2*m-1
    let L := (p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)|
    40 ≤ L → ∃ gain B : ℝ,
      (p = 5 → 0.32970 ≤ gain) ∧ (7 ≤ p → 0.33980 ≤ gain) ∧
      B < 8.24 ∧ (d = 3 → B < 2.61) ∧
      (gain-oddHeightSpectralMass/6-
        (if p = 5 then oddHeightSpectralOrderTwoMass/30 else 0))*L <
        -0.524+0.28*oddHeightSpectralMass+
          oddHeightSpectralOrderTwoMass*(Real.log 6+B)+0.51*Real.log 3/(d : ℝ)

/-- The full height statement of Appendix J, including the sharper
degree-three bounds, from the explicit two-root spectral data. -/
theorem odd_plus_height_of_spectral_data (H : OddPlusHeightSpectralData)
    {a w : ℤ} {m p : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 16) (hp : p.Prime) (hp₅ : 5 ≤ p)
    (ha : a ≠ 0) (he : Even a) (h : (shiftedPellCurve m).eval a = w^p) :
    let L := (p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)|
    Real.log |(a : ℝ)| < L ∧ L < 120 ∧
      (m = 2 → p = 5 → L < 60) ∧ (m = 2 → 7 ≤ p → L < 40) := by
  let L := (p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)|
  change Real.log |(a : ℝ)| < L ∧ L < 120 ∧
      (m = 2 → p = 5 → L < 60) ∧ (m = 2 → 7 ≤ p → L < 40)
  refine ⟨odd_plus_log_height_lower hm ha he h, ?_⟩
  by_cases hL : 40 ≤ L
  · have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hp' : p = 5 ∨ 7 ≤ p := by omega
    have hd : 2*m-1 = 3 ∨ 5 ≤ 2*m-1 := by omega
    obtain ⟨gain, B, h₁, h₂, hB, hBThree, hupper⟩ := H hm hm' hp hp₅ ha he h hL
    obtain ⟨h120, h60, h40⟩ := odd_plus_height_upper_of_spectral hp' hd
      (show 0 ≤ L by linarith) h₁ h₂ hB hBThree hupper
    exact ⟨h120, fun hm₂ hpEq => h60 (by omega) hpEq, fun hm₂ hpGe => h40 (by omega) hpGe⟩
  · exact ⟨by linarith, fun _ _ => by linarith, fun _ _ => by linarith⟩

end HaiWalsh
