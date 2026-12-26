import OML.HaiWalsh.OddHeightSpectralArchimedean
import OML.HaiWalsh.OddPlusHeightSpectral
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! The exact rational frame data before the concluding height inequality of Appendix J. -/

namespace HaiWalsh

open Real Polynomial

/-- The order-two gain for the exponent `p`, with saturation at seven. -/
noncomputable def oddHeightSpectralGainForExponent (p : ℕ) : ℝ :=
  oddHeightSpectralGain (if p = 5 then 8/5 else 12/7)

/-- The weighted contact lost at three in the two-root construction. -/
noncomputable def oddHeightContactCorrection (d : ℕ) (w : ℤ) : ℝ :=
  if (3 : ℤ) ∣ w then 3*log 3/(2*(d : ℝ)) else 0

/-- The coefficient allowance charged to the polynomial discriminant. -/
noncomputable def oddHeightDiscriminantAllowance (m : ℕ) : ℝ :=
  let d : ℝ := (2*m-1 : ℕ)
  (2*d-13/6)/(d*(d-1))*log (Int.natAbs (shiftedPellCurve m).discr)

/-- The finite discriminant inequalities used in Appendix J. -/
def OddHeightDiscriminantBounds : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 16 →
    oddHeightDiscriminantAllowance m < 8.24 ∧
    (m = 2 → oddHeightDiscriminantAllowance m < 2.61)

/-- The exact integrated lower comparison and the external weighted frame
upper inequality, with the mark height and coefficient allowances of Appendix J. -/
structure OddHeightExactFrame (p d : ℕ) (w : ℤ) (L B L' mark coefficient pivot : ℝ) : Prop where
  contact : L' = L-oddHeightContactCorrection d w
  mark_le : mark ≤ L/6+0.28
  coefficient_le : coefficient ≤ (if p = 5 then L/30 else 0)+log 6+B
  lower : (oddHeightSpectralGainForExponent p+log 2/4)*L'-
      (oddHeightSpectralSecondMass : ℝ)*coefficient ≤ pivot
  upper : pivot ≤ (oddHeightSpectralRationalMass : ℝ)*mark+L'*log 2/4+
      (oddHeightSpectralSameMarkCost+oddHeightSpectralReflectionCost+oddHeightSpectralScalarCost)/2

theorem odd_height_spectral_before_rearrangement {p d : ℕ} {w : ℤ}
    {L B L' mark coefficient pivot : ℝ} (h : OddHeightExactFrame p d w L B L' mark coefficient pivot) :
    oddHeightSpectralGainForExponent p*L' ≤ (oddHeightSpectralRationalMass : ℝ)*(L/6+0.28)+
      (oddHeightSpectralSecondMass : ℝ)*((if p = 5 then L/30 else 0)+log 6+B)+
      (oddHeightSpectralSameMarkCost+oddHeightSpectralReflectionCost+oddHeightSpectralScalarCost)/2 := by
  obtain ⟨hmass, hsecond⟩ := odd_height_spectral_masses_exact
  have hm := mul_le_mul_of_nonneg_left h.mark_le
    (show (0 : ℝ) ≤ oddHeightSpectralRationalMass by rw [hmass]; norm_num)
  have hc := mul_le_mul_of_nonneg_left h.coefficient_le
    (show (0 : ℝ) ≤ oddHeightSpectralSecondMass by rw [hsecond]; norm_num)
  linarith only [h.lower, h.upper, hm, hc]

theorem odd_height_spectral_gain_for_exponent_bounds {p : ℕ} :
    (p = 5 → 0.32970 ≤ oddHeightSpectralGainForExponent p) ∧
    (7 ≤ p → 0.33980 ≤ oddHeightSpectralGainForExponent p) ∧
    oddHeightSpectralGainForExponent p < 0.34 := by
  obtain ⟨h₅, h₇⟩ := odd_height_spectral_gain_enclosures
  by_cases hp : p = 5
  · simp [oddHeightSpectralGainForExponent, hp]
    exact ⟨h₅.1.le, by linarith only [h₅.2]⟩
  · simp only [oddHeightSpectralGainForExponent, hp, ite_false, false_implies, true_and]
    exact ⟨fun _ => h₇.1.le, by linarith only [h₇.2]⟩

private theorem odd_height_spectral_contact_correction_le {p d : ℕ} {w : ℤ} (hd : 0 < d) :
    oddHeightSpectralGainForExponent p*oddHeightContactCorrection d w ≤ 0.51*log 3/(d : ℝ) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : (0 : ℝ) ≤ log 3/(d : ℝ) := by positivity
  have hG := (odd_height_spectral_gain_for_exponent_bounds (p := p)).2.2
  unfold oddHeightContactCorrection
  split
  · rw [show 3*log 3/(2*(d : ℝ)) = 3/2*(log 3/(d : ℝ)) by field_simp, mul_div_assoc]
    have H := mul_le_mul_of_nonneg_right hG.le hlog
    linarith only [H]
  · rw [mul_zero]
    positivity

theorem odd_height_spectral_rearranged {p d : ℕ} {w : ℤ} (hd : 0 < d)
    {L B L' mark coefficient pivot : ℝ} (h : OddHeightExactFrame p d w L B L' mark coefficient pivot) :
    (oddHeightSpectralGainForExponent p-oddHeightSpectralMass/6-
      (if p = 5 then oddHeightSpectralOrderTwoMass/30 else 0))*L <
      -0.524+0.28*oddHeightSpectralMass+
        oddHeightSpectralOrderTwoMass*(log 6+B)+0.51*log 3/(d : ℝ) := by
  have H := odd_height_spectral_before_rearrangement h
  have HC := odd_height_spectral_contact_correction_le (p := p) (w := w) hd
  have HC' := odd_height_spectral_total_cost_lt
  obtain ⟨hm, h₂⟩ := odd_height_spectral_masses_exact
  rw [h.contact, hm, h₂] at H
  norm_num [oddHeightSpectralMass, oddHeightSpectralOrderTwoMass] at H ⊢
  by_cases hp : p = 5 <;> simp only [hp, ite_true, ite_false, sub_zero, zero_add] at *
  all_goals linarith only [H, HC, HC']

/-- The exact two-root frame estimates at each point in the required range. -/
def HasOddHeightExactFrame : Prop :=
  ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p →
    a ≠ 0 → Even a → (shiftedPellCurve m).eval a = w^p →
    let L := (p : ℝ)/(2*(m : ℝ)-1)*log |(w : ℝ)|
    40 ≤ L → ∃ L' mark coefficient pivot : ℝ,
      OddHeightExactFrame p (2*m-1) w L (oddHeightDiscriminantAllowance m)
        L' mark coefficient pivot

theorem odd_plus_height_spectral_data_of_exact_frame (hΔ : OddHeightDiscriminantBounds)
    (hframe : HasOddHeightExactFrame) : OddPlusHeightSpectralData := by
  intro a w m p hm hm' hp hp' ha he h d L hL
  obtain ⟨L', mark, coefficient, pivot, hframe'⟩ := hframe hm hm' hp hp' ha he h hL
  obtain ⟨h₅, h₇, _⟩ := odd_height_spectral_gain_for_exponent_bounds (p := p)
  obtain ⟨hB, hBThree⟩ := hΔ m hm hm'
  exact ⟨oddHeightSpectralGainForExponent p, oddHeightDiscriminantAllowance m, h₅, h₇, hB,
    fun hd => hBThree (by omega), odd_height_spectral_rearranged (by omega) hframe'⟩

end HaiWalsh
