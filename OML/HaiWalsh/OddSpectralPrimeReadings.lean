import OML.HaiWalsh.OddSpectralPrimeSums

/-! The Appendix G savings after allowing for the loss in contact at three and five. -/

namespace HaiWalsh

open Real

/-- An averaged prime comparison before paying a loss in contact. The
first-coefficient contribution and the different are in logarithmic units. -/
def OddSpectralPrimeReading (a : SpectralIndexCoefficients) (z k p : ℕ)
    (loss coefficient saving pivot : ℝ) : Prop :=
  a.gain/2*((k : ℝ)/2*spectralPrimeLog z p-loss)+saving-
    a.secondOrderMass*(coefficient-spectralDifferentPrime p) ≤ pivot

theorem odd_spectral_prime_lower_of_reading {a : SpectralIndexCoefficients}
    {y z k p : ℕ} {loss coefficient saving pivot : ℝ}
    (hreading : OddSpectralPrimeReading a z k p loss coefficient saving pivot)
    (hbudget : a.gain/2*loss+spectralPrimeSavings a p-saving ≤
      a.secondOrderMass*(spectralFirstCoefficientPrimeAllowance y p-coefficient)) :
    OddSpectralPrimeLowerBound a y z k p pivot := by
  unfold OddSpectralPrimeReading at hreading
  unfold OddSpectralPrimeLowerBound
  linarith only [hreading, hbudget]

theorem odd_spectral_prime_lower_of_ordinary_reading {a : SpectralIndexCoefficients}
    (hR : 0 ≤ a.secondOrderMass) {y z k p : ℕ} {coefficient pivot : ℝ}
    (hcoeff : coefficient ≤ spectralFirstCoefficientPrimeAllowance y p)
    (hreading : OddSpectralPrimeReading a z k p 0 coefficient (spectralPrimeSavings a p) pivot) :
    OddSpectralPrimeLowerBound a y z k p pivot := by
  apply odd_spectral_prime_lower_of_reading hreading
  rw [mul_zero, zero_add, sub_self]
  exact mul_nonneg hR (sub_nonneg.mpr hcoeff)

theorem odd_spectral_gain_three_from_contact {a : SpectralIndexCoefficients}
    (ha : a.OddEnclosures) :
    a.gainThree < (5*a.secondOrderMass/6-a.gain/2)*log 3 := by
  have H : (0.3478 : ℝ) < 5*a.secondOrderMass/6-a.gain/2 := by
    linarith only [ha.secondOrderMass_gt, ha.gain_lt]
  have hlog : (0 : ℝ) < log 3 := by positivity
  have hmul := mul_lt_mul_of_pos_right H hlog
  linarith only [hmul, ha.gainThree_lt, log_three_gt_d9]

theorem odd_spectral_gain_five_from_contact {a : SpectralIndexCoefficients}
    (ha : a.OddEnclosures) :
    a.gainFive < (3*a.secondOrderMass/8-a.gain/8)*log 5 := by
  have H : (0.3064 : ℝ) < 3*a.secondOrderMass/8-a.gain/8 := by
    linarith only [ha.secondOrderMass_gt, ha.gain_lt]
  have hlog : (0 : ℝ) < log 5 := by positivity
  have hmul := mul_lt_mul_of_pos_right H hlog
  linarith only [hmul, ha.gainFive_lt, log_five_gt_d9]

theorem odd_spectral_prime_lower_three_contact {a : SpectralIndexCoefficients}
    (ha : a.OddEnclosures) {y z k : ℕ} {coefficient pivot : ℝ}
    (hcoeff : coefficient ≤ spectralFirstCoefficientPrimeAllowance y 3-5*log 3/6)
    (hreading : OddSpectralPrimeReading a z k 3 (log 3) coefficient 0 pivot) :
    OddSpectralPrimeLowerBound a y z k 3 pivot := by
  apply odd_spectral_prime_lower_of_reading hreading
  have hR : 0 ≤ a.secondOrderMass := by linarith only [ha.secondOrderMass_gt]
  have H : 5*log 3/6 ≤ spectralFirstCoefficientPrimeAllowance y 3-coefficient := by linarith
  have HT := mul_le_mul_of_nonneg_left H hR
  simp [spectralPrimeSavings, spectralPrimeCharge]
  linarith only [HT, odd_spectral_gain_three_from_contact ha]

theorem odd_spectral_prime_lower_five_contact {a : SpectralIndexCoefficients}
    (ha : a.OddEnclosures) {y z k : ℕ} {coefficient pivot : ℝ}
    (hcoeff : coefficient ≤ spectralFirstCoefficientPrimeAllowance y 5-3*log 5/8)
    (hreading : OddSpectralPrimeReading a z k 5 (log 5/4) coefficient 0 pivot) :
    OddSpectralPrimeLowerBound a y z k 5 pivot := by
  apply odd_spectral_prime_lower_of_reading hreading
  have hR : 0 ≤ a.secondOrderMass := by linarith only [ha.secondOrderMass_gt]
  have H : 3*log 5/8 ≤ spectralFirstCoefficientPrimeAllowance y 5-coefficient := by linarith
  have HT := mul_le_mul_of_nonneg_left H hR
  simp [spectralPrimeSavings, spectralPrimeCharge]
  linarith only [HT, odd_spectral_gain_five_from_contact ha]

end HaiWalsh
