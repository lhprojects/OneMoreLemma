import OML.HaiWalsh.OddSpectralPrimeReadings
import OML.HaiWalsh.OddSpectralPivotIntegration

/-! The exact local inputs to the Appendix G pivot assembly. -/

namespace HaiWalsh

open Real

theorem odd_spectral_prime_reading_of_integrated_pivots {cost c loss coefficient saving pivot : ℝ}
    {z k p : ℕ} {readings : ℕ → SpectralOrderInterval → ℝ → ℝ}
    (hlocal : OddSpectralPointwisePivots c (coefficient-spectralDifferentPrime p) readings)
    (hcontact : (k : ℝ)/2*spectralPrimeLog z p-loss ≤ c)
    (hsaving : oddSpectralIntegratedPivots readings-c*log 2+saving ≤ pivot) :
    OddSpectralPrimeReading (oddSpectralExactCoefficients cost) z k p loss coefficient saving pivot := by
  have H := odd_spectral_integrate_ordinary_pivot hlocal
  have hp := mul_le_mul_of_nonneg_left hcontact
    (show 0 ≤ oddSpectralIntegratedGain/2 by
      have hh := odd_spectral_integrated_gain_enclosure
      linarith only [hh.1])
  unfold OddSpectralPrimeReading
  dsimp [oddSpectralExactCoefficients]
  linarith only [H, hp, hsaving]

/-- At each prime the local observations give an ordinary reading or one of
the two contact-loss readings replacing the zero-contact paired improvement. -/
def OddSpectralObservedPrimeReading (y z k p : ℕ) (pivot : ℝ) : Prop :=
  let a := oddSpectralExactCoefficients oddSpectralExactCost
  (∃ L, L ≤ spectralFirstCoefficientPrimeAllowance y p ∧
    OddSpectralPrimeReading a z k p 0 L (spectralPrimeSavings a p) pivot) ∨
  (p = 3 ∧ ∃ L, L ≤ spectralFirstCoefficientPrimeAllowance y 3-5*log 3/6 ∧
    OddSpectralPrimeReading a z k 3 (log 3) L 0 pivot) ∨
  (p = 5 ∧ ∃ L, L ≤ spectralFirstCoefficientPrimeAllowance y 5-3*log 5/8 ∧
    OddSpectralPrimeReading a z k 5 (log 5/4) L 0 pivot)

theorem odd_spectral_prime_lower_of_observed_reading (hcost : oddSpectralExactCost < 1.589)
    {y z k p : ℕ} {pivot : ℝ} (h : OddSpectralObservedPrimeReading y z k p pivot) :
    OddSpectralPrimeLowerBound (oddSpectralExactCoefficients oddSpectralExactCost) y z k p pivot := by
  have ha := odd_spectral_exact_cost_enclosures hcost
  rcases h with ⟨L,hL,hread⟩ | ⟨rfl,L,hL,hread⟩ | ⟨rfl,L,hL,hread⟩
  · exact odd_spectral_prime_lower_of_ordinary_reading (by linarith only [ha.secondOrderMass_gt]) hL hread
  · exact odd_spectral_prime_lower_three_contact ha hL hread
  · exact odd_spectral_prime_lower_five_contact ha hL hread

/-- The weighted external frame inequality and the observed local comparisons
for every solution in the Appendix G range. -/
def HasOddSpectralObservedPrimeReadings : Prop :=
  ∀ {x y z s : ℤ} {m k : ℕ}, 1 < x → 1 ≤ y → 1 ≤ z → (s = -1 ∨ s = 1) →
    3 ≤ k → 17 ≤ m → x^2-1 = (y^2+1)*(z^k+s)^2 → z^k+s = V y m →
    let v := (↑(z^k+s) : ℝ)
    ∃ pivot : ℕ → ℝ,
      OddSpectralExactUpperBound y.toNat z.toNat v (spectralPellUnit x y v) pivot ∧
      ∀ p : ℕ, p.Prime → OddSpectralObservedPrimeReading y.toNat z.toNat k p (pivot p)

theorem has_odd_spectral_exact_pivot_data_of_observed_readings
    (hcost : oddSpectralExactCost < 1.589) (H : HasOddSpectralObservedPrimeReadings) :
    HasOddSpectralExactPivotData := by
  intro x y z s m k hx hy hz hs hk hm hPell hv
  obtain ⟨pivot, hupper, hlocal⟩ := H hx hy hz hs hk hm hPell hv
  exact ⟨pivot, hupper, fun p hp => odd_spectral_prime_lower_of_observed_reading hcost (hlocal p hp)⟩

end HaiWalsh
