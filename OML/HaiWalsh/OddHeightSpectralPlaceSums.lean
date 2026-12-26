import OML.HaiWalsh.OddHeightSpectralPivots
import OML.HaiWalsh.SpectralPrimeSums

/-! The finite place-weight and prime-factorization identities in Appendix J. -/

namespace HaiWalsh

open Real Set MeasureTheory

theorem odd_height_pointwise_pivots_of_places {ι : Type*} (V : Finset ι)
    (weight contact coefficient : ι → ℝ) {p : ℕ}
    (pivot : ι → SpectralOrderInterval → ℝ → ℝ)
    (hw : ∀ i ∈ V, 0 ≤ weight i)
    (h : ∀ i ∈ V, OddHeightPointwisePivots p (contact i) (coefficient i) (pivot i)) :
    OddHeightPointwisePivots p (∑ i ∈ V, weight i*contact i)
      (∑ i ∈ V, weight i*coefficient i) (fun I f => ∑ i ∈ V, weight i*pivot i I f) := by
  intro I hI
  constructor
  · have H := IntervalIntegrable.sum V (fun i hi => ((h i hi I hI).1.const_mul (weight i)))
    convert H using 1
    ext f
    simp [Finset.sum_div, mul_div_assoc]
  · intro f hf
    have H := Finset.sum_le_sum (s := V) (fun i hi => mul_le_mul_of_nonneg_left
      ((h i hi I hI).2 f hf) (hw i hi))
    unfold spectralSlotBudget at H ⊢
    by_cases h₁ : I.order = 1 <;> simp only [h₁, ite_true, ite_false, sub_zero] at H ⊢
    · convert H using 1
      rw [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    · convert H using 1
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The rational-prime readings give the contact sum after averaging each
label over the ordered pairs of roots. -/
theorem odd_height_contact_sum_of_prime_readings {d p : ℕ} {w : ℤ} {P : Finset ℕ}
    (hP : w.natAbs.factorization.support ⊆ P) (h₃ : 3 ∈ P) (contact : ℕ → ℝ)
    (hcontact : ∀ ℓ ∈ P, contact ℓ = (p : ℝ)/(d : ℝ)*spectralPrimeLog w.natAbs ℓ-
      spectralPrimeCharge 3 (oddHeightContactCorrection d w) ℓ) :
    (∑ ℓ ∈ P, contact ℓ) =
      (p : ℝ)/(d : ℝ)*log |(w : ℝ)|-oddHeightContactCorrection d w := by
  have H := Finset.sum_congr (s₁ := P) rfl hcontact
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_spectralPrimeLog _ hP,
    sum_spectralPrimeCharge h₃] at H
  have hw : (w.natAbs : ℝ) = |(w : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hw] at H
  exact H

end HaiWalsh
