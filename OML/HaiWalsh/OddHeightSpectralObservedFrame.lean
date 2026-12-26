import OML.HaiWalsh.OddHeightSpectralAllowance
import OML.HaiWalsh.OddHeightSpectralDiscriminant
import OML.HaiWalsh.OddHeightSpectralMarkAverage

/-! The exact Appendix J pointwise frame from the weighted arithmetic observations. -/

namespace HaiWalsh

open Real Polynomial

/-- The archimedean and bounded finite observations for the same marked line. -/
structure OddHeightMarkObservations (L mark : ℝ) where
  embeddings : Finset ℕ
  weight : ℕ → ℝ
  numerator : ℕ → ℝ
  denominator : ℕ → ℝ
  rootNorm : ℕ → ℝ
  finite : ℝ
  weight_nonneg : ∀ i ∈ embeddings, 0 ≤ weight i
  weight_sum : ∑ i ∈ embeddings, weight i = 1
  numerator_pos : ∀ i ∈ embeddings, 0 < numerator i
  denominator_pos : ∀ i ∈ embeddings, 0 < denominator i
  rootNorm_nonneg : ∀ i ∈ embeddings, 0 ≤ rootNorm i
  rootNorm_pow : ∀ i ∈ embeddings, rootNorm i^6 = numerator i/denominator i
  rootNorm_lower : ∀ i ∈ embeddings, (exp L-4)/4 ≤ rootNorm i^6
  numerator_norm : ∑ i ∈ embeddings, weight i*log (numerator i) = L
  finite_le : finite ≤ (∑ i ∈ embeddings, weight i*log (denominator i))/6
  mark_le : mark ≤ finite+log 3/4+∑ i ∈ embeddings, weight i*(log (1+rootNorm i^2)/2)

theorem OddHeightMarkObservations.height_lt {L mark : ℝ}
    (h : OddHeightMarkObservations L mark) (hL : 40 ≤ L) : mark < L/6+0.28 :=
  (odd_height_mark_bound_of_norm_data h.embeddings h.weight h.numerator h.denominator h.rootNorm hL
    h.weight_nonneg h.weight_sum h.numerator_pos h.denominator_pos h.rootNorm_nonneg h.rootNorm_pow
    h.rootNorm_lower h.numerator_norm h.finite_le h.mark_le).2

/-- The placewise readings and the external weighted spectral inequality
for the exact Appendix J profile. -/
structure OddHeightPlaceFrameObservations (m p : ℕ) (w : ℤ) (L : ℝ) where
  places : Finset ℕ
  primes : Finset ℕ
  below : ℕ → ℕ
  weight : ℕ → ℝ
  contact : ℕ → ℝ
  coefficient : ℕ → ℝ
  pivot : ℕ → SpectralOrderInterval → ℝ → ℝ
  mark : ℝ
  markObservations : OddHeightMarkObservations L mark
  mapsTo : ∀ i ∈ places, below i ∈ primes
  support_numerator : w.natAbs.factorization.support ⊆ primes
  support_discriminant : (shiftedPellCurve m).discr.natAbs.factorization.support ⊆ primes
  two_mem : 2 ∈ primes
  three_mem : 3 ∈ primes
  weight_nonneg : ∀ i ∈ places, 0 ≤ weight i
  contact_at_prime : ∀ ℓ ∈ primes,
    (∑ i ∈ places.filter (fun i => below i = ℓ), weight i*contact i) =
      (p : ℝ)/(↑(2*m-1 : ℕ) : ℝ)*spectralPrimeLog w.natAbs ℓ-
        spectralPrimeCharge 3 (oddHeightContactCorrection (2*m-1) w) ℓ
  coefficient_at_prime : ∀ ℓ ∈ primes,
    (∑ i ∈ places.filter (fun i => below i = ℓ), weight i*coefficient i) ≤
      oddHeightCoefficientPrimeAllowance m p w ℓ
  local_pivot : ∀ i ∈ places, OddHeightPointwisePivots p (contact i) (coefficient i) (pivot i)
  upper : oddHeightIntegratedPivots (fun I f => ∑ i ∈ places, weight i*pivot i I f) ≤
    (oddHeightSpectralRationalMass : ℝ)*mark+(∑ i ∈ places, weight i*contact i)*log 2/4+
     (oddHeightSpectralSameMarkCost+oddHeightSpectralReflectionCost+oddHeightSpectralScalarCost)/2

theorem OddHeightPlaceFrameObservations.contact_eq {m p : ℕ} {w : ℤ} {L : ℝ}
    (hm : 2 ≤ m) (hL : L = (p : ℝ)/(2*(m : ℝ)-1)*log |(w : ℝ)|)
    (H : OddHeightPlaceFrameObservations m p w L) :
    (∑ i ∈ H.places, H.weight i*H.contact i) = L-oddHeightContactCorrection (2*m-1) w := by
  have H' := odd_height_contact_sum_of_prime_readings H.support_numerator H.three_mem
    (fun ℓ => ∑ i ∈ H.places.filter (fun i => H.below i = ℓ), H.weight i*H.contact i)
    H.contact_at_prime
  rw [Finset.sum_fiberwise_of_maps_to H.mapsTo] at H'
  rw [Nat.cast_sub (by omega : 1 ≤ 2*m)] at H'
  push_cast at H'
  simpa [hL] using H'

theorem OddHeightPlaceFrameObservations.coefficient_le {m p : ℕ} {w : ℤ} {L : ℝ}
    (hm : 2 ≤ m) (hL : L = (p : ℝ)/(2*(m : ℝ)-1)*log |(w : ℝ)|)
    (H : OddHeightPlaceFrameObservations m p w L) :
    (∑ i ∈ H.places, H.weight i*H.coefficient i) ≤
      (if p = 5 then L/30 else 0)+log 6+oddHeightDiscriminantAllowance m := by
  have H' := odd_height_coefficient_sum_of_prime_readings H.support_numerator H.support_discriminant
    H.two_mem H.three_mem
    (fun ℓ => ∑ i ∈ H.places.filter (fun i => H.below i = ℓ), H.weight i*H.coefficient i)
    H.coefficient_at_prime
  rw [Finset.sum_fiberwise_of_maps_to H.mapsTo, Nat.cast_sub (by omega : 1 ≤ 2*m)] at H'
  push_cast at H'
  simpa [hL] using H'

/-- Observations for each odd-power point in the height range where the
manuscript applies the weighted spectral inequality. -/
def HasOddHeightPlaceFrameObservations : Prop :=
  ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p →
    a ≠ 0 → Even a → (shiftedPellCurve m).eval a = w^p →
    let L := (p : ℝ)/(2*(m : ℝ)-1)*log |(w : ℝ)|
    40 ≤ L → Nonempty (OddHeightPlaceFrameObservations m p w L)

theorem has_odd_height_pointwise_frame_of_place_observations
    (H : HasOddHeightPlaceFrameObservations) : HasOddHeightPointwiseFrame := by
  intro a w m p hm hm' hp hp' ha he h L hL
  obtain ⟨O⟩ := H hm hm' hp hp' ha he h hL
  refine ⟨∑ i ∈ O.places, O.weight i*O.contact i, O.mark,
    ∑ i ∈ O.places, O.weight i*O.coefficient i,
    fun I f => ∑ i ∈ O.places, O.weight i*O.pivot i I f, O.contact_eq hm rfl,
    (O.markObservations.height_lt hL).le, O.coefficient_le hm rfl, ?_, O.upper⟩
  exact odd_height_pointwise_pivots_of_places O.places O.weight O.contact O.coefficient O.pivot
    O.weight_nonneg O.local_pivot

theorem odd_plus_height_spectral_data_of_place_observations
    (hΔ : ∀ m : ℕ, 3 ≤ m → m ≤ 16 → oddHeightDiscriminantAllowance m < 8.24)
    (H : HasOddHeightPlaceFrameObservations) : OddPlusHeightSpectralData :=
  odd_plus_height_spectral_data_of_pointwise_frame hΔ
    (has_odd_height_pointwise_frame_of_place_observations H)

end HaiWalsh
