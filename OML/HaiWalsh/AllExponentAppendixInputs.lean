import OML.HaiWalsh.AllExponentClassification
import OML.HaiWalsh.DiscriminantMinusOdd
import OML.HaiWalsh.DiscriminantMinusCutoff
import OML.HaiWalsh.DiscriminantMinusLowPrimeRecurrence
import OML.HaiWalsh.DiscriminantMinusLowPrime
import OML.HaiWalsh.ExactSpectralClassification
import OML.HaiWalsh.OddHeightSpectralObservedFrame
import OML.HaiWalsh.OddCubePrimitive
import OML.HaiWalsh.OddCubeFinalDivision
import OML.HaiWalsh.OddSpectralReadingData
import OML.HaiWalsh.OddPlusUnitSieveForms
import OML.HaiWalsh.OddPlusCubicUnitClasses
import OML.HaiWalsh.OddPlusDegreeBinomial

/-! The interfaces of the two odd-prime branches and their appendix proofs. -/

namespace HaiWalsh

/-- Appendix G gives the coefficient index bound from the exact profile,
the local sums, and the finite exclusion in its stated range. -/
theorem oddPlusIndexBound_of_exact_local_sums
    {cost : ℝ} (hcost : cost < 1.589)
    (hsums : HasOddSpectralLocalSums (oddSpectralExactCoefficients cost))
    (hfinite : OddIndexPerfectPowerExclusion) :
    ∀ {x y Z s : ℤ} {m p : ℕ}, 1 < x → 0 < y → 2 ≤ Z →
      (s = -1 ∨ s = 1) → 0 < m → 3 ≤ p →
      x^2-1 = (y^2+1)*(Z^p+s)^2 → Z^p+s = V y m → m ≤ 16 := by
  intro x y Z s m p hx hy hZ hs _ hp he hv
  exact odd_index_bound_of_exact_local_sums hcost hsums hfinite
    hx (by omega) (by omega) hs hp he hv

/-- The arithmetic and approximation inputs of the common-prime lemma give
the prime degree restriction for the above-square branch. -/
theorem oddPlusDegreeGap_of_approximation
    (hsmall : OddPlusSmallDegreeExclusion) (hlarge : OddPlusDegreeApproximation) :
    ∀ {y Z s : ℤ} {m p : ℕ}, 0 < y → 2 ≤ Z → (s = -1 ∨ s = 1) →
      2 ≤ m → m ≤ 16 → p.Prime → Z^p+s = V y m → ¬ p ∣ 2*m-1 := by
  intro y Z s m p hy hZ hs hm hm' hp hv
  exact odd_plus_prime_not_dvd_degree hsmall hlarge (by omega) (by omega) hs hm hm' hp hv.symm

/-- Appendices H and I give the below-square branch of the all-exponent
classification, with index four excluded by the checked power gap. -/
theorem oddPrimeMinusClassification_of_appendices
    (hbound : DiscriminantMinus.EvenIndexBound)
    (hodd : DiscriminantMinus.OddIndexClassification)
    (hexclude : DiscriminantMinus.EvenIndexExclusion) :
    OddPrimeMinusClassification := by
  intro p hp hp₂ x y Z s hx hy hz hs he
  exact DiscriminantMinus.odd_prime_minus_classification hbound hodd hexclude
    hp hp₂ hx hy hz hs.symm he

/-- The below-square branch with the exact literature inputs for the odd
indices. The even part uses the bound and the remaining finite exclusion. -/
theorem oddPrimeMinusClassification_of_bennett
    (hbound : DiscriminantMinus.EvenIndexBound)
    (hexclude : DiscriminantMinus.EvenIndexExclusion)
    (hb₂ : DiscriminantMinus.BennettOddSecondCoordinate)
    (hb₁ : DiscriminantMinus.BennettEvenFirstCoordinate)
    (hBS : DiscriminantMinus.BennettSkinnerThree)
    (hB : DiscriminantMinus.BennettThreeCubicUniqueness) :
    OddPrimeMinusClassification := by
  intro p hp hp₂ x y Z s hx hy hz hs he
  exact DiscriminantMinus.odd_prime_minus_classification_from_bennett hbound hexclude hb₂ hb₁
    (DiscriminantMinus.odd_exponent_index_five_from_bennett hBS hB)
    hp hp₂ hx hy hz hs.symm he

/-- Expose the analytical and finite inputs of the below-square index cutoff. -/
theorem oddPrimeMinusClassification_of_cutoff
    (hlarge : DiscriminantMinus.LargeHeightCutoff)
    (hfinite : DiscriminantMinus.CutoffFiniteExclusion)
    (hlowPrime : DiscriminantMinus.LowPrimeCoefficientBounds)
    (hsmallFinite : DiscriminantMinus.SmallEvenFiniteExclusion)
    (hb₂ : DiscriminantMinus.BennettOddSecondCoordinate)
    (hb₁ : DiscriminantMinus.BennettEvenFirstCoordinate)
    (hBS : DiscriminantMinus.BennettSkinnerThree)
    (hB : DiscriminantMinus.BennettThreeCubicUniqueness) :
    OddPrimeMinusClassification :=
  oddPrimeMinusClassification_of_bennett
    (DiscriminantMinus.even_index_bound_from_cutoff hlarge hfinite)
    (DiscriminantMinus.even_index_exclusion_of_low_prime_coefficients
      hlowPrime hsmallFinite)
    hb₂ hb₁ hBS hB

/-- The square branch above a square with the precise local spectral
hypotheses and the proved index-two point list. -/
theorem plusDiscriminantSquareClassification_of_exact_spectral_data
    (hcost : spectralExactCost < 1.559) (hpivot : HasExactSpectralPivotData)
    (hsieve : ShortIndexSieveEmpty) (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion) :
    PlusDiscriminantSquareClassification :=
  plus_discriminant_square_classification_of_revised_inputs
    (spectral_exact_cost_short_enclosures hcost)
    (hasShortSpectralLocalSums_of_exactPivotData hpivot) hsieve indexTwoMinusPointList
    hregular hexceptional

/-- Reuse the exact spectral bound and height argument and the common-prime
arithmetic in the positive-discriminant odd-prime branch. -/
theorem oddPlusClassificationInputs_of_appendices
    (hcost : oddSpectralExactCost < 1.589) (hreadings : HasOddSpectralObservedPrimeReadings)
    (hfinite : OddIndexPerfectPowerExclusion)
    (hsmall : OddPlusSmallDegreeExclusion) (hcoeff : OddPlusDegreeCoefficientBounds)
    (hΔ : ∀ m : ℕ, 3 ≤ m → m ≤ 16 → oddHeightDiscriminantAllowance m < 8.24)
    (hframe : HasOddHeightPlaceFrameObservations)
    (hnoncubic : OddPlusNoncubicUnitClasses)
    (hcubic : IndexTwoCubic.CubicOddPowerResidueTable)
    (hcubicFive : IndexTwoCubic.CubicFifthLocalTable)
    (hrows : OddPlusSieveFiniteExclusion)
    (hcubeThree : OddCubeThreeIntegralData)
    (hcubeOther : ∀ m : ℕ, 4 ≤ m → m ≤ 16 → ¬ 3 ∣ 2*m-1 →
      Nonempty (OddCubeOtherLastDivisionData m)) :
    OddPlusClassificationInputs where
  index_bound := oddPlusIndexBound_of_exact_local_sums hcost
    (hasOddSpectralLocalSums_of_exactPivotData
      (has_odd_spectral_exact_pivot_data_of_observed_readings hcost hreadings)) hfinite
  degree_gap := oddPlusDegreeGap_of_approximation hsmall
    (odd_plus_degree_approximation_of_coefficients hcoeff)
  height_bound hm hm' hp hp₅ ha he h :=
    (odd_plus_height_of_spectral_data (odd_plus_height_spectral_data_of_place_observations hΔ hframe)
      hm hm' hp hp₅ ha he h).2.1
  finite_sieve hm hm' hp hp₅ _ hgap ha he _ :=
    odd_plus_sieve_of_bounded_rows (odd_plus_height_spectral_data_of_place_observations hΔ hframe)
      (odd_plus_sieve_global_forms_of_unit_classes hnoncubic
        (fun hp hp₅ hp110 _ he h => odd_plus_cubic_global_form hcubic hcubicFive
          hp hp₅ (by omega) he h)) hrows hm hm' hp hp₅ hgap ha he
  cube_three := odd_cube_three_disk_of_integral_data hcubeThree
  cube_other hm hm' hgap ht he := by
    obtain ⟨H⟩ := hcubeOther _ hm hm' hgap
    exact odd_cube_other_disk_of_last_division_data H ht he

end HaiWalsh
