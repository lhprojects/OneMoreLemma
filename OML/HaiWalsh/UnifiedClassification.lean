import OML.HaiWalsh.ShortIndexSieve
import OML.HaiWalsh.UnifiedFixedParameter

/-! The two shift classifications and uniqueness in the revised manuscript. -/

namespace HaiWalsh

/-- Availability of the spectral sums for the solutions in the range where
the revised proof uses the spectral estimate. -/
def HasShortSpectralLocalSums (a : SpectralIndexCoefficients) : Prop :=
  ∀ {x y z s : ℤ} {m : ℕ}, IsSolution x y z s →
    24 ≤ m → z^2+s = V y m →
      Nonempty (SpectralLocalSums a y (↑(z^2+s) : ℝ) z
        (spectralPellUnit x y (↑(z^2+s) : ℝ)))

/-- The uniform index bound of the revised paper. -/
theorem haiWalsh_index_bound_of_revised_inputs {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsums : HasShortSpectralLocalSums a)
    (hsieve : ShortIndexSieveEmpty) {x y z s : ℤ} {m : ℕ}
    (hsol : IsSolution x y z s) (hm : 0 < m) (hv : z^2+s = V y m) : m ≤ 23 := by
  apply haiWalsh_index_bound_of_short_sieve h hsieve hsol hm hv
  intro hlarge
  obtain ⟨S⟩ := hsums hsol hlarge hv
  exact haiWalsh_spectral_index_inequality_of_local_sums h.toEnclosures hsol hm hv S

/-- The positive-shift list requires only the analytical part of the index bound. -/
theorem positive_shift_classification_of_revised_spectral {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsums : HasShortSpectralLocalSums a)
    {x y z : ℤ} :
    IsSolution x y z 1 ↔
      ∃ t : ℤ, 0 ≤ t ∧ z = 2*t+1 ∧ y = 2*t^2+2*t+1 ∧ x = 2*y^2+1 := by
  apply positive_shift_classification_of_index_bound
  intro x y z m hsol hm hv
  have hs (hlarge : 24 ≤ m) : a.IndexInequality y (Int.cast (z^2+1) : ℝ) := by
    obtain ⟨S⟩ := hsums hsol hlarge hv
    exact haiWalsh_spectral_index_inequality_of_local_sums h.toEnclosures hsol hm hv S
  exact (haiWalsh_short_sieve_cutoffs_of_spectral h hsol hm hv hs).1.trans (by decide)

/-- The negative-shift list uses the short sieve, the index-two point list,
and the two cases of the disk theorem. -/
theorem negative_shift_classification_of_revised_inputs {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsums : HasShortSpectralLocalSums a)
    (hsieve : ShortIndexSieveEmpty) (h₂ : IndexTwoMinusPointList)
    (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion) {x y z : ℤ} :
    IsSolution x y z (-1) ↔
      (∃ t : ℤ, 1 ≤ t ∧ z = 2*t+1 ∧ y = 2*t*(t+1) ∧ x = 2*y^2+1) ∨
      (x = 2177 ∧ y = 4 ∧ z = 23) :=
  negative_shift_classification_of_disk
    (haiWalsh_index_bound_of_revised_inputs h hsums hsieve) h₂ hregular hexceptional

/-- Fixed-parameter uniqueness deduced from the revised classification. -/
theorem haiWalsh_fixed_parameter_uniqueness_of_revised_inputs {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsums : HasShortSpectralLocalSums a)
    (hsieve : ShortIndexSieveEmpty) (h₂ : IndexTwoMinusPointList)
    (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion) :
    (∀ {x y z s x' z' s' : ℤ}, y ≠ 4 → IsSolution x y z s → IsSolution x' y z' s' →
      (x, z, s) = (x', z', s')) ∧
    (∀ x z s : ℤ, IsSolution x 4 z s ↔
      (x, z, s) = (33, 3, -1) ∨ (x, z, s) = (2177, 23, -1)) :=
  haiWalsh_fixed_parameter_uniqueness_of_disk
    (haiWalsh_index_bound_of_revised_inputs h hsums hsieve) h₂ hregular hexceptional

end HaiWalsh
