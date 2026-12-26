import OML.HaiWalsh.UnifiedClassification
import OML.HaiWalsh.SpectralExactLocalSums
import OML.HaiWalsh.IndexTwoPointLists

/-! The current classification with the manuscript's exact spectral expressions. -/

namespace HaiWalsh

/-- Availability of the exact upper and local lower estimates for each
solution in the range of the spectral argument. -/
def HasExactSpectralPivotData : Prop :=
  ∀ {x y z s : ℤ} {m : ℕ}, IsSolution x y z s → 24 ≤ m → z^2+s = V y m →
    ∃ pivot : ℕ → ℝ,
      (∀ p : ℕ, p.Prime →
        SpectralPrimeLowerBound (spectralExactCoefficients spectralExactCost)
          y.toNat z.toNat p (pivot p)) ∧
      SpectralExactUpperBound y.toNat z.toNat (↑(z^2+s) : ℝ)
        (spectralPellUnit x y (↑(z^2+s) : ℝ)) pivot

theorem hasShortSpectralLocalSums_of_exactPivotData (h : HasExactSpectralPivotData) :
    HasShortSpectralLocalSums (spectralExactCoefficients spectralExactCost) := by
  intro x y z s m hsol hm hv
  obtain ⟨pivot, hlower, hupper⟩ := h hsol hm hv
  have H := spectralExactLocalSums pivot hlower hupper
  have hy : (y.toNat : ℝ) = y := by exact_mod_cast Int.toNat_of_nonneg hsol.2.1.le
  have hz : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hsol.2.2.1.le
  rw [hy, hz] at H
  exact ⟨H⟩

/-- The uniform index bound, with only the exact spectral pivot estimates,
cost check and finite sieve as inputs. -/
theorem haiWalsh_index_bound_of_exact_spectral_data
    (hcost : spectralExactCost < 1.559) (hpivot : HasExactSpectralPivotData)
    (hsieve : ShortIndexSieveEmpty) {x y z s : ℤ} {m : ℕ}
    (hsol : IsSolution x y z s) (hm : 0 < m) (hv : z^2+s = V y m) : m ≤ 23 :=
  haiWalsh_index_bound_of_revised_inputs (spectral_exact_cost_short_enclosures hcost)
    (hasShortSpectralLocalSums_of_exactPivotData hpivot) hsieve hsol hm hv

/-- The positive shift uses the exact spectral inequalities and cost check. -/
theorem positive_shift_classification_of_exact_spectral_data
    (hcost : spectralExactCost < 1.559) (hpivot : HasExactSpectralPivotData) {x y z : ℤ} :
    IsSolution x y z 1 ↔
      ∃ t : ℤ, 0 ≤ t ∧ z = 2*t+1 ∧ y = 2*t^2+2*t+1 ∧ x = 2*y^2+1 :=
  positive_shift_classification_of_revised_spectral (spectral_exact_cost_short_enclosures hcost)
    (hasShortSpectralLocalSums_of_exactPivotData hpivot)

/-- The negative shift with the exact spectral record and the proved
index-two point list. The sieve and the disk exclusions are inputs. -/
theorem negative_shift_classification_of_exact_spectral_data
    (hcost : spectralExactCost < 1.559) (hpivot : HasExactSpectralPivotData)
    (hsieve : ShortIndexSieveEmpty) (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion) {x y z : ℤ} :
    IsSolution x y z (-1) ↔
      (∃ t : ℤ, 1 ≤ t ∧ z = 2*t+1 ∧ y = 2*t*(t+1) ∧ x = 2*y^2+1) ∨
      (x = 2177 ∧ y = 4 ∧ z = 23) :=
  negative_shift_classification_of_revised_inputs (spectral_exact_cost_short_enclosures hcost)
    (hasShortSpectralLocalSums_of_exactPivotData hpivot) hsieve
    indexTwoMinusPointList hregular hexceptional

/-- Fixed-parameter uniqueness using the exact spectral record and the
proved index-two point list. -/
theorem haiWalsh_fixed_parameter_uniqueness_of_exact_spectral_data
    (hcost : spectralExactCost < 1.559) (hpivot : HasExactSpectralPivotData)
    (hsieve : ShortIndexSieveEmpty) (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion) :
    (∀ {x y z s x' z' s' : ℤ}, y ≠ 4 → IsSolution x y z s → IsSolution x' y z' s' →
      (x, z, s) = (x', z', s')) ∧
    (∀ x z s : ℤ, IsSolution x 4 z s ↔
      (x, z, s) = (33, 3, -1) ∨ (x, z, s) = (2177, 23, -1)) :=
  haiWalsh_fixed_parameter_uniqueness_of_revised_inputs (spectral_exact_cost_short_enclosures hcost)
    (hasShortSpectralLocalSums_of_exactPivotData hpivot) hsieve
    indexTwoMinusPointList hregular hexceptional

end HaiWalsh
