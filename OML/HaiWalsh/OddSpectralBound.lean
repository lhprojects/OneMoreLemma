import OML.HaiWalsh.OddSpectralCutoffs
import OML.HaiWalsh.Pell

/-! The exact finite premise and its transfer to the index bound of Appendix G. -/

namespace HaiWalsh

/-- The upper endpoints included in the integer perfect-power test of Appendix G. -/
def oddIndexTestLimit (m : ℕ) : ℤ :=
  if m = 17 then 160000 else 5000

/-- The exact finite test in Appendix G. It excludes every perfect power at
the included endpoints and at both shifts. -/
def OddIndexPerfectPowerExclusion : Prop :=
  ∀ (m k : ℕ) (y z s : ℤ), 17 ≤ m → m ≤ 53 →
    1 ≤ y → y ≤ oddIndexTestLimit m → 1 ≤ z → (s = -1 ∨ s = 1) → 2 ≤ k →
    z^k+s ≠ V y m

/-- The analytical cutoff and the explicit perfect-power exclusion imply
the bound of sixteen for a coefficient expressed by the Pell recurrence. -/
theorem odd_index_bound_of_spectral {a : SpectralIndexCoefficients} (ha : a.OddEnclosures)
    (hfinite : OddIndexPerfectPowerExclusion) {m k : ℕ} {y z s : ℤ}
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : s = -1 ∨ s = 1) (hk : 3 ≤ k)
    (hv : z^k+s = V y m)
    (hindex : 17 ≤ m → a.OddIndexInequality y (↑(z^k+s) : ℝ)) :
    m ≤ 16 := by
  by_contra! h
  have hm : 17 ≤ m := h
  have H := V_growth (show 0 ≤ y by omega) (show 0 < m by omega)
  rw [← hv] at H
  have H' : (2*(y : ℝ))^(2*m-1) ≤ (↑(z^k+s) : ℝ) := by exact_mod_cast H
  obtain ⟨hm53, h17, h18⟩ :=
    SpectralIndexCoefficients.odd_spectral_cutoffs_of_inequality ha (by exact_mod_cast hy)
      hm H' (hindex hm)
  have hy' : y ≤ oddIndexTestLimit m := by
    unfold oddIndexTestLimit
    split_ifs with he
    · exact_mod_cast (h17 he).le
    · exact_mod_cast (h18 (by omega)).le
  exact hfinite m k y z s hm hm53 hy hy' hz hs (by omega) hv

end HaiWalsh
