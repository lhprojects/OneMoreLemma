import OML.HaiWalsh.UnifiedClassification
import OML.HaiWalsh.MinusCubicPell
import Mathlib.Data.Nat.Factorization.PrimePow

/-! The even-exponent consequence of the two square classifications. -/

namespace HaiWalsh

/-- The coefficient implication for `c=1` from Hai–Walsh, Theorem 1.1.
The recurrence index there is `d+1`. -/
def OriginalHaiWalshSquareClassification : Prop :=
  ∀ (y Z s : ℤ) (d : ℕ), 2 ≤ y → 0 < Z → (s = -1 ∨ s = 1) →
    Z^2+s = (Polynomial.Chebyshev.U ℤ (d : ℤ)).eval y →
      d = 1 ∨ (d = 2 ∧ s = -1 ∧ Z = 2*y)

/-- The consequence of the positive-discriminant-sign square classification
needed for the even-exponent deduction. -/
def PlusDiscriminantSquareClassification : Prop :=
  ∀ {x y Z s : ℤ}, IsSolution x y Z s →
    (Z^2+s = 2*y ∧ x = 2*y^2+1) ∨ (s = -1 ∧ x = 2177 ∧ y = 4 ∧ Z = 23)

private theorem minus_discriminant_square_classification
    (H : OriginalHaiWalshSquareClassification) {x y Z s : ℤ}
    (hx : 1 < x) (hy : 2 ≤ y) (hZ : 0 < Z) (hs : s = -1 ∨ s = 1)
    (heq : x^2-1 = (y^2-1)*(Z^2+s)^2) :
    (Z^2+s = 2*y ∧ x = 2*y^2-1) ∨ (s = -1 ∧ Z = 2*y ∧ x = 4*y^3-3*y) := by
  let a := Pell.Solution₁.mk (d := y^2-1) x (Z^2+s) (by linarith only [heq])
  have haX : 0 < a.x := by change 0 < x; omega
  have haY : 0 ≤ a.y := by
    change 0 ≤ Z^2+s
    rcases hs with rfl | rfl <;> nlinarith
  obtain ⟨n, hn⟩ := (MinusCubic.unit_isFundamental hy).eq_pow_of_nonneg haX haY
  have hx' : x = (MinusCubic.unit y ^ n).x := congrArg Pell.Solution₁.x hn
  have hZ' : Z^2+s = (MinusCubic.unit y ^ n).y := congrArg Pell.Solution₁.y hn
  cases n with
  | zero => simp at hx'; omega
  | succ d =>
    have hv := hZ'.trans (MinusCubic.pow_coeff y d)
    rcases H y Z s d hy hZ hs hv with rfl | ⟨rfl, hs', hZ₀⟩
    · refine Or.inl ⟨hv.trans (MinusCubic.index_one_family y), ?_⟩
      rw [hx']
      simp [pow_succ, Pell.Solution₁.x_mul]
      ring
    · refine Or.inr ⟨hs', hZ₀, ?_⟩
      rw [hx']
      simp [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
      ring

private theorem eq_one_of_positive_power_eq_23 {z : ℤ} {n : ℕ}
    (h : z^n = 23) : n = 1 := by
  have hnat : 23^1 = z.natAbs^n := by
    have H := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using H.symm
  exact Nat.dvd_one.mp (Nat.exponent_dvd_of_prime_pow_eq_pow (by decide : Nat.Prime 23) hnat)

/-- The even-exponent classification, including the converse for each
of the three displayed forms. -/
theorem even_exponent_classification_of_square_cases
    (hplus : PlusDiscriminantSquareClassification) (hminus : OriginalHaiWalshSquareClassification)
    {k : ℕ} (hk : 2 ≤ k) (hkEven : Even k) {x y z ε s : ℤ}
    (hx : 1 < x) (hy : 0 < y) (hz : 0 < z) (hD : 0 < y^2+ε)
    (hε : ε = -1 ∨ ε = 1) (hs : s = -1 ∨ s = 1) :
    x^2-1 = (y^2+ε)*(z^k+s)^2 ↔
      (z^k+s = 2*y ∧ x = 2*y^2+ε) ∨
      (ε = -1 ∧ s = -1 ∧ z^k = 4*y^2 ∧ x = 4*y^3-3*y) ∨
      (k = 2 ∧ ε = 1 ∧ s = -1 ∧ x = 2177 ∧ y = 4 ∧ z = 23) := by
  obtain ⟨n, hn⟩ := hkEven
  have hzpow : z^k = (z^n)^2 := by rw [hn, ← mul_two n, pow_mul]
  have hZ : 0 < z^n := pow_pos hz _
  constructor
  · intro h
    rcases hε with rfl | rfl
    · have hY : 2 ≤ y := by
        by_contra! h
        have h1 : y = 1 := by omega
        simp [h1] at hD
      rw [hzpow] at h
      have hpell : x^2-1 = (y^2-1)*((z^n)^2+s)^2 := by simpa only [sub_eq_add_neg] using h
      rcases minus_discriminant_square_classification hminus hx hY hZ hs hpell with hf | he
      · exact Or.inl ⟨by rw [hzpow]; exact hf.1, by simpa only [sub_eq_add_neg] using hf.2⟩
      · obtain ⟨hs', hZ₀, hx'⟩ := he
        exact Or.inr (Or.inl ⟨rfl, hs', by rw [hzpow, hZ₀]; ring, hx'⟩)
    · rw [hzpow] at h
      rcases hplus ⟨hx, hy, hZ, hs, h⟩ with hf | he
      · exact Or.inl ⟨by rw [hzpow]; exact hf.1, hf.2⟩
      · obtain ⟨hs', hx', hy', hZ₀⟩ := he
        have hn1 := eq_one_of_positive_power_eq_23 hZ₀
        exact Or.inr (Or.inr ⟨by omega, rfl, hs', hx', hy', by simpa [hn1] using hZ₀⟩)
  · rintro (⟨hv, rfl⟩ | ⟨rfl, rfl, hv, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rw [hv]
      rcases hε with rfl | rfl <;> ring
    · rw [hv]
      ring
    · norm_num

/-- The revised positive- and negative-shift theorems supply precisely the
positive-discriminant-sign square implication used above. -/
theorem plus_discriminant_square_classification_of_revised_inputs {a : SpectralIndexCoefficients}
    (h : a.ShortSieveEnclosures) (hsums : HasShortSpectralLocalSums a)
    (hsieve : ShortIndexSieveEmpty) (h₂ : IndexTwoMinusPointList)
    (hregular : RegularShiftedPellDiskExclusion) (hexceptional : ExceptionalShiftedPellDiskExclusion) :
    PlusDiscriminantSquareClassification := by
  intro x y Z s hsol
  rcases hsol.2.2.2.1 with rfl | rfl
  · rcases (negative_shift_classification_of_revised_inputs h hsums hsieve h₂
      hregular hexceptional).mp hsol with ⟨t, _, rfl, rfl, hx⟩ | he
    · exact Or.inl ⟨by ring, hx⟩
    · exact Or.inr ⟨rfl, he⟩
  · obtain ⟨t, _, rfl, rfl, hx⟩ :=
      (positive_shift_classification_of_revised_spectral h hsums).mp hsol
    exact Or.inl ⟨by ring, hx⟩

end HaiWalsh
