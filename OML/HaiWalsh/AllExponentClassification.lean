import OML.HaiWalsh.EvenExponentClassification
import OML.HaiWalsh.OddExponentFiniteness
import OML.HaiWalsh.OddPlusClassification

/-! Reduction of the manuscript's all-exponent classification to the square
cases and the two odd-prime cases. -/

namespace HaiWalsh

/-- The odd-prime case for a discriminant immediately below a square. -/
def OddPrimeMinusClassification : Prop :=
  ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ {x y Z s : ℤ},
    1 < x → 2 ≤ y → 2 ≤ Z → (s = -1 ∨ s = 1) →
    x^2-1 = (y^2-1)*(Z^p+s)^2 →
      (Z^p+s = 2*y ∧ x = 2*y^2-1) ∨
      (s = -1 ∧ Z^p = 4*y^2 ∧ x = 4*y^3-3*y)

/-- The three families in the manuscript classify every exponent, given
the square classifications and the appendix inputs for odd primes. -/
theorem all_exponent_classification
    (hplusSquare : PlusDiscriminantSquareClassification)
    (hminusSquare : OriginalHaiWalshSquareClassification)
    (hplusOdd : OddPlusClassificationInputs)
    (hminusOdd : OddPrimeMinusClassification)
    {k : ℕ} (hk : 2 ≤ k) {x y z ε s : ℤ}
    (hx : 1 < x) (hy : 0 < y) (hz : 0 < z) (hD : 0 < y^2+ε)
    (hε : ε = -1 ∨ ε = 1) (hs : s = -1 ∨ s = 1) :
    x^2-1 = (y^2+ε)*(z^k+s)^2 ↔
      (z^k+s = 2*y ∧ x = 2*y^2+ε) ∨
      (ε = -1 ∧ s = -1 ∧ z^k = 4*y^2 ∧ x = 4*y^3-3*y) ∨
      (k = 2 ∧ ε = 1 ∧ s = -1 ∧ x = 2177 ∧ y = 4 ∧ z = 23) := by
  by_cases hkEven : Even k
  · exact even_exponent_classification_of_square_cases hplusSquare hminusSquare
      hk hkEven hx hy hz hD hε hs
  constructor
  · intro he
    by_cases hzOne : z = 1
    · subst z
      obtain ⟨rfl, rfl, rfl, rfl⟩ := unit_offset_at_ordinate_one hx hy hs hε he
      simp
    have hzTwo : 2 ≤ z := by omega
    obtain ⟨p, hp, j, hkj⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hpTwo : p ≠ 2 := by
      intro hpEq
      apply hkEven
      exact ⟨j, by rw [hkj, hpEq, two_mul]⟩
    have hj : 1 ≤ j := by
      by_contra! h
      have hjZero : j = 0 := by omega
      simp [hjZero] at hkj
      omega
    have hZ : 2 ≤ z^j := hzTwo.trans (by
      simpa using pow_le_pow_right₀ (show 1 ≤ z by omega) hj)
    have hpower : z^k = (z^j)^p := by rw [hkj, Nat.mul_comm p j, pow_mul]
    rw [hpower] at he ⊢
    rcases hε with rfl | rfl
    · have hY : 2 ≤ y := by
        by_contra! h
        have hOne : y = 1 := by omega
        norm_num [hOne] at hD
      have hpell : x^2-1 = (y^2-1)*((z^j)^p+s)^2 := by simpa [sub_eq_add_neg] using he
      rcases hminusOdd hp hpTwo hx hY hZ hs hpell with hf | ⟨hs', hZ', hx'⟩
      · exact Or.inl (by simpa [sub_eq_add_neg] using hf)
      · exact Or.inr (Or.inl ⟨rfl, hs', hZ', hx'⟩)
    · exact Or.inl (odd_prime_plus_classification hplusOdd hp hpTwo hx hy hZ hs he)
  · rintro (⟨hv, rfl⟩ | ⟨rfl, rfl, hv, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rw [hv]
      rcases hε with rfl | rfl <;> ring
    · rw [hv]
      ring
    · norm_num

end HaiWalsh
