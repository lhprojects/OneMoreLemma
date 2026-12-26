import OML.HaiWalsh.IndexEnumeration
import OML.HaiWalsh.NeighborJacobiExclusions
import OML.HaiWalsh.ConstantNeighborExclusions

/-! The sign and index deductions of the revised Hai–Walsh classification. -/

namespace HaiWalsh

private theorem mod_four_eq_one_of_prime_divisors (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) : m % 4 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [h1]
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
    have hkpos : 0 < k := by
      by_contra! hzero
      have : k = 0 := by omega
      simp [hk, this] at hm
    have hklt : k < m := by
      rw [hk]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos
    have hp4 : p % 4 = 1 := h p hp (hk ▸ dvd_mul_right p k)
    have hk4 : k % 4 = 1 := ih k hklt hkpos fun q hq hqk =>
      h q hq (hqk.trans (hk ▸ dvd_mul_left k p))
    rw [hk, Nat.mul_mod, hp4, hk4]

private theorem forbidden_neighbors {y z s : ℤ} {m d : ℕ} (hy : 0 < y)
    (hyodd : Odd y) (hm : 0 < m) (hs : s = -1 ∨ s = 1) (hv : z^2+s = V y m)
    (hd : 1 < d) (hdodd : Odd d) (hbad : jacobiSym (-2*s) d = -1) :
    (¬ d ∣ 2*m-1) ∧ (¬ d ∣ 2*m+1) := by
  have contra (hdvd : d ∣ 2*m-1 ∨ d ∣ 2*m+1) : False := by
    have h := jacobi_neighbor_divisor_eq_one hy hyodd hm hs hv hd hdodd hdvd
    rw [hbad] at h
    omega
  exact ⟨fun h => contra (Or.inl h), fun h => contra (Or.inr h)⟩

/-- The two neighboring-modulus tests force the positive-shift index to be
one under the analytical index bound of eighty. -/
theorem positive_shift_index_one_of_neighbors {x y z : ℤ} {m : ℕ}
    (h : IsSolution x y z 1) (hm : 0 < m) (hm₈₀ : m ≤ 80)
    (hv : z ^ 2 + 1 = V y m) :
    m = 1 ∧ Odd y := by
  let n := y.toNat
  have hn : (n : ℤ) = y := Int.toNat_of_nonneg h.2.1.le
  have hnpos : 0 < n := by exact_mod_cast hn ▸ h.2.1
  obtain ⟨hy4, _, hp⟩ := index_plus_prime_restrictions hnpos (hn.symm ▸ hv)
  have hm4 := mod_four_eq_one_of_prime_divisors m hm hp
  have no3 : ¬ (3 : ℕ) ∣ m := by
    intro hd
    have := hp 3 (by decide) hd
    omega
  have no7 : ¬ (7 : ℕ) ∣ m := by
    intro hd
    have := hp 7 (by decide) hd
    omega
  have hy₄ : y % 4 = 1 := by rw [← hn]; exact_mod_cast hy4
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨no3prev, _, no11prev⟩ := positive_shift_W_neighbor_exclusions h.2.1 hy₄ hmOdd hv
  have hyodd : Odd y := Int.odd_iff.mpr (by omega)
  obtain ⟨no5prev, no5next⟩ := forbidden_neighbors h.2.1 hyodd hm (Or.inr rfl) hv
    (d := 5) (by decide) (by decide) (by
      rw [mul_one, jacobiSym.at_neg_two (by decide), ZMod.χ₈'_nat_eq_if_mod_eight]
      decide)
  obtain ⟨no7prev, no7next⟩ := forbidden_neighbors h.2.1 hyodd hm (Or.inr rfl) hv
    (d := 7) (by decide) (by decide) (by
      rw [mul_one, jacobiSym.at_neg_two (by decide), ZMod.χ₈'_nat_eq_if_mod_eight]
      decide)
  have hm3 : m % 3 = 1 := by omega
  have hm12 : m % 12 = 1 := by omega
  have hm1 : m = 1 := by
    have hc : m = 1 ∨ m = 13 ∨ m = 25 ∨ m = 37 ∨ m = 49 ∨ m = 61 ∨ m = 73 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (no5prev (by decide)).elim
    · exact (no7prev (by decide)).elim
    · exact (no5next (by decide)).elim
    · exact (no7 (by decide)).elim
    · exact (no11prev (by decide)).elim
    · exact (no7next (by decide)).elim
  exact ⟨hm1, hyodd⟩

/-- The two neighboring-modulus tests force four-divisibility of the
negative-shift parameter under the index bound of twenty-three. -/
theorem negative_shift_four_dvd_of_neighbors {y z : ℤ} {m : ℕ}
    (hypos : 0 < y) (hm : 0 < m) (hm₂₃ : m ≤ 23) (hv : z ^ 2 + (-1) = V y m) :
    (4 : ℤ) ∣ y := by
  have hmy := (index_sign_mod_four hv).1 rfl
  rw [Int.mul_emod] at hmy
  have hm3_of_neighbors (hprev : ¬ 3 ∣ 2*m-1) (hnext : ¬ 3 ∣ 2*m+1) : m % 3 = 0 := by
    have hc : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · exact h0
    · exfalso
      apply hnext
      omega
    · exfalso
      apply hprev
      omega
  have odd_impossible (hyodd : Odd y) (hm4 : m % 4 = 0) : False := by
    obtain ⟨h3prev, h3next⟩ := forbidden_neighbors hypos hyodd hm (Or.inl rfl) hv
      (d := 3) (by decide) (by decide) (by
        rw [show (-2 : ℤ)*(-1) = 2 by norm_num, jacobiSym.at_two (by decide),
          ZMod.χ₈_nat_eq_if_mod_eight]
        decide)
    obtain ⟨_, h5next⟩ := forbidden_neighbors hypos hyodd hm (Or.inl rfl) hv
      (d := 5) (by decide) (by decide) (by
        rw [show (-2 : ℤ)*(-1) = 2 by norm_num, jacobiSym.at_two (by decide),
          ZMod.χ₈_nat_eq_if_mod_eight]
        decide)
    have hm3 := hm3_of_neighbors h3prev h3next
    have hm12 : m % 12 = 0 := by omega
    have hm_eq : m = 12 := by omega
    exact h5next (by rw [hm_eq]; decide)
  have hycases : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hycases with hy | hy | hy | hy
  · exact Int.dvd_iff_emod_eq_zero.mpr hy
  · apply (odd_impossible (Int.odd_iff.mpr (by omega)) ?_).elim
    rw [hy, mul_one] at hmy
    omega
  · obtain ⟨⟨h3prev, h5prev, _⟩, h3next, h5next, h13next⟩ :=
      negative_shift_W_neighbor_exclusions hypos hy hm (by simpa only [sub_eq_add_neg] using hv)
    rw [hy] at hmy
    have hm2 : m % 2 = 0 := by omega
    have hm3 := hm3_of_neighbors h3prev h3next
    have hm6 : m % 6 = 0 := by omega
    have hc : m = 6 ∨ m = 12 ∨ m = 18 := by omega
    rcases hc with rfl | rfl | rfl
    · exact (h13next (by decide)).elim
    · exact (h5next (by decide)).elim
    · exact (h5prev (by decide)).elim
  · apply (odd_impossible (Int.odd_iff.mpr (by omega)) ?_).elim
    rw [hy] at hmy
    omega

private theorem odd_of_square_add_sign_even {z s : ℤ} (hs : s = -1 ∨ s = 1)
    (he : (2 : ℤ) ∣ z ^ 2 + s) : Odd z := by
  rw [Int.dvd_iff_emod_eq_zero, pow_two, Int.add_emod, Int.mul_emod] at he
  rw [Int.odd_iff]
  by_contra h
  have hz : z % 2 = 0 := by omega
  rcases hs with rfl | rfl <;> norm_num [hz] at he

/-- The complete positive-shift family at index one. -/
theorem positive_shift_index_one_family {x y z : ℤ} :
    (IsSolution x y z 1 ∧ z ^ 2 + 1 = V y 1) ↔
      ∃ t : ℤ, 0 ≤ t ∧ z = 2*t+1 ∧ y = 2*t^2+2*t+1 ∧ x = 2*y^2+1 := by
  constructor
  · rintro ⟨h, hv⟩
    obtain ⟨hv, hx⟩ := (index_one h).mp hv
    obtain ⟨t, ht⟩ := odd_of_square_add_sign_even (Or.inr rfl)
      (hv ▸ dvd_mul_right (2 : ℤ) y)
    exact ⟨t, by have := h.2.2.1; omega, ht, by rw [ht] at hv; nlinarith only [hv], hx⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    have hz : (2*t+1)^2 + 1 = 2 * (2*t^2+2*t+1) := by ring
    have hy : 0 < 2*t^2+2*t+1 := by positivity
    refine ⟨⟨by nlinarith [sq_nonneg (2*t^2+2*t+1)], hy, by omega, Or.inr rfl, ?_⟩, ?_⟩
    · rw [hz]; ring
    · rwa [V_one]

/-- The complete negative-shift family at index one. -/
theorem negative_shift_index_one_family {x y z : ℤ} :
    (IsSolution x y z (-1) ∧ z ^ 2 + (-1) = V y 1) ↔
      ∃ t : ℤ, 1 ≤ t ∧ z = 2*t+1 ∧ y = 2*t*(t+1) ∧ x = 2*y^2+1 := by
  constructor
  · rintro ⟨h, hv⟩
    obtain ⟨hv, hx⟩ := (index_one h).mp hv
    obtain ⟨t, ht⟩ := odd_of_square_add_sign_even (Or.inl rfl)
      (hv ▸ dvd_mul_right (2 : ℤ) y)
    have ht₀ : 0 ≤ t := by have := h.2.2.1; omega
    have hy : y = 2*t*(t+1) := by rw [ht] at hv; nlinarith only [hv]
    have ht₁ : 1 ≤ t := by
      by_contra! hlt
      have : t = 0 := by omega
      have hypos := h.2.1
      simp [this] at hy
      omega
    exact ⟨t, ht₁, ht, hy, hx⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    have hz : (2*t+1)^2 + (-1) = 2 * (2*t*(t+1)) := by ring
    have htpos : 0 < t := by omega
    have hy : 0 < 2*t*(t+1) := by positivity
    refine ⟨⟨by nlinarith [sq_nonneg (2*t*(t+1))], hy, by omega, Or.inl rfl, ?_⟩, ?_⟩
    · rw [hz]; ring
    · rwa [V_one]

/-- The positive-shift classification under the analytical index bound. -/
theorem positive_shift_classification_of_index_bound
    (hbound : ∀ {x y z : ℤ} {m : ℕ}, IsSolution x y z 1 →
      0 < m → z^2+1 = V y m → m ≤ 80)
    {x y z : ℤ} :
    IsSolution x y z 1 ↔
      ∃ t : ℤ, 0 ≤ t ∧ z = 2*t+1 ∧ y = 2*t^2+2*t+1 ∧ x = 2*y^2+1 := by
  constructor
  · intro h
    obtain ⟨m, hm, _, hv⟩ := parameterization h
    have h1 := (positive_shift_index_one_of_neighbors h hm (hbound h hm hv) hv).1
    exact positive_shift_index_one_family.mp ⟨h, h1 ▸ hv⟩
  · intro h
    exact (positive_shift_index_one_family.mpr h).1

end HaiWalsh
