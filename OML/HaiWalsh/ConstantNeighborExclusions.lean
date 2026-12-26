import OML.HaiWalsh.PellHalfIndexJacobi

/-! The neighboring-index Jacobi restrictions from the odd constant modulus. -/

namespace HaiWalsh

open scoped NumberTheorySymbols

private theorem jacobi_two_half_index (k : ℕ) (hk : 0 < k) :
    J(2 | 4*k+1) = (-1)^k ∧ J(2 | 4*k-1) = (-1)^k := by
  have hp : (4*k+1) % 2 = 1 := by omega
  have hm : (4*k-1) % 2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hp), jacobiSym.at_two (Nat.odd_iff.mpr hm),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight, hp, hm]
  rcases Nat.even_or_odd k with he | ho
  · have hmod : k % 2 = 0 := Nat.even_iff.mp he
    have ha : (4*k+1) % 8 = 1 := by omega
    have hb : (4*k-1) % 8 = 7 := by omega
    simp [ha, hb, he.neg_one_pow]
  · have hmod := Nat.odd_iff.mp ho
    have ha : (4*k+1) % 8 = 5 := by omega
    have hb : (4*k-1) % 8 = 3 := by omega
    simp [ha, hb, ho.neg_one_pow]

private theorem eval_common_jacobi {y : ℤ} (hy : 0 < y) (hyodd : Odd y) (h : ℕ) (hh : 0 < h) :
    J(2*(1+W y (2*h+1)) | (oddPellConstantQuotient y h).toNat) = J(2 | 2*h+1) := by
  rcases Nat.even_or_odd h with he | ho
  · obtain ⟨k, hk⟩ := he
    have h₀ : h = 2*k := by omega
    have hkpos : 0 < k := by omega
    rw [h₀, show 2*(2*k)+1 = 4*k+1 by omega,
      jacobi_odd_constant_plus hy hyodd k hkpos, (jacobi_two_half_index k hkpos).1]
  · obtain ⟨k, hk⟩ := ho
    have h₀ : h = 2*(k+1)-1 := by omega
    have he : 2*(2*(k+1)-1)+1 = 4*(k+1)-1 := by omega
    rw [h₀, he, jacobi_odd_constant_minus hy hyodd (k+1) (by omega),
      (jacobi_two_half_index (k+1) (by omega)).2]

private theorem square_modEq_of_neighbor {y z s : ℤ} {m h : ℕ} (hm : 0 < m)
    (hv : z^2+s = V y m) (hd : 2*h+1 ∣ 2*m-1 ∨ 2*h+1 ∣ 2*m+1) :
    let C := oddPellConstantQuotient y h
    let U := y*W y (2*h+1)
    (z^2 ≡ U-s [ZMOD C]) ∨ (z^2 ≡ -U-s [ZMOD C]) := by
  have factor {n : ℕ} (hn : Odd n) (hd : 2*h+1 ∣ n) :
      ∃ j : ℕ, n = (2*h+1)*(2*j+1) := by
    obtain ⟨k, rfl⟩ := hd
    obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hn).2
    exact ⟨j, by rw [hj]⟩
  rcases hd with hd | hd
  · obtain ⟨j, hj⟩ := factor (Nat.odd_iff.mpr (by omega)) hd
    have hc := (W_neighbor_constant_congruences y h j).1
    rw [show (2*h+1)*(2*j+1)+1 = 2*m by omega,
      ← show V y m = W y (2*m) from rfl, ← hv] at hc
    exact Or.inl (by simpa only [add_sub_cancel_right] using hc.sub_right s)
  · obtain ⟨j, hj⟩ := factor (Nat.odd_iff.mpr (by omega)) hd
    have hc := (W_neighbor_constant_congruences y h j).2.1
    rw [show (2*h+1)*(2*j+1)-1 = 2*m by omega,
      ← show V y m = W y (2*m) from rfl, ← hv] at hc
    exact Or.inr (by simpa only [add_sub_cancel_right] using hc.sub_right s)

/-- For odd parameter, each odd divisor greater than one of either neighbor
has Jacobi symbol one for numerator minus twice the shift. -/
theorem jacobi_neighbor_divisor_eq_one {y z s : ℤ} {m d : ℕ}
    (hy : 0 < y) (hyodd : Odd y) (hm : 0 < m) (hs : s = -1 ∨ s = 1)
    (hv : z^2+s = V y m) (hd : 1 < d) (hdodd : Odd d)
    (hdiv : d ∣ 2*m-1 ∨ d ∣ 2*m+1) : J(-2*s | d) = 1 := by
  obtain ⟨h, rfl⟩ := hdodd
  have hh : 0 < h := by omega
  let d := 2*h+1
  let C := oddPellConstantQuotient y h
  let U := y*W y d
  have hdodd : Odd d := ⟨h, rfl⟩
  have hCpos : 0 < C := oddPellConstantQuotient_pos hy h
  have hCmod := (odd_pell_constant_mod_four hyodd h).1
  change C % 4 = (2*(h : ℤ)+1) % 4 at hCmod
  have hCodd : Odd C.toNat := by
    rw [Nat.odd_iff]
    exact_mod_cast (show (↑(C.toNat % 2) : ℤ) = 1 by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hCpos.le, Nat.cast_ofNat]
      omega)
  have hc4 : C.toNat % 4 = d % 4 := by
    exact_mod_cast (show (↑(C.toNat % 4) : ℤ) = ↑(d % 4) by
      rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg hCpos.le, Nat.cast_ofNat]
      simpa [d] using hCmod)
  have hχ : ZMod.χ₄ C.toNat = ZMod.χ₄ d := by
    rw [ZMod.χ₄_nat_mod_four C.toNat, hc4, ← ZMod.χ₄_nat_mod_four d]
  have eval := eval_common_jacobi hy hyodd h hh
  obtain ⟨⟨_, hplus⟩, _, hminus⟩ := jacobi_odd_constant_one_add_sub hy hyodd h
  have hJp : J(1+U | C.toNat) = J(2 | d) := hplus.trans eval
  have hJm : J(1-U | C.toNat) = J(2 | d) := hminus.trans eval
  have hJz : J(z^2 | C.toNat) = J(-2*s | d) := by
    have compare {v : ℤ} (hc : z^2 ≡ v [ZMOD C]) : J(z^2 | C.toNat) = J(v | C.toNat) :=
      jacobiSym.mod_left' (b := C.toNat) (by rwa [Int.toNat_of_nonneg hCpos.le])
    rcases square_modEq_of_neighbor hm hv hdiv with hc | hc
    · rw [compare hc]
      rcases hs with rfl | rfl
      · rw [show U - (-1) = 1+U by ring, hJp]
        norm_num
      · rw [show U - 1 = -(1-U) by ring, jacobiSym.neg _ hCodd, hJm, hχ]
        rw [show (-2 : ℤ)*1 = (-1)*2 by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hdodd]
    · rw [compare hc]
      rcases hs with rfl | rfl
      · rw [show -U - (-1) = 1-U by ring, hJm]
        norm_num
      · rw [show -U - 1 = -(1+U) by ring, jacobiSym.neg _ hCodd, hJp, hχ]
        rw [show (-2 : ℤ)*1 = (-1)*2 by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hdodd]
  have hp : IsCoprime (2 : ℤ) (d : ℤ) :=
    (show Odd (d : ℤ) by exact_mod_cast hdodd).isCoprime_two.symm
  have hcop : IsCoprime (-2*s) (d : ℤ) := by
    rcases hs with rfl | rfl <;> norm_num [hp, hp.neg_left]
  have hn := jacobiSym.ne_zero (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  rw [jacobiSym.pow_left] at hJz
  rcases jacobiSym.trichotomy z C.toNat with he | he | he
  · exact (hn (by simpa [he] using hJz.symm)).elim
  · simpa [he] using hJz.symm
  · simpa [he] using hJz.symm

end HaiWalsh
