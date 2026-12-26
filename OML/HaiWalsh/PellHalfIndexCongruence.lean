import OML.HaiWalsh.PellHalfIndex
import OML.HaiWalsh.OddPellConstant
import Mathlib.RingTheory.Coprime.Lemmas

/-! The two comparison moduli in the odd constant coefficient argument. -/

namespace HaiWalsh

open QuadraticAlgebra

private theorem W_odd_mod_parameter (y : ℤ) (h : ℕ) :
    W y (2*h+1) ≡ 1 [ZMOD y] := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)+1 = (2*h+1)+2 by omega, W_step]
    have hz : 2*y*W y (2*h+1+1) ≡ 0 [ZMOD y] :=
      Int.modEq_zero_iff_dvd.mpr ⟨2*W y (2*h+1+1), by ring⟩
    simpa only [zero_add] using hz.add ih

private theorem T_mod_parameter (y : ℤ) (k : ℕ) :
    T y k ≡ 1 [ZMOD y] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [T_succ]
    have h : T y k + y*(2*y*T y k + (y^2+1)*2*V y k) ≡ T y k [ZMOD y] :=
      Int.modEq_iff_dvd.mpr ⟨-(2*y*T y k + (y^2+1)*2*V y k), by ring⟩
    convert h.trans ih using 1; ring

private theorem coprime_of_mod_parameter {y g : ℤ} (h : g ≡ 1 [ZMOD y]) :
    IsCoprime y g := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨k, 1, by linear_combination -hk⟩

private theorem map_T_of_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (y : R) (k : ℕ) : f (T y k) = T (f y) k := by
  simp only [T, V, map_sub, map_mul, map_W]

private theorem pell_even_sq_of_re_zero {R : Type*} [CommRing R] {y : R} {k : ℕ}
    (ht : T y k = 0) : (pellUnit y ^ (2*k))^2 = -1 := by
  let a := pellUnit y ^ (2*k)
  have hre : a.re = 0 := (pell_even_constant_eq y k).trans ht
  have hn : a.norm = 1 := by
    change (pellUnit y ^ (2*k)).norm = 1
    rw [map_pow, pellUnit_norm, pow_mul, neg_one_sq, one_pow]
  have hs : star a = -a := by
    ext
    · simp only [re_star, re_neg, hre, zero_mul, add_zero, neg_zero]
    · simp only [im_star, im_neg]
  have h := algebraMap_norm_eq_mul_star a
  rw [hn, map_one, hs, mul_neg, ← pow_two] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private theorem pell_odd_sq_of_im_zero {R : Type*} [CommRing R] {y : R} {k : ℕ}
    (hk : Odd k) (hw : W y k = 0) : (pellUnit y ^ k)^2 = -1 := by
  let a := pellUnit y ^ k
  have him : a.im = 0 := (pell_pow_coords y k).2.trans hw
  have hn : a.norm = -1 := by
    change (pellUnit y ^ k).norm = -1
    rw [map_pow, pellUnit_norm, hk.neg_one_pow]
  have hs : star a = a := by
    ext
    · simp only [re_star, him, mul_zero, add_zero]
    · simp only [im_star, him, neg_zero]
  have h := algebraMap_norm_eq_mul_star a
  rw [hn, map_neg, map_one, hs, ← pow_two] at h
  exact h.symm

private theorem pell_re_neighbors_of_sq_neg_one {R : Type*} [CommRing R] (y : R)
    {k : ℕ} (hk : 0 < k) (hs : (pellUnit y ^ k)^2 = -1) :
    (pellUnit y ^ (2*k+1)).re = -y ∧ (pellUnit y ^ (2*k-1)).re = y := by
  have hp : pellUnit y ^ (2*k) = -1 := by
    rw [Nat.mul_comm, pow_mul, hs]
  constructor
  · rw [pow_succ (pellUnit y) (2*k), hp, neg_mul, one_mul, re_neg]
    rfl
  · have hk' : 1 ≤ 2*k := by omega
    rw [pell_pow_pred y hk', hp, neg_mul, one_mul, re_neg]
    change -(-y) = y
    exact neg_neg y

private theorem constant_quotient_modEq_of_re {y g a : ℤ} {h : ℕ}
    (hcop : IsCoprime y g)
    (hre : (pellUnit (y : ZMod g.natAbs) ^ (2*h+1)).re = (y : ZMod g.natAbs) * ↑a) :
    oddPellConstantQuotient y h ≡ a [ZMOD g] := by
  have hcast : (↑(y*oddPellConstantQuotient y h) : ZMod g.natAbs) = ↑(y*a) := by
    rw [Int.cast_mul, Int.cast_mul, show (↑(oddPellConstantQuotient y h) : ZMod g.natAbs) =
      oddPellConstantQuotient (y : ZMod g.natAbs) h from
        map_oddPellConstantQuotient (Int.castRingHom (ZMod g.natAbs)) y h, ← pell_odd_constant_eq]
    exact hre
  have hd : g ∣ y*a-y*oddPellConstantQuotient y h := Int.natAbs_dvd.mp
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast)
  rw [← mul_sub] at hd
  exact Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hd)

private theorem T_sq_mod_T (y : ℤ) (k : ℕ) :
    (pellUnit (y : ZMod (T y k).natAbs) ^ (2*k))^2 = -1 := by
  apply pell_even_sq_of_re_zero
  rw [← show (↑(T y k) : ZMod (T y k).natAbs) = T (y : ZMod (T y k).natAbs) k from
    map_T_of_ringHom (Int.castRingHom (ZMod (T y k).natAbs)) y k]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)

private theorem W_sq_mod_W (y : ℤ) {t : ℕ} (ht : Odd t) :
    (pellUnit (y : ZMod (W y t).natAbs) ^ t)^2 = -1 := by
  apply pell_odd_sq_of_im_zero ht
  rw [← show (↑(W y t) : ZMod (W y t).natAbs) = W (y : ZMod (W y t).natAbs) t from
    map_W (Int.castRingHom (ZMod (W y t).natAbs)) y t]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)

/-- The normalized quotient at exponent (4k+1) compared with both half-index
moduli. -/
theorem odd_constant_comparison_plus (y : ℤ) (k : ℕ) (hk : 0 < k) :
    (oddPellConstantQuotient y (2*k) ≡ -1 [ZMOD T y k]) ∧
      (oddPellConstantQuotient y (2*k) ≡ 1 [ZMOD W y (2*k+1)]) := by
  have hr : 0 < 2*k := by omega
  constructor
  · apply constant_quotient_modEq_of_re (coprime_of_mod_parameter (T_mod_parameter y k))
    simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] using
      (pell_re_neighbors_of_sq_neg_one _ hr (T_sq_mod_T y k)).1
  · apply constant_quotient_modEq_of_re (coprime_of_mod_parameter (W_odd_mod_parameter y k))
    have ht : Odd (2*k+1) := ⟨k, rfl⟩
    have htpos : 0 < 2*k+1 := by omega
    have he : 2*(2*k+1)-1 = 2*(2*k)+1 := by omega
    simpa only [he, Int.cast_one, mul_one] using
      (pell_re_neighbors_of_sq_neg_one _ htpos (W_sq_mod_W y ht)).2

/-- The normalized quotient at exponent (4k-1) compared with both half-index
moduli. -/
theorem odd_constant_comparison_minus (y : ℤ) (k : ℕ) (hk : 0 < k) :
    (oddPellConstantQuotient y (2*k-1) ≡ 1 [ZMOD T y k]) ∧
      (oddPellConstantQuotient y (2*k-1) ≡ -1 [ZMOD W y (2*k-1)]) := by
  have hr : 0 < 2*k := by omega
  have he : 2*(2*k-1)+1 = 2*(2*k)-1 := by omega
  constructor
  · apply constant_quotient_modEq_of_re (coprime_of_mod_parameter (T_mod_parameter y k))
    rw [he, Int.cast_one, mul_one]
    exact (pell_re_neighbors_of_sq_neg_one _ hr (T_sq_mod_T y k)).2
  · have hodd : Odd (2*k-1) := ⟨k-1, by omega⟩
    have hpos : 0 < 2*k-1 := by omega
    have hc : W y (2*k-1) ≡ 1 [ZMOD y] := by
      simpa only [show 2*(k-1)+1 = 2*k-1 by omega] using W_odd_mod_parameter y (k-1)
    apply constant_quotient_modEq_of_re (coprime_of_mod_parameter hc)
    simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] using
      (pell_re_neighbors_of_sq_neg_one _ hpos (W_sq_mod_W y hodd)).1

end HaiWalsh
