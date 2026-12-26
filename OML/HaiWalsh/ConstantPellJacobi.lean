import OML.HaiWalsh.ConstantPellCongruence
import OML.HaiWalsh.PellJacobiSymbols

/-! The two equal Jacobi symbols in the odd constant coefficient argument. -/

namespace HaiWalsh

open scoped NumberTheorySymbols

private theorem W_odd_of_twice_zero {R : Type*} [CommRing R] {y : R} (hy : 2*y = 0)
    (h : ℕ) : W y (2*h+1) = 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)+1 = (2*h+1)+2 by omega, W_step, hy, zero_mul, zero_add, ih]

private theorem isCoprime_of_no_common_prime (a b : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have hd' : (p : ℤ) ∣ (a.gcd b : ℤ) := by exact_mod_cast hd
  exact h p hp (hd'.trans (Int.gcd_dvd_left a b)) (hd'.trans (Int.gcd_dvd_right a b))

private theorem coprime_one_plus_B {y C : ℤ} {h : ℕ} (hC : Odd C)
    (hn : (y*W y (2*h+1))^2 + W y (2*h+1)^2 ≡ 1 [ZMOD C]) :
    IsCoprime (1 + W y (2*h+1)) C := by
  apply isCoprime_of_no_common_prime
  intro p hp hB hpC
  let : Fact p.Prime := ⟨hp⟩
  let b := W y (2*h+1)
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have := Int.odd_iff.mp hC
    omega
  have hBzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (1+b) p).mpr hB
  push_cast at hBzero
  have hBm : (b : ZMod p) = -1 := by linear_combination hBzero
  have hn' := (ZMod.intCast_eq_intCast_iff ((y*b)^2+b^2) 1 p).mpr (hn.of_dvd hpC)
  push_cast at hn'
  rw [hBm] at hn'
  have hy_sq : (y : ZMod p)^2 = 0 := by linear_combination hn'
  have hy' : (y : ZMod p) = 0 :=
    (mul_eq_zero.mp (by simpa only [pow_two] using hy_sq)).elim id id
  have hb' : (b : ZMod p) = 1 := by
    change (↑(W y (2*h+1)) : ZMod p) = 1
    rw [show (↑(W y (2*h+1)) : ZMod p) = W (y : ZMod p) (2*h+1)
      from map_W (Int.castRingHom (ZMod p)) y _]
    exact W_odd_of_twice_zero (by rw [hy', mul_zero]) h
  have hp_dvd_two : (p : ℤ) ∣ 2 := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 p).mp
    push_cast
    exact hBm.symm.trans hb'
  have hp' : p ∣ 2 := by exact_mod_cast hp_dvd_two
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp' |>.resolve_left hp.ne_one)

private theorem coprime_of_mul_modEq_one {a b C : ℤ}
    (h : a*b ≡ 1 [ZMOD C]) : IsCoprime a C := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨b, k, by linear_combination -hk⟩

private theorem jacobi_one_add_of_norm {y B v C : ℤ} (hC : 0 ≤ C) (hodd : Odd C)
    (hcop : IsCoprime (1+B) C) (hv : v^2+B^2 ≡ 1 [ZMOD C])
    (hB : (y^2+1)*B^2 ≡ 1 [ZMOD C]) :
    IsCoprime (1+v) C ∧ J(1+v | C.toNat) = J(2*(1+B) | C.toNat) := by
  have hprod : (1+v)*(1-v) ≡ B^2 [ZMOD C] := by
    convert (hv.sub_left 1).add_right (B^2) using 1 <;> ring
  have hunit : (1+v)*((1-v)*(y^2+1)) ≡ 1 [ZMOD C] := by
    convert (hprod.mul_left (y^2+1)).trans hB using 1; ring
  have hvC := coprime_of_mul_modEq_one hunit
  have htwo : IsCoprime (2*(1+B)) C := hodd.isCoprime_two.symm.mul_left hcop
  have hsq : (1+v+B)^2 ≡ (1+v)*(2*(1+B)) [ZMOD C] := by
    convert hv.add_right ((1+v)*(2*(1+B))-1) using 1 <;> ring
  have hJ := jacobiSym.mod_left' (b := C.toNat) (by rwa [Int.toNat_of_nonneg hC] :
    ((1+v+B)^2) % (C.toNat : ℤ) = ((1+v)*(2*(1+B))) % (C.toNat : ℤ))
  rw [jacobiSym.pow_left, jacobiSym.mul_left] at hJ
  have sign (a : ℤ) (ha : IsCoprime a C) : J(a | C.toNat) = 1 ∨ J(a | C.toNat) = -1 := by
    apply jacobiSym.eq_one_or_neg_one
    rw [Int.toNat_of_nonneg hC]
    exact Int.isCoprime_iff_gcd_eq_one.mp ha
  refine ⟨hvC, ?_⟩
  rcases jacobiSym.trichotomy (1+v+B) C.toNat with ha | ha | ha <;>
    rcases sign _ hvC with hv₁ | hv₁ <;> rcases sign _ htwo with ht | ht <;>
    first | exact hv₁.trans ht.symm | norm_num [ha, hv₁, ht] at hJ

/-- The two signed numerators are coprime to the odd constant quotient and
have the same Jacobi symbol as twice one plus the square-root coefficient. -/
theorem jacobi_odd_constant_one_add_sub {y : ℤ} (hy : 0 < y) (hyodd : Odd y) (h : ℕ) :
    let C := oddPellConstantQuotient y h
    let B := W y (2*h+1)
    (IsCoprime (1+y*B) C ∧ J(1+y*B | C.toNat) = J(2*(1+B) | C.toNat)) ∧
      (IsCoprime (1-y*B) C ∧ J(1-y*B | C.toNat) = J(2*(1+B) | C.toNat)) := by
  let C := oddPellConstantQuotient y h
  let B := W y (2*h+1)
  have hCpos : 0 < C := oddPellConstantQuotient_pos hy h
  have hc := (odd_pell_constant_mod_four hyodd h).1
  change C % 4 = (2*(h : ℤ)+1) % 4 at hc
  have hCodd : Odd C := Int.odd_iff.mpr (by omega)
  have hn := (W_neighbor_constant_congruences y h 0).2.2
  change (y*B)^2+B^2 ≡ 1 [ZMOD C] at hn
  have hB : (y^2+1)*B^2 ≡ 1 [ZMOD C] := by convert hn using 1; ring
  have hcop := coprime_one_plus_B hCodd hn
  refine ⟨jacobi_one_add_of_norm hCpos.le hCodd hcop hn hB, ?_⟩
  have hnneg : (-(y*B))^2+B^2 ≡ 1 [ZMOD C] := by simpa only [neg_sq] using hn
  simpa only [sub_eq_add_neg] using jacobi_one_add_of_norm hCpos.le hCodd hcop hnneg hB

end HaiWalsh
