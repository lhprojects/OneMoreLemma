import OML.HaiWalsh.IndexEnumeration
import Mathlib.Data.Nat.Factorization.Basic

/-! The congruences at two, three, and five used in the spectral contact estimates. -/

namespace HaiWalsh

private theorem spectral_two_y_dvd (y : ℤ) (m : ℕ) : 2*y ∣ V y m := by
  simpa only [V_one] using V_dvd_of_dvd y (show 1 ∣ m from one_dvd m)

/-- The shifted square root in the Pell coefficient equation is odd. -/
theorem spectral_odd_square_root {m : ℕ} {y z s : ℤ} (hs : s = -1 ∨ s = 1)
    (hv : z^2+s = V y m) : Odd z := by
  have hd : (2 : ℤ) ∣ V y m := (dvd_mul_right (2 : ℤ) y).trans (spectral_two_y_dvd y m)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (V y m) 2).mpr hd
  rw [← hv, Int.cast_add, Int.cast_pow] at he
  apply ZMod.intCast_eq_one_iff_odd.mp
  rcases hs with rfl | rfl
  · have H : ∀ a : ZMod 2, a^2 + (-1) = 0 → a = 1 := by decide
    exact H z (by simpa using he)
  · have H : ∀ a : ZMod 2, a^2 + 1 = 0 → a = 1 := by decide
    exact H z (by simpa using he)

private theorem spectral_square_congruence {q : ℕ} {x y z s : ℤ} (hs : s = -1 ∨ s = 1)
    (hx : x^2-1 = (y^2+1)*(z^2+s)^2) (hz : (z : ZMod q)^2 = 0) :
    (x : ZMod q)^2 = (y : ZMod q)^2+2 := by
  have h := congrArg (Int.castRingHom (ZMod q)) hx
  rw [map_sub, map_pow, map_one, map_mul, map_add, map_pow, map_pow, map_add, map_pow] at h
  simp only [map_one] at h
  change (x : ZMod q)^2-1 = ((y : ZMod q)^2+1)*((z : ZMod q)^2+(s : ZMod q))^2 at h
  rw [hz, zero_add] at h
  rcases hs with rfl | rfl
  · simp only [Int.cast_neg, Int.cast_one, neg_one_sq, mul_one] at h
    linear_combination h
  · simp only [Int.cast_one, one_pow, mul_one] at h
    linear_combination h

/-- At three the parameter is a unit and the successor of the discriminant
is divisible by nine whenever the square root is divisible by three. -/
theorem spectral_contact_three {m : ℕ} {x y z s : ℤ} (hs : s = -1 ∨ s = 1)
    (hx : x^2-1 = (y^2+1)*(z^2+s)^2) (hv : z^2+s = V y m)
    (hz : (3 : ℤ) ∣ z) : ¬(3 : ℤ) ∣ y ∧ (9 : ℤ) ∣ y^2+2 := by
  constructor
  · intro hy
    have hV : (3 : ℤ) ∣ V y m := (dvd_mul_of_dvd_right hy 2).trans (spectral_two_y_dvd y m)
    rw [← hv] at hV
    have hpow : (3 : ℤ) ∣ z^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hz z
    have hsign : (3 : ℤ) ∣ s := (dvd_add_right hpow).mp hV
    rcases hs with rfl | rfl <;> norm_num at hsign
  · have hpow : (9 : ℤ) ∣ z^2 := by
      have hh := pow_dvd_pow_of_dvd hz 2
      norm_num at hh
      exact hh
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (z^2) 9).mpr hpow
    rw [Int.cast_pow] at hzero
    have H : ∀ a b : ZMod 9, a^2 = b^2+2 → b^2+2 = 0 := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y^2+2) 9).mp
    rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat]
    exact H x y (spectral_square_congruence hs hx hzero)

/-- At five, divisibility of the square root forces divisibility of the Pell discriminant. -/
theorem spectral_contact_five {x y z s : ℤ} (hs : s = -1 ∨ s = 1)
    (hx : x^2-1 = (y^2+1)*(z^2+s)^2) (hz : (5 : ℤ) ∣ z) :
    (5 : ℤ) ∣ y^2+1 := by
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mpr hz
  have H : ∀ a b : ZMod 5, a^2 = b^2+2 → b^2+1 = 0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y^2+1) 5).mp
  rw [Int.cast_add, Int.cast_pow, Int.cast_one]
  exact H x y (spectral_square_congruence hs hx (by simp [hzero]))

/-- The factorization exponents responsible for the small losses in the discriminant term. -/
theorem spectral_discriminant_small_prime_exponents (y : ℕ) :
    (y^2+1).factorization 3 = 0 ∧ (y^2+1).factorization 2 ≤ 1 ∧
      ((y^2+1)*(y^2+2)).factorization 2 = 1 := by
  have h₃ : ¬ 3 ∣ y^2+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (y^2+1) 3).mpr h
    push_cast at hz
    exact (show ∀ a : ZMod 3, a^2+1 ≠ 0 by decide) y hz
  have h₂ : 2 ∣ (y^2+1)*(y^2+2) := by
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    push_cast
    exact (show ∀ a : ZMod 2, (a^2+1)*(a^2+2) = 0 by decide) y
  have h₄ : ¬4 ∣ (y^2+1)*(y^2+2) := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff ((y^2+1)*(y^2+2)) 4).mpr h
    push_cast at hz
    exact (show ∀ a : ZMod 4, (a^2+1)*(a^2+2) ≠ 0 by decide) y hz
  have hn : (y^2+1)*(y^2+2) ≠ 0 := by positivity
  have hh₁ := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using h₂)
  have hh₂ : ¬2 ≤ ((y^2+1)*(y^2+2)).factorization 2 :=
    fun h => h₄ ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  have he : ((y^2+1)*(y^2+2)).factorization 2 = 1 := by omega
  have hle : (y^2+1).factorization 2 ≤ ((y^2+1)*(y^2+2)).factorization 2 :=
    Nat.factorization_le_factorization_mul_left (by positivity : y^2+2 ≠ 0) 2
  exact ⟨Nat.factorization_eq_zero_of_not_dvd h₃, hle.trans he.le, he⟩

end HaiWalsh
