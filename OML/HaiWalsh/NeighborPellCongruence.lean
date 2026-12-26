import OML.HaiWalsh.Pell
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The Pell coefficient identities underlying reduction modulo an odd-index
coefficient in the sign classification. -/

namespace HaiWalsh

open QuadraticAlgebra

variable {R : Type*} [CommRing R]

abbrev PellAlgebra (y : R) := QuadraticAlgebra R (y ^ 2 + 1) 0

def pellUnit (y : R) : PellAlgebra y := ⟨y, 1⟩

theorem pell_pow_coords (y : R) (n : ℕ) :
    (pellUnit y ^ n).re = W y (n+1) - y * W y n ∧
      (pellUnit y ^ n).im = W y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (pellUnit y) n]
    simp only [re_mul, im_mul, ih.1, ih.2]
    change (W y (n+1) - y * W y n) * y + (y^2+1) * W y n * 1 =
        W y (n+1+1) - y * W y (n+1) ∧
      (W y (n+1) - y * W y n) * 1 + W y n * y + 0 * W y n * 1 = W y (n+1)
    rw [W_step]
    constructor <;> ring

/-- The inverse of the negative-norm Pell unit. -/
def pellUnitInverse (y : R) : PellAlgebra y := ⟨-y, 1⟩

theorem pellUnit_mul_inverse (y : R) : pellUnit y * pellUnitInverse y = 1 := by
  ext
  · change y * (-y) + (y^2+1)*1*1 = 1
    ring
  · change y * 1 + 1 * (-y) + 0*1*1 = 0
    ring

theorem pellUnit_norm (y : R) : (pellUnit y).norm = -1 := by
  change y*y + 0*y*1 - (y^2+1)*1*1 = -1
  ring

theorem pell_pow_pred (y : R) {n : ℕ} (hn : 1 ≤ n) :
    pellUnit y ^ (n-1) = pellUnit y ^ n * pellUnitInverse y := by
  calc
    _ = pellUnit y ^ ((n-1)+1) * pellUnitInverse y := by
      rw [pow_succ (pellUnit y) (n-1), mul_assoc, pellUnit_mul_inverse, mul_one]
    _ = _ := by rw [Nat.sub_add_cancel hn]

/-- The coefficient of the square root at an odd exponent is a sum of two
consecutive squares. -/
theorem W_odd_eq_sum_squares (y : R) (h : ℕ) :
    W y (2*h+1) = W y (h+1) ^ 2 + W y h ^ 2 := by
  rw [← (pell_pow_coords y _).2, show 2*h+1 = h+(h+1) by omega, pow_add, im_mul]
  simp only [pell_pow_coords, W_step]
  ring

/-- The neighboring Pell coefficients modulo the square-root coefficient
of the odd exponent (2h+1). The theorem works in any quotient ring
in which that coefficient vanishes. -/
theorem W_neighbors_of_odd_coefficient_zero (y : R) (h j : ℕ)
    (hd : W y (2*h+1) = 0) :
    W y h * W y ((2*h+1)*(2*j+1)+1) = (-1)^(h+1+j) * W y (h+1) ∧
      W y h * W y ((2*h+1)*(2*j+1)-1) = (-1)^(h+1+j) * W y (h+1) := by
  let u := pellUnit y
  let c := (u ^ (2*h+1)).re
  have hun : u.norm = -1 := pellUnit_norm y
  have hdscalar : u ^ (2*h+1) = algebraMap R (PellAlgebra y) c := by
    ext
    · rfl
    · exact (pell_pow_coords y _).2.trans hd
  have hcsq : c ^ 2 = -1 := by
    have hnorm := congrArg (norm : PellAlgebra y →* R) hdscalar
    rw [map_pow, hun, QuadraticAlgebra.norm_algebraMap, pow_succ, pow_mul] at hnorm
    simpa using hnorm.symm
  have hcodd : c ^ (2*j+1) = (-1)^j*c := by rw [pow_succ, pow_mul, hcsq]
  have hhalf : u ^ (2*h+1) * star (u ^ h) = u ^ (h+1) * algebraMap R (PellAlgebra y) ((-1)^h) := by
    rw [show 2*h+1 = h+1+h by omega, pow_add, mul_assoc, ← algebraMap_norm_eq_mul_star,
      map_pow, hun]
  have hhalf_im := congrArg (QuadraticAlgebra.im : PellAlgebra y → R) hhalf
  rw [hdscalar, im_mul, im_mul] at hhalf_im
  simp only [algebraMap_re, algebraMap_im, im_star, zero_mul,
    mul_zero, zero_add, add_zero] at hhalf_im
  have hu_im (n : ℕ) : (u ^ n).im = W y n := (pell_pow_coords y n).2
  rw [hu_im, hu_im] at hhalf_im
  have hrelation : W y h * c = (-1)^(h+1) * W y (h+1) := by
    rw [pow_succ]
    linear_combination -hhalf_im
  have hpower : u ^ ((2*h+1)*(2*j+1)) = algebraMap R (PellAlgebra y) ((-1)^j * c) := by
    rw [pow_mul, hdscalar, ← map_pow, hcodd]
  have hnext : W y ((2*h+1)*(2*j+1)+1) = (-1)^j * c := by
    rw [← (pell_pow_coords y _).2, pow_succ u ((2*h+1)*(2*j+1)), hpower, im_mul]
    simp only [algebraMap_re, algebraMap_im, zero_mul, mul_zero, add_zero]
    change (-1)^j * c * 1 = _
    rw [mul_one]
  have hpos : 1 ≤ (2*h+1)*(2*j+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hprev : W y ((2*h+1)*(2*j+1)-1) = (-1)^j * c := by
    rw [← (pell_pow_coords y _).2, pell_pow_pred y hpos, hpower, im_mul]
    simp only [algebraMap_re, algebraMap_im, zero_mul, mul_zero, add_zero]
    change (-1)^j * c * 1 = _
    rw [mul_one]
  have hresult : W y h * ((-1)^j*c) = (-1)^(h+1+j) * W y (h+1) := by
    rw [show W y h * ((-1)^j*c) = (-1)^j * (W y h * c) by ring, hrelation, pow_add]
    ring
  exact ⟨hnext ▸ hresult, hprev ▸ hresult⟩

/-- The two neighboring congruences modulo the actual integer coefficient. -/
theorem W_neighbor_congruences (y : ℤ) (h j : ℕ) :
    let G := W y (2*h+1)
    (W y h * W y ((2*h+1)*(2*j+1)+1) ≡ (-1)^(h+1+j) * W y (h+1) [ZMOD G]) ∧
      (W y h * W y ((2*h+1)*(2*j+1)-1) ≡ (-1)^(h+1+j) * W y (h+1) [ZMOD G]) := by
  let G := W y (2*h+1)
  let N := G.natAbs
  have hn : (G : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd G N).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  have hc (n : ℕ) : (↑(W y n) : ZMod N) = W (y : ZMod N) n :=
    map_W (Int.castRingHom (ZMod N)) y n
  have hzero : W (y : ZMod N) (2*h+1) = 0 := (hc _).symm.trans hn
  obtain ⟨hl, hr⟩ := W_neighbors_of_odd_coefficient_zero (y : ZMod N) h j hzero
  have lift {a b : ℤ} (he : (a : ZMod N) = (b : ZMod N)) : a ≡ b [ZMOD G] :=
    Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he))
  constructor
  · apply lift
    push_cast
    simpa only [hc] using hl
  · apply lift
    push_cast
    simpa only [hc] using hr

end HaiWalsh
