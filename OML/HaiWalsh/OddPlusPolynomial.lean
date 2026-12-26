import OML.HaiWalsh.ShiftedPellFieldCoefficients
import Mathlib.Algebra.Ring.Int.Parity

/-! The common shifted Pell polynomial in the odd-exponent classification. -/

namespace HaiWalsh

open Polynomial

/-- Pell parameterization above a square for a nonnegative second
coordinate of any form. -/
theorem plus_discriminant_pell_parameterization {x y v : ℤ}
    (hx : 1 < x) (hy : 0 < y) (hv : 0 ≤ v) (he : x^2-1 = (y^2+1)*v^2) :
    ∃ m : ℕ, 0 < m ∧ x = T y m ∧ v = V y m := by
  let a := Pell.Solution₁.mk (d := y^2+1) x v (by linarith only [he])
  obtain ⟨m, hm⟩ := (fundamental_isFundamental hy).eq_pow_of_nonneg
    (a := a) (by change 0 < x; omega) (by exact hv)
  have hX : x = (fundamental y ^ m).x := congrArg Pell.Solution₁.x hm
  have hY : v = (fundamental y ^ m).y := congrArg Pell.Solution₁.y hm
  have hmpos : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    simp [hm0] at hX
    omega
  exact ⟨m, hmpos, hX.trans (fundamental_pow y m).1, hY.trans (fundamental_pow y m).2⟩

/-- Reversing the argument negates the odd companion polynomial and
preserves the constant one of the shifted polynomial. -/
theorem shiftedPellCurve_eval_neg {m : ℕ} (hm : 0 < m) (t : ℤ) :
    (shiftedPellCurve m).eval (-t) = 2-(shiftedPellCurve m).eval t := by
  rw [shiftedPellCurve_binomial_expansion hm]
  simp only [eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have H : (∑ j ∈ Finset.range m, (Nat.choose (2*m-1-j) j : ℤ)*(-t)^(2*m-1-2*j)) =
      -(∑ j ∈ Finset.range m, (Nat.choose (2*m-1-j) j : ℤ)*t^(2*m-1-2*j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hodd : Odd (2*m-1-2*j) := ⟨m-1-j, by omega⟩
    rw [hodd.neg_pow]
    ring
  rw [H]
  ring

/-- At odd exponent the two shifts have the identical polynomial
equation after signing both the abscissa and the ordinate. -/
theorem shiftedPellCurve_of_odd_power_shift {m p : ℕ} (hm : 0 < m) (hp : Odd p)
    {y Z s : ℤ} (hs : s = -1 ∨ s = 1) (h : Z^p+s = V y m) :
    (shiftedPellCurve m).eval (-2*s*y) = (-s*Z)^p := by
  rcases hs with rfl | rfl
  · rw [show -2 * (-1) * y = 2*y by ring, show -(-1)*Z = Z by ring,
      eval_shiftedPellCurve, ← h]
    ring
  · rw [show -2 * 1 * y = -(2*y) by ring, show -(1 : ℤ)*Z = -Z by ring,
      shiftedPellCurve_eval_neg hm, eval_shiftedPellCurve, ← h, hp.neg_pow]
    ring

/-- An even abscissa maps to an odd value, so a positive-exponent root
of that value is odd. -/
theorem odd_ordinate_of_shiftedPellCurve {m p : ℕ} (hp : 0 < p) {a w : ℤ}
    (ha : Even a) (h : (shiftedPellCurve m).eval a = w^p) : Odd w := by
  let ρ := Int.castRingHom (ZMod 2)
  have ha0 : ρ a = 0 := by
    obtain ⟨b, hb⟩ := ha
    rw [hb, map_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have H := congrArg ρ h
  rw [map_pow, ← Polynomial.eval_map_apply, shiftedPellCurve_map_mod_two, ha0] at H
  simp at H
  rw [← Int.not_even_iff_odd]
  rintro ⟨c, hc⟩
  have hw : ρ w = 0 := by
    rw [hc, map_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  change (1 : ZMod 2) = ρ w ^ p at H
  rw [hw, zero_pow hp.ne'] at H
  exact one_ne_zero H

end HaiWalsh
