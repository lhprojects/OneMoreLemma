import OML.HaiWalsh.OddSpectralPowerForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact Pell coefficient and reciprocal estimates in Appendix I. -/

namespace HaiWalsh

/-- Subtracting the two real Pell coordinate identities gives the required
coefficient formula. -/
theorem odd_plus_coefficient_of_pell_unit {y r : ℝ} (hy : 0 < y) (hr : 0 < r)
    (hD : r^2 = y^2+1) (m : ℕ) :
    V y m = ((y+r)^(2*m)-((y+r)⁻¹)^(2*m))/((y+r)+(y+r)⁻¹) := by
  have hn : y+r ≠ 0 := by positivity
  have hprod : (y+r)*(y-r) = -1 := by nlinarith
  have hconj : y-r = -(y+r)⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [hprod, mul_neg, mul_inv_cancel₀ hn]
  have hsum : y+r+(y+r)⁻¹ = 2*r := by linarith
  have hm := spectral_pell_power_coordinates hD m
  have hm' := spectral_pell_power_coordinates (show (-r)^2 = y^2+1 by simpa) m
  have hEven : Even (2*m) := ⟨m, by omega⟩
  rw [← sub_eq_add_neg, hconj, hEven.neg_pow] at hm'
  rw [hsum, eq_div_iff (by positivity)]
  linear_combination hm' - hm

/-- The reciprocal parameter is strictly smaller than the reciprocal of
twice the integer Pell parameter. -/
theorem odd_plus_unit_inverse_lt {y : ℝ} (hy : 0 < y) :
    ((y : ℝ)+Real.sqrt (y^2+1))⁻¹ < (2*y)⁻¹ := by
  apply inv_strictAnti₀ (by positivity)
  have hr : 0 ≤ Real.sqrt (y^2+1) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (show 0 ≤ y^2+1 by positivity)
  nlinarith

/-- In particular, the reciprocal has the strict cutoff used in the gap
estimate for the large-parameter range. -/
theorem odd_plus_unit_inverse_lt_one_div_160 {y : ℤ} (hy : 80 ≤ y) :
    ((y : ℝ)+Real.sqrt ((y : ℝ)^2+1))⁻¹ < 1/160 := by
  have hyR : (80 : ℝ) ≤ y := by exact_mod_cast hy
  have H := odd_plus_unit_inverse_lt (show 0 < (y : ℝ) by linarith)
  rw [one_div]
  exact H.trans_le (inv_anti₀ (by norm_num) (by linarith))

/-- Taking a positive root of a positive real number contracts its distance
from one. This is the root-error comparison used in Appendix I. -/
theorem odd_plus_root_distance_le {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    |v^r-1| ≤ |v-1| := by
  rcases le_or_gt 1 v with h | h
  · have H := Real.rpow_le_rpow_of_exponent_le h hr₁
    have H' := Real.one_le_rpow h hr
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    rw [Real.rpow_one] at H
    linarith
  · have H := Real.rpow_le_rpow_of_exponent_ge hv h.le hr₁
    have H' := Real.rpow_le_one (by positivity) h.le hr
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    rw [Real.rpow_one] at H
    linarith

/-- The factor omitted in the first approximation contributes less than
three halves of the square of the reciprocal unit. -/
theorem odd_plus_degree_drop_last_factor {t e s : ℝ} {d r : ℕ}
    (ht : 0 < t) (ht₂ : t < 1/2) (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (hs : |s| = 1)
    (hd : r+2 ≤ d) (hv : 0 < 1-s*t^d*(1+t^2)-t^(2*d+2)) :
    (t⁻¹)^r*(1+t^2)^(-e)*|(1-s*t^d*(1+t^2)-t^(2*d+2))^e-1| < (3/2)*t^2 := by
  let v := 1-s*t^d*(1+t^2)-t^(2*d+2)
  change (t⁻¹)^r*(1+t^2)^(-e)*|v^e-1| < (3/2)*t^2
  have hpow : t^(d+2) ≤ t^2 := pow_le_pow_of_le_one ht.le (by linarith) (by omega)
  have htSq : t^2 < 1/4 := by nlinarith only [ht, ht₂, mul_pos ht (sub_pos.mpr ht₂)]
  have htD : t^d ≤ t^(r+2) := pow_le_pow_of_le_one ht.le (by linarith) hd
  have hv1 : |v-1| ≤ t^d*(1+t^2+t^(d+2)) := by
    have H := abs_add_le (s*t^d*(1+t^2)) (t^(2*d+2))
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity : 0 ≤ t^d),
      abs_of_nonneg (by positivity : 0 ≤ 1+t^2),
      abs_of_nonneg (by positivity : 0 ≤ t^(2*d+2))] at H
    change |1-s*t^d*(1+t^2)-t^(2*d+2)-1| ≤ _
    rw [show 1-s*t^d*(1+t^2)-t^(2*d+2)-1 = -(s*t^d*(1+t^2)+t^(2*d+2)) by ring, abs_neg]
    rw [show 2*d+2 = d+(d+2) by omega, pow_add] at H ⊢
    linarith only [H]
  have hv2 : |v^e-1| < (3/2)*t^(r+2) := calc
    _ ≤ |v-1| := odd_plus_root_distance_le hv he₀ he₁
    _ ≤ _ := hv1
    _ < (3/2)*t^d := by
      have h := mul_lt_mul_of_pos_left (show 1+t^2+t^(d+2) < 3/2 by linarith) (pow_pos ht d)
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left htD (by norm_num)
  have hweight := Real.rpow_le_one_of_one_le_of_nonpos
    (show 1 ≤ 1+t^2 by nlinarith only [sq_nonneg t]) (show -e ≤ 0 by linarith)
  have hroot : 0 ≤ |v^e-1| := abs_nonneg _
  have hinv : 0 < (t⁻¹)^r := by positivity
  calc
    _ ≤ (t⁻¹)^r*|v^e-1| := by
      exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hweight hinv.le) hroot
    _ < (t⁻¹)^r*((3/2)*t^(r+2)) := mul_lt_mul_of_pos_left hv2 hinv
    _ = _ := by
      rw [pow_add, inv_pow]
      field_simp

/-- The integral power trace of the two conjugate norm-minus-one units. -/
def oddPlusUnitTrace (y : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 2*y
  | n+2 => 2*y*oddPlusUnitTrace y (n+1)+oddPlusUnitTrace y n

private theorem odd_plus_unit_trace_eq {y : ℤ} {r : ℝ} (hD : r^2 = (y : ℝ)^2+1)
    (n : ℕ) :
    (↑(oddPlusUnitTrace y n) : ℝ) = ((y : ℝ)+r)^n+((y : ℝ)-r)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [oddPlusUnitTrace]
  | one => simp [oddPlusUnitTrace]; ring
  | more n h₀ h₁ =>
    rw [oddPlusUnitTrace, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_two, h₀, h₁]
    have hpos : ((y : ℝ)+r)^2 = 2*(y : ℝ)*((y : ℝ)+r)+1 := by linear_combination hD
    have hneg : ((y : ℝ)-r)^2 = 2*(y : ℝ)*((y : ℝ)-r)+1 := by linear_combination hD
    rw [pow_add _ n 2, pow_add _ n 2, pow_succ _ n, pow_succ _ n, hpos, hneg]
    ring

/-- At odd exponent, the difference between the power and the inverse
power is the integer trace of the norm-minus-one unit. -/
theorem odd_plus_unit_trace_odd {y : ℤ} (hy : 0 < y) {n : ℕ} (hn : Odd n) :
    let α := (y : ℝ)+Real.sqrt ((y : ℝ)^2+1)
    (↑(oddPlusUnitTrace y n) : ℝ) = α^n-(α⁻¹)^n := by
  intro α
  let r := Real.sqrt ((y : ℝ)^2+1)
  have hD : r^2 = (y : ℝ)^2+1 := Real.sq_sqrt (by positivity)
  have hα : 0 < α := by dsimp [α]; positivity
  have hprod : α*((y : ℝ)-r) = -1 := by dsimp [α]; nlinarith
  have hconj : (y : ℝ)-r = -α⁻¹ := by
    apply mul_left_cancel₀ hα.ne'
    rw [hprod, mul_neg, mul_inv_cancel₀ hα.ne']
  have H := odd_plus_unit_trace_eq hD n
  change _ = α^n+((y : ℝ)-r)^n at H
  simpa only [hconj, hn.neg_pow, sub_eq_add_neg] using H

/-- Clearing the denominators of the binomial coefficients makes the
truncated odd trace sum integral. -/
theorem odd_plus_truncated_trace_integral {y : ℤ} (hy : 0 < y) {r : ℕ}
    (hr : Odd r) (S : Finset ℕ) (hS : ∀ j ∈ S, 2*j < r)
    {c : ℕ → ℝ} {H : ℕ}
    (hc : ∀ j ∈ S, ∃ b : ℤ, (H : ℝ)*c j = b) :
    let α := (y : ℝ)+Real.sqrt ((y : ℝ)^2+1)
    ∃ N : ℤ, (N : ℝ) = (H : ℝ)*∑ j ∈ S, c j*(α^(r-2*j)-(α⁻¹)^(r-2*j)) := by
  classical
  intro α
  choose b hb using hc
  let B (j : ℕ) : ℤ := if hj : j ∈ S then b j hj*oddPlusUnitTrace y (r-2*j) else 0
  refine ⟨∑ j ∈ S, B j, ?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hr' : Odd (r-2*j) := by
    have := Nat.odd_iff.mp hr
    exact Nat.odd_iff.mpr (by have := hS j hj; omega)
  rw [show B j = b j hj*oddPlusUnitTrace y (r-2*j) by simp [B, hj],
    Int.cast_mul, ← hb j hj, odd_plus_unit_trace_odd hy hr']
  ring

end HaiWalsh
