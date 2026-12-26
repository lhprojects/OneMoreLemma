import OML.HaiWalsh.SquarefreeHeight
import OML.HaiWalsh.ScaledChebyshev

/-! The coefficient sum bounds for the second moving estimate. -/

open Polynomial Polynomial.Chebyshev Real
open scoped Polynomial

namespace HaiWalsh

/-- The sum of the magnitudes of all coefficients. -/
noncomputable def coefficientSum (p : ℤ[X]) : ℕ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs

private theorem coefficientSum_eq_sum_range {p : ℤ[X]} {n : ℕ} (hn : p.natDegree < n) :
    coefficientSum p = ∑ i ∈ Finset.range n, (p.coeff i).natAbs := by
  apply Finset.sum_subset
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  intro i hi hin
  have h : p.natDegree < i := by
    have := Finset.mem_range.not.mp hin
    omega
  rw [coeff_eq_zero_of_natDegree_lt h]
  rfl

theorem polynomialCoefficientHeight_le_coefficientSum (p : ℤ[X]) :
    polynomialCoefficientHeight p ≤ coefficientSum p := by
  apply Finset.sup_le
  intro i hi
  exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs)
    (fun _ _ => Nat.zero_le _) hi

private theorem coefficientSum_add_le (p q : ℤ[X]) :
    coefficientSum (p + q) ≤ coefficientSum p + coefficientSum q := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left ..)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right ..)
  have hpq : (p + q).natDegree < n := lt_of_le_of_lt (natDegree_add_le p q) (Nat.lt_succ_self _)
  rw [coefficientSum_eq_sum_range hpq, coefficientSum_eq_sum_range hp,
    coefficientSum_eq_sum_range hq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

private theorem coefficientSum_neg (p : ℤ[X]) : coefficientSum (-p) = coefficientSum p := by
  simp [coefficientSum, natDegree_neg, coeff_neg]

private theorem coefficientSum_sub_le (p q : ℤ[X]) :
    coefficientSum (p - q) ≤ coefficientSum p + coefficientSum q := by
  simpa only [sub_eq_add_neg, coefficientSum_neg] using coefficientSum_add_le p (-q)

private theorem coefficientSum_C (a : ℤ) : coefficientSum (C a) = a.natAbs := by
  simp [coefficientSum]

private theorem coefficientSum_C_mul (a : ℤ) (p : ℤ[X]) :
    coefficientSum (C a * p) = a.natAbs * coefficientSum p := by
  have h : (C a * p).natDegree < p.natDegree + 1 := by
    apply lt_of_le_of_lt natDegree_mul_le
    simp
  rw [coefficientSum_eq_sum_range h, coefficientSum, Finset.mul_sum]
  simp [Int.natAbs_mul]

private theorem coefficientSum_X_pow_mul (k : ℕ) (p : ℤ[X]) :
    coefficientSum (X ^ k * p) = coefficientSum p := by
  have h : (X ^ k * p).natDegree < k + (p.natDegree + 1) := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    omega
  rw [coefficientSum_eq_sum_range h, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range k, ((X ^ k * p).coeff i).natAbs) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_X_pow_mul', ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))]
    rfl
  rw [hzero, zero_add]
  unfold coefficientSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm k i, coeff_X_pow_mul]

private theorem coefficientSum_binomial_mul_le {a b : ℤ} {k : ℕ} (p : ℤ[X]) :
    coefficientSum ((C a * X ^ k + C b) * p) ≤
      (a.natAbs + b.natAbs) * coefficientSum p := by
  rw [add_mul, mul_assoc]
  refine (coefficientSum_add_le _ _).trans_eq ?_
  rw [coefficientSum_C_mul, coefficientSum_C_mul, coefficientSum_X_pow_mul, add_mul]

private theorem coefficientSum_S_comp_le (a b : ℤ) (k j : ℕ) :
    coefficientSum ((S ℤ (j : ℤ)).comp (C a * X ^ k + C b)) ≤
      (a.natAbs + b.natAbs + 1) ^ j := by
  let Q : ℤ[X] := C a * X ^ k + C b
  let L : ℕ := a.natAbs + b.natAbs + 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  change coefficientSum ((S ℤ (j : ℤ)).comp Q) ≤ L ^ j
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, S_zero, one_comp, pow_zero, ← C_1, coefficientSum_C]
    decide
  | one =>
    simp only [Nat.cast_one, S_one, X_comp, pow_one]
    dsimp [Q, L]
    have hX : coefficientSum (X ^ k : ℤ[X]) = 1 := by
      conv_lhs => rw [← mul_one (X ^ k : ℤ[X])]
      rw [coefficientSum_X_pow_mul, ← C_1, coefficientSum_C]
      decide
    have h := coefficientSum_add_le (C a * X ^ k) (C b)
    rw [coefficientSum_C_mul, hX, mul_one, coefficientSum_C] at h
    omega
  | more j hj hj' =>
    push_cast
    rw [S_add_two, sub_comp, mul_comp, X_comp]
    have h0 := coefficientSum_sub_le (Q * (S ℤ ((j : ℤ) + 1)).comp Q) ((S ℤ (j : ℤ)).comp Q)
    have h1 := coefficientSum_binomial_mul_le (a := a) (b := b) (k := k)
      ((S ℤ ((j : ℤ) + 1)).comp Q)
    push_cast at hj'
    calc
      _ ≤ (a.natAbs + b.natAbs) * coefficientSum ((S ℤ ((j : ℤ) + 1)).comp Q) +
          coefficientSum ((S ℤ (j : ℤ)).comp Q) := h0.trans (Nat.add_le_add_right h1 _)
      _ ≤ (a.natAbs + b.natAbs) * L ^ (j + 1) + L ^ j :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hj') hj
      _ ≤ (a.natAbs + b.natAbs) * L ^ (j + 1) + L ^ (j + 1) :=
        Nat.add_le_add_left (pow_le_pow_right₀ hL (by omega)) _
      _ = L ^ (j + 2) := by rw [pow_succ L (j + 1)]; dsimp only [L]; ring

theorem shifted_U_coefficientHeight_le (d : ℕ) (s : ℤ) :
    polynomialCoefficientHeight (U ℤ (d : ℤ) - C s) ≤ 3 ^ d + s.natAbs := by
  have h := coefficientSum_S_comp_le 2 0 1 d
  norm_num [Polynomial.C_ofNat, S_comp_two_mul_X] at h
  exact (polynomialCoefficientHeight_le_coefficientSum _).trans
    ((coefficientSum_sub_le _ _).trans (by rw [coefficientSum_C]; exact Nat.add_le_add_right h _))

theorem shifted_numerator_coefficientHeight_le (a ε h s : ℤ) (j : ℕ)
    (hε : ε = -1 ∨ ε = 1) :
    polynomialCoefficientHeight (NearSquarePell.numeratorPoly a ε j - C (h * s)) ≤
      (a.natAbs + 3) ^ j + h.natAbs * s.natAbs := by
  apply (polynomialCoefficientHeight_le_coefficientSum _).trans
  apply (coefficientSum_sub_le _ _).trans
  rw [coefficientSum_C, Int.natAbs_mul]
  apply Nat.add_le_add_right
  unfold NearSquarePell.numeratorPoly
  split_ifs
  · have h := coefficientSum_S_comp_le 1 0 1 j
    simp at h
    exact h.trans (pow_le_pow_left₀ (by decide : 0 ≤ (2 : ℕ)) (by omega) _)
  · rw [← pow_one (X : ℤ[X]), coefficientSum_X_pow_mul]
    have h := coefficientSum_S_comp_le a (2 * ε) 2 j
    rcases hε with rfl | rfl <;> simpa [Nat.add_assoc] using h

theorem shifted_V_coefficientHeight_le (j : ℕ) (s : ℤ) :
    polynomialCoefficientHeight (V (X : ℤ[X]) (j + 1) - C s) ≤ 2 * 7 ^ j + s.natAbs := by
  apply (polynomialCoefficientHeight_le_coefficientSum _).trans
  apply (coefficientSum_sub_le _ _).trans
  rw [coefficientSum_C]
  apply Nat.add_le_add_right
  rw [V_succ_eq_comp, show (2 : ℤ[X]) = C 2 by simp, mul_assoc,
    coefficientSum_C_mul, ← pow_one (X : ℤ[X]), coefficientSum_X_pow_mul]
  have h := coefficientSum_S_comp_le 4 2 2 j
  exact Nat.mul_le_mul_left 2 (by simpa [Polynomial.C_ofNat] using h)

/-- A common logarithmic coefficient-height bound for the three recurrences.
The majorant also allows for multiplication by the first coefficient `2`
and for subtraction of the shift times the square factor. -/
theorem log_coefficientHeight_of_growth {f : ℤ[X]} {u j D : ℕ} {S M : ℝ}
    (hM : 2 ≤ M) (hu : (u : ℝ) ≤ M ^ 2) (hD : 0 < D) (hj : j ≤ D) (hS : S ≤ M ^ 2)
    (hf : (polynomialCoefficientHeight f : ℝ) ≤ 2 * (u : ℝ) ^ j + S) :
    log (polynomialCoefficientHeight f : ℝ) ≤ (2 * (D : ℝ) + 2) * log M := by
  have hM0 : 0 < M := by linarith
  have hMj : (u : ℝ) ^ j ≤ M ^ (2 * D) := by
    refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 hj)
  have hsum : (polynomialCoefficientHeight f : ℝ) ≤ M ^ (2 * D + 2) := by
    have hM2 : M ^ 2 ≤ M ^ (2 * D) := pow_le_pow_right₀ (by linarith) (by omega)
    have hMp : 0 ≤ M ^ (2 * D) := by positivity
    have hM4 : 3 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 2)]
    rw [pow_add]
    nlinarith only [hf, hMj, hS, hM2, mul_le_mul_of_nonneg_left hM4 hMp]
  by_cases h0 : polynomialCoefficientHeight f = 0
  · rw [h0, Nat.cast_zero, log_zero]
    exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  · have hl := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hsum
    rw [log_pow] at hl
    push_cast at hl
    exact hl

end HaiWalsh
