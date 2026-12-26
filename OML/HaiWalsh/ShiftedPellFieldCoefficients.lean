import OML.HaiWalsh.ShiftedPellFieldPolynomial
import Mathlib.Data.Nat.Choose.Basic

/-! The binomial expansion of the shifted Pell field polynomial. -/

namespace HaiWalsh

open Polynomial

private theorem pell_step (n : ℕ) :
    rungePellPolynomial (n+2) = X*rungePellPolynomial (n+1)+rungePellPolynomial n := rfl

private theorem pellPolynomial_odd_constant (j : ℕ) :
    (rungePellPolynomial (2*j+1)).coeff 0 = 1 := by
  induction j with
  | zero => simp [rungePellPolynomial]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pell_step, coeff_add, coeff_X_mul_zero,
      zero_add, ih]

/-- Pascal's identity for the coefficients of the companion recurrence. -/
theorem pellPolynomial_coeff_binomial (j k : ℕ) :
    (rungePellPolynomial (k+2*j+1)).coeff k = (Nat.choose (k+j) j : ℤ) := by
  induction j generalizing k with
  | zero =>
    simp only [mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one]
    obtain ⟨hm, hd⟩ := pellPolynomial_monic_natDegree k
    calc
      _ = (rungePellPolynomial (k+1)).coeff (rungePellPolynomial (k+1)).natDegree :=
        congrArg (rungePellPolynomial (k+1)).coeff hd.symm
      _ = 1 := coeff_natDegree.trans hm.leadingCoeff
  | succ j ih =>
    induction k with
    | zero => simpa using pellPolynomial_odd_constant (j+1)
    | succ k ihk =>
      rw [show (k+1)+2*(j+1)+1 = (k+2*(j+1))+2 by omega, pell_step, coeff_add, coeff_X_mul,
        ihk, show k+2*(j+1) = ((k+1)+2*j)+1 by omega, ih (k+1)]
      rw [show k+1+(j+1) = (k+1+j)+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
      rw [show k+(j+1) = k+1+j by omega, add_comm]

private theorem pellPolynomial_coeff_zero_of_parity (n k : ℕ) (h : (n+k)%2 = 0) :
    (rungePellPolynomial n).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [rungePellPolynomial]
  | one =>
    have hk : k ≠ 0 := by omega
    simp [rungePellPolynomial, coeff_one, hk]
  | more n h₀ h₁ =>
    rw [pell_step, coeff_add]
    cases k with
    | zero => rw [coeff_X_mul_zero, zero_add]; exact h₀ 0 (by omega)
    | succ k => rw [coeff_X_mul, h₁ k (by omega), h₀ (k+1) (by omega), zero_add]

/-- The full expansion, with the exponent, binomial coefficient, and
range of summation in the form used in the field lemma. -/
theorem shiftedPellCurve_binomial_expansion {m : ℕ} (hm : 0 < m) :
    shiftedPellCurve m =
      1 + ∑ j ∈ Finset.range m, C (Nat.choose (2*m-1-j) j : ℤ) * X^(2*m-1-2*j) := by
  rw [shiftedPellCurve]
  congr 1
  ext i
  rw [finsetSum_coeff]
  by_cases h : ∃ j ∈ Finset.range m, i = 2*m-1-2*j
  · obtain ⟨j, hj, hi⟩ := h
    have hjm : j < m := Finset.mem_range.mp hj
    have hn : i+2*j+1 = 2*m := by omega
    have hc := pellPolynomial_coeff_binomial j i
    rw [hn, show i+j = 2*m-1-j by omega] at hc
    rw [hc, Finset.sum_eq_single_of_mem j hj]
    · simp [coeff_X_pow, hi]
    · intro l hl hne
      have hli : l < m := Finset.mem_range.mp hl
      have hneq : 2*m-1-2*l ≠ i := by omega
      simp [coeff_X_pow, Ne.symm hneq]
  · have hsum : ∑ j ∈ Finset.range m,
        (C (Nat.choose (2*m-1-j) j : ℤ) * X^(2*m-1-2*j)).coeff i = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hneq : i ≠ 2*m-1-2*j := fun he => h ⟨j, hj, he⟩
      simp [coeff_X_pow, hneq]
    rw [hsum]
    by_cases hi : 2*m-1 < i
    · have hd := (pellPolynomial_monic_natDegree (2*m-1)).2
      rw [show 2*m-1+1 = 2*m by omega] at hd
      exact coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hi)
    · apply pellPolynomial_coeff_zero_of_parity
      by_contra hp
      let j := (2*m-1-i)/2
      have hjm : j < m := by dsimp [j]; omega
      have hji : i = 2*m-1-2*j := by dsimp [j]; omega
      exact h ⟨j, Finset.mem_range.mpr hjm, hji⟩

end HaiWalsh
