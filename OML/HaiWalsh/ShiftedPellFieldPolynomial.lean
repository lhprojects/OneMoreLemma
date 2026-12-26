import OML.HaiWalsh.ShiftedPellSeparableAtTwo
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Degree and real-root properties of the shifted Pell field polynomials. -/

namespace HaiWalsh

open Polynomial

private theorem pell_step (n : ℕ) :
    rungePellPolynomial (n+2) = X*rungePellPolynomial (n+1)+rungePellPolynomial n := rfl

theorem pellPolynomial_monic_natDegree (n : ℕ) :
    (rungePellPolynomial (n+1)).Monic ∧ (rungePellPolynomial (n+1)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [rungePellPolynomial]
  | one => simp [rungePellPolynomial]
  | more n h₀ h₁ =>
    rw [show n+2+1 = n+1+2 by omega, pell_step (n+1)]
    have hm : (X * rungePellPolynomial (n+1+1)).Monic := monic_X.mul h₁.1
    have hd : (X * rungePellPolynomial (n+1+1)).natDegree = n+2 := by
      rw [natDegree_mul X_ne_zero h₁.1.ne_zero, natDegree_X, h₁.2]
      omega
    have hlt : (rungePellPolynomial (n+1)).natDegree <
        (X * rungePellPolynomial (n+1+1)).natDegree := by rw [h₀.2, hd]; omega
    have hlt' : (rungePellPolynomial (n+1)).degree <
        (X * rungePellPolynomial (n+1+1)).degree := by
      rw [degree_eq_natDegree h₀.1.ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hlt
    exact ⟨hm.add_of_left hlt', (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩

theorem shiftedPellCurve_monic_natDegree {m : ℕ} (hm : 0 < m) :
    (shiftedPellCurve m).Monic ∧ (shiftedPellCurve m).natDegree = 2*m-1 := by
  have hn : 2*m-1+1 = 2*m := by omega
  have H := pellPolynomial_monic_natDegree (2*m-1)
  rw [hn] at H
  have hlt : (1 : ℤ[X]).natDegree < (rungePellPolynomial (2*m)).natDegree := by
    rw [natDegree_one, H.2]
    omega
  have hlt' : (1 : ℤ[X]).degree < (rungePellPolynomial (2*m)).degree := by
    rw [degree_one, degree_eq_natDegree H.1.ne_zero, H.2]
    have hpos : 0 < 2*m-1 := by omega
    exact_mod_cast hpos
  rw [shiftedPellCurve, add_comm]
  exact ⟨H.1.add_of_left hlt', (natDegree_add_eq_left_of_natDegree_lt hlt).trans H.2⟩

private noncomputable abbrev realPell (n : ℕ) : ℝ[X] :=
  (rungePellPolynomial n).map (Int.castRingHom ℝ)

private theorem realPell_step (n : ℕ) :
    realPell (n+2) = X*realPell (n+1)+realPell n := by
  simp only [realPell, pell_step, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]

private theorem realPell_eval_step (n : ℕ) (x : ℝ) :
    (realPell (n+2)).eval x = x*(realPell (n+1)).eval x+(realPell n).eval x := by
  rw [realPell_step]
  simp

private theorem realPell_derivative_step (n : ℕ) (x : ℝ) :
    (realPell (n+2)).derivative.eval x =
      (realPell (n+1)).eval x+x*(realPell (n+1)).derivative.eval x+
        (realPell n).derivative.eval x := by
  rw [realPell_step]
  simp [derivative_add, derivative_mul, add_comm, add_left_comm]

private theorem realPell_even_odd_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (m : ℝ)*x ≤ (realPell (2*m)).eval x ∧
    1 ≤ (realPell (2*m+1)).eval x ∧
    (m : ℝ) ≤ (realPell (2*m)).derivative.eval x ∧
    0 ≤ (realPell (2*m+1)).derivative.eval x := by
  induction m with
  | zero => simp [realPell, rungePellPolynomial]
  | succ m ih =>
    obtain ⟨he, ho, hde, hdo⟩ := ih
    rw [show 2*(m+1) = 2*m+2 by omega,
      show 2*m+2+1 = (2*m+1)+2 by omega, Nat.cast_succ]
    have he' : ((m : ℝ)+1)*x ≤ (realPell (2*m+2)).eval x := by
      rw [realPell_eval_step]
      linarith only [he, mul_le_mul_of_nonneg_left ho hx]
    have hde' : (m : ℝ)+1 ≤ (realPell (2*m+2)).derivative.eval x := by
      rw [realPell_derivative_step]
      linarith only [ho, hde, mul_nonneg hx hdo]
    refine ⟨he', ?_, hde', ?_⟩
    · rw [realPell_eval_step, show 2*m+1+1 = 2*m+2 by omega]
      exact ho.trans (le_add_of_nonneg_left
        (mul_nonneg hx (le_trans (by positivity) he')))
    · rw [realPell_derivative_step, show 2*m+1+1 = 2*m+2 by omega]
      exact add_nonneg
        (add_nonneg (le_trans (by positivity) he')
          (mul_nonneg hx (le_trans (by positivity) hde'))) hdo

private theorem realPell_even_odd_parity (m : ℕ) (x : ℝ) :
    (realPell (2*m)).eval (-x) = -(realPell (2*m)).eval x ∧
    (realPell (2*m+1)).eval (-x) = (realPell (2*m+1)).eval x ∧
    (realPell (2*m)).derivative.eval (-x) = (realPell (2*m)).derivative.eval x ∧
    (realPell (2*m+1)).derivative.eval (-x) = -(realPell (2*m+1)).derivative.eval x := by
  induction m with
  | zero => simp [realPell, rungePellPolynomial]
  | succ m ih =>
    obtain ⟨he, ho, hde, hdo⟩ := ih
    rw [show 2*(m+1) = 2*m+2 by omega, show 2*m+2+1 = (2*m+1)+2 by omega]
    have he' : (realPell (2*m+2)).eval (-x) = -(realPell (2*m+2)).eval x := by
      simp only [realPell_eval_step, he, ho]
      ring
    have hde' : (realPell (2*m+2)).derivative.eval (-x) =
        (realPell (2*m+2)).derivative.eval x := by
      simp only [realPell_derivative_step, ho, hde, hdo]
      ring
    refine ⟨he', ?_, hde', ?_⟩
    · rw [realPell_eval_step (2*m+1) (-x), realPell_eval_step (2*m+1) x,
        show 2*m+1+1 = 2*m+2 by omega, he', ho]
      ring
    · rw [realPell_derivative_step (2*m+1) (-x), realPell_derivative_step (2*m+1) x,
        show 2*m+1+1 = 2*m+2 by omega, he', hde', hdo]
      ring

/-- The derivative of the shifted Pell polynomial is at least its index
at every real point. -/
theorem shiftedPellCurve_real_derivative_lower (m : ℕ) (x : ℝ) :
    (m : ℝ) ≤ ((shiftedPellCurve m).map (Int.castRingHom ℝ)).derivative.eval x := by
  simp only [shiftedPellCurve, Polynomial.map_add, Polynomial.map_one,
    derivative_add, derivative_one, zero_add]
  change (m : ℝ) ≤ (realPell (2*m)).derivative.eval x
  by_cases hx : 0 ≤ x
  · exact (realPell_even_odd_bounds m hx).2.2.1
  · rw [← (realPell_even_odd_parity m x).2.2.1]
    exact (realPell_even_odd_bounds m (by linarith : 0 ≤ -x)).2.2.1

/-- The shifted Pell field polynomial has exactly one real root. -/
theorem shiftedPellCurve_existsUnique_real_root {m : ℕ} (hm : 0 < m) :
    ∃! x : ℝ, ((shiftedPellCurve m).map (Int.castRingHom ℝ)).eval x = 0 := by
  let f := (shiftedPellCurve m).map (Int.castRingHom ℝ)
  have hmono : StrictMono f.eval := by
    apply strictMono_of_deriv_pos
    intro x
    rw [f.deriv]
    exact (by exact_mod_cast hm : 0 < (m : ℝ)).trans_le
      (shiftedPellCurve_real_derivative_lower m x)
  have hEval (x : ℝ) : f.eval x = 1+(realPell (2*m)).eval x := by simp [f, shiftedPellCurve, realPell]
  have hzero : f.eval 0 = 1 := by
    have H := (realPell_even_odd_parity m 0).1
    rw [neg_zero] at H
    rw [hEval]
    linarith
  have hneg : f.eval (-1) ≤ 0 := by
    have H := (realPell_even_odd_bounds m (by norm_num : 0 ≤ (1 : ℝ))).1
    have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hEval, (realPell_even_odd_parity m 1).1]
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    f.continuousOn ⟨hneg, by rw [hzero]; norm_num⟩
  exact ⟨x, hx, fun y hy => hmono.injective (hy.trans hx.symm)⟩

end HaiWalsh
