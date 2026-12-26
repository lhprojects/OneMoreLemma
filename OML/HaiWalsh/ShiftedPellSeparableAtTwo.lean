import OML.HaiWalsh.UnifiedDiskClassification
import Mathlib.FieldTheory.Separable
import Mathlib.Data.ZMod.Basic

/-! The characteristic-two model of the shifted Pell curve. -/

namespace HaiWalsh

open Polynomial

private theorem pellPolynomial_step (n : ℕ) :
    rungePellPolynomial (n+2) = X*rungePellPolynomial (n+1)+rungePellPolynomial n := rfl

/-- The two doubling identities for the companion Pell polynomials. -/
theorem pellPolynomial_doubling (m : ℕ) :
    rungePellPolynomial (2*m+1) = rungePellPolynomial (m+1)^2+rungePellPolynomial m^2 ∧
    rungePellPolynomial (2*m+2) =
      X*rungePellPolynomial (m+1)^2+2*rungePellPolynomial m*rungePellPolynomial (m+1) := by
  induction m with
  | zero => simp [rungePellPolynomial]
  | succ m ih =>
    have h₁ : rungePellPolynomial (2*(m+1)+1) =
        rungePellPolynomial (m+2)^2+rungePellPolynomial (m+1)^2 := by
      rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, pellPolynomial_step,
        show 2*m+1+1 = 2*m+2 by omega, ih.1, ih.2, pellPolynomial_step m]
      ring
    have h₂ : rungePellPolynomial (2*(m+1)+2) =
        X*rungePellPolynomial (m+2)^2+
          2*rungePellPolynomial (m+1)*rungePellPolynomial (m+2) := by
      rw [show 2*(m+1)+2 = (2*m+2)+2 by omega, pellPolynomial_step,
        show 2*m+2+1 = 2*(m+1)+1 by omega, h₁, ih.2, pellPolynomial_step m]
      ring
    exact ⟨h₁, h₂⟩

private theorem two_eq_zero_mod_two_polynomial : (2 : (ZMod 2)[X]) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X])
    (by decide : (2 : ZMod 2) = 0)

theorem shiftedPellCurve_map_mod_two (m : ℕ) :
    (shiftedPellCurve m).map (Int.castRingHom (ZMod 2)) =
      1+X*((rungePellPolynomial m).map (Int.castRingHom (ZMod 2)))^2 := by
  cases m with
  | zero => simp [shiftedPellCurve, rungePellPolynomial]
  | succ m =>
    have h := (pellPolynomial_doubling m).2
    rw [shiftedPellCurve, show 2*(m+1) = 2*m+2 by omega, h]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.map_ofNat]
    rw [two_eq_zero_mod_two_polynomial]
    simp

theorem shiftedPellCurve_mod_two_derivative (m : ℕ) :
    ((shiftedPellCurve m).map (Int.castRingHom (ZMod 2))).derivative =
      ((rungePellPolynomial m).map (Int.castRingHom (ZMod 2)))^2 := by
  rw [shiftedPellCurve_map_mod_two]
  rw [derivative_add, derivative_one, zero_add, derivative_mul, derivative_X, one_mul,
    derivative_sq, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul, zero_mul, mul_zero, add_zero]

/-- At every index the reduced shifted Pell polynomial is separable. -/
theorem shiftedPellCurve_separable_mod_two (m : ℕ) :
    ((shiftedPellCurve m).map (Int.castRingHom (ZMod 2))).Separable := by
  rw [separable_def', shiftedPellCurve_mod_two_derivative, shiftedPellCurve_map_mod_two]
  exact ⟨1, -X, by ring⟩

end HaiWalsh
