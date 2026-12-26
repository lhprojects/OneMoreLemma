import OML.HaiWalsh.IndexTwoCubicNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! The discriminant and strict Minkowski bound in the cubic class number argument. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial

theorem definingPolynomial_discr : definingPolynomial.discr = -59 := by
  rw [discr_of_degree_eq_three (by
    rw [degree_eq_natDegree definingPolynomial_monic.ne_zero, definingPolynomial_natDegree]
    rfl)]
  norm_num [definingPolynomial, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_one, ← C_eq_natCast,
    show (2 : ℤ[X]) * X = C 2 * X by simp]

theorem cubic_discr_squarefree : Squarefree definingPolynomial.discr := by
  rw [definingPolynomial_discr, ← Int.squarefree_natAbs]
  exact (by decide : Nat.Prime 59).squarefree

/-- The numerical bound in the cubic class number proof. -/
theorem cubic_minkowski_bound : 8*Real.sqrt 59/(9*Real.pi) < (3 : ℝ) := by
  have hs : Real.sqrt 59 < (8 : ℝ) := by
    have H := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 59)
    nlinarith only [H, Real.sqrt_nonneg 59]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [hs, Real.pi_gt_three])

end HaiWalsh.IndexTwoCubic
