import OML.HaiWalsh.IndexTwoCubicOrder
import Mathlib.RingTheory.Norm.Basic

/-! The norm of the shifted cubic element in the index-two argument. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial

private noncomputable def cubicPowerBasis : PowerBasis ℤ Order :=
  AdjoinRoot.powerBasis' definingPolynomial_monic

private theorem minpoly_theta : minpoly ℤ theta = definingPolynomial := by
  symm
  apply minpoly.unique' ℤ theta definingPolynomial_monic
  · rw [theta, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  · intro q hq
    by_cases h : q = 0
    · exact Or.inl h
    · exact Or.inr fun hq₀ => definingPolynomial_monic.not_dvd_of_degree_lt h hq
        (AdjoinRoot.mk_eq_zero.mp ((AdjoinRoot.aeval_eq _).symm.trans hq₀))

/-- The order's norm of a shifted root is the value of the defining cubic. -/
theorem norm_shifted_theta (t : ℤ) :
    Algebra.norm ℤ ((t : Order)-theta) = t^3+2*t+1 := by
  rw [Algebra.norm_eq_matrix_det cubicPowerBasis.basis, map_sub]
  have H := (Algebra.leftMulMatrix cubicPowerBasis.basis).commutes t
  change (Algebra.leftMulMatrix cubicPowerBasis.basis) (t : Order) =
    Matrix.scalar (Fin cubicPowerBasis.dim) t at H
  rw [H, ← Matrix.eval_charpoly]
  change ((Algebra.leftMulMatrix cubicPowerBasis.basis cubicPowerBasis.gen).charpoly).eval t = _
  rw [charpoly_leftMulMatrix]
  change (minpoly ℤ theta).eval t = _
  simp [minpoly_theta, definingPolynomial]

/-- Scalar minus one has norm minus one in the cubic order. -/
theorem norm_neg_one : Algebra.norm ℤ (-1 : Order) = -1 := by
  have H := Algebra.norm_algebraMap_of_basis cubicPowerBasis.basis (-1 : ℤ)
  rw [map_neg, map_one] at H
  change Algebra.norm ℤ (-1 : Order) = (-1 : ℤ)^Fintype.card (Fin cubicPowerBasis.dim) at H
  rw [Fintype.card_fin] at H
  change Algebra.norm ℤ (-1 : Order) = (-1 : ℤ)^definingPolynomial.natDegree at H
  norm_num [definingPolynomial_natDegree] at H
  exact H

end HaiWalsh.IndexTwoCubic
