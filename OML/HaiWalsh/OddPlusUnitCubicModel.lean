import OML.HaiWalsh.IndexTwoCubicMaximalOrder
import OML.HaiWalsh.IndexTwoNumberFieldInputs
import OML.HaiWalsh.OddPlusUnitNormFactorization
import OML.HaiWalsh.ShiftedPellFieldCoefficients

/-! The cubic model in the odd-prime sieve is the index-two model. -/

namespace HaiWalsh

open Polynomial NumberField

/-- The two uses of the index-two polynomial have exactly the same model. -/
theorem shiftedPellCurve_two_eq_cubic :
    shiftedPellCurve 2 = IndexTwoCubic.definingPolynomial := by
  rw [shiftedPellCurve_binomial_expansion (by decide : 0 < (2 : ℕ))]
  simp [IndexTwoCubic.definingPolynomial, Finset.sum_range_succ]
  ring

/-- The index-two norm-one units are cyclic, reusing the completed
number-field and signature arguments of Appendix B. -/
theorem odd_plus_cubic_cyclic_norm_one_units : IndexTwoCubic.CyclicNormOneUnits := by
  let e := IndexTwoCubic.ringOfIntegersModel
  exact IndexTwoCubic.cyclicNormOneUnits_of_ringOfIntegers e
    (IndexTwoCubic.degree_of_ringOfIntegers_model e) (IndexTwoCubic.real_places_of_ringOfIntegers_model e)

/-- Reuse the proved cubic maximal order and principality to extract the
integral power up to a unit in the index-two sieve. -/
theorem odd_plus_cubic_exists_normalized_unit_power {a w : ℤ} {p : ℕ}
    (hw : w ≠ 0) (hp : 0 < p) (h : IndexTwoCubic.definingPolynomial.eval a = w^p) :
    ∃ (u : IndexTwoCubic.Orderˣ) (z : IndexTwoCubic.Order),
      AdjoinRoot.of IndexTwoCubic.definingPolynomial a-
        AdjoinRoot.root IndexTwoCubic.definingPolynomial =
        (-AdjoinRoot.root IndexTwoCubic.definingPolynomial)*(u : IndexTwoCubic.Order)*z^p := by
  let : IsDomain IndexTwoCubic.Order := IndexTwoCubic.order_isDomain
  let : Module.Free ℤ IndexTwoCubic.Order := IndexTwoCubic.definingPolynomial_monic.free_adjoinRoot
  let : Infinite IndexTwoCubic.Order := Module.Free.infinite ℤ IndexTwoCubic.Order
  let : IsPrincipalIdealRing IndexTwoCubic.Order :=
    IndexTwoCubic.principalIdealRing_of_numberField IndexTwoCubic.ringOfIntegersModel
  exact adjoinRoot_exists_normalized_unit_power_of_eval_pow
    (by simp [IndexTwoCubic.definingPolynomial]) hw hp h

end HaiWalsh
