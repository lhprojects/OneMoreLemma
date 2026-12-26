import OML.HaiWalsh.IndexTwoCubicSmallIdeals

/-! The class-number conclusion from the small representatives in Minkowski's theorem. -/

namespace HaiWalsh.IndexTwoCubic

local instance : IsDomain Order := order_isDomain
local instance : Module.Free ℤ Order := definingPolynomial_monic.free_adjoinRoot
local instance : Module.Finite ℤ Order := definingPolynomial_monic.finite_adjoinRoot
local instance : Infinite Order := Module.Free.infinite ℤ Order

/-- The conclusion of the Minkowski class representative argument, written
with integral ideal products after clearing denominators. -/
def SmallIdealRepresentatives [IsDedekindDomain Order] : Prop :=
  ∀ I : Ideal Order, I ≠ 0 → ∃ (J : Ideal Order) (a b : Order),
    J ≠ 0 ∧ Ideal.absNorm J < 3 ∧ a ≠ 0 ∧
      I * Ideal.span {a} = J * Ideal.span {b}

/-- The existence of small representatives makes every cubic ideal principal. -/
theorem principalIdealRing_of_smallRepresentatives [IsDedekindDomain Order]
    (H : SmallIdealRepresentatives) : IsPrincipalIdealRing Order := by
  constructor
  intro I
  by_cases hI : I = 0
  · exact ⟨0, by simp [hI]⟩
  obtain ⟨J,a,b,hJ,hbound,ha,hIJ⟩ := H I hI
  obtain ⟨c,hc⟩ := smallNorm_isPrincipal hJ hbound
  rw [hc, Ideal.span_singleton_mul_span_singleton] at hIJ
  have Hmem : c*b ∈ Ideal.span {a} :=
    Ideal.mul_le_right (hIJ ▸ Ideal.mem_span_singleton_self (c*b))
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp Hmem
  have hspan : Ideal.span {a} ≠ (0 : Ideal Order) := by
    rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  have H' : I * Ideal.span {a} = Ideal.span {r} * Ideal.span {a} := by
    rw [hIJ, Ideal.span_singleton_mul_span_singleton, hr, mul_comm a r]
  exact ⟨r, mul_right_cancel₀ hspan H'⟩

/-- The point list from the precise small ideal class representatives and the
two unit group inputs of the manuscript. -/
theorem indexTwoMinusPointList_of_minkowski_and_unitRank [IsDedekindDomain Order]
    (Hm : SmallIdealRepresentatives) (Hcyc : CyclicNormOneUnits)
    (Hquartic : IndexTwoQuartic.TwoGeneratorUnitGroup) : IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_classNumber_and_unitRank
    (principalIdealRing_of_smallRepresentatives Hm) Hcyc Hquartic

end HaiWalsh.IndexTwoCubic
