import OML.HaiWalsh.IndexTwoCubicDiscriminant
import OML.HaiWalsh.IndexTwoCubicIdealFactorization

/-! The small integral ideals in the cubic class number argument. -/

namespace HaiWalsh.IndexTwoCubic

local instance : IsDomain Order := order_isDomain
local instance : Module.Free ℤ Order := definingPolynomial_monic.free_adjoinRoot
local instance : Module.Finite ℤ Order := definingPolynomial_monic.finite_adjoinRoot
local instance : Infinite Order := Module.Free.infinite ℤ Order

private theorem residueIdeal_two_one : residueIdeal 2 1 = Ideal.span {(1+theta : Order)} := by
  have H : (2 : Order) = (1+theta)*(theta^2-theta+3) := by
    linear_combination -theta_relation
  have Hmem : (2 : Order) ∈ Ideal.span {(1+theta : Order)} :=
    Ideal.mem_span_singleton.mpr ⟨_,H⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · simpa [hx] using Hmem
    · rw [Set.mem_singleton_iff.mp hx]
      change (1 : Order)-theta ∈ _
      rw [show (1 : Order)-theta = 2-(1+theta) by ring]
      exact Ideal.sub_mem _ Hmem (Ideal.mem_span_singleton_self (1+theta : Order))
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have htwo : (2 : Order) ∈ residueIdeal 2 1 := Ideal.subset_span (by simp)
    have hroot : (1 : Order)-theta ∈ residueIdeal 2 1 := Ideal.subset_span (by simp)
    rw [show (1 : Order)+theta = 2-(1-theta) by ring]
    exact Ideal.sub_mem _ htwo hroot

/-- The cubic order has a unique two-element quotient by an ideal. -/
theorem ideal_of_card_two {I : Ideal Order} (hc : Nat.card (Order ⧸ I) = 2) :
    I = Ideal.span {(1+theta : Order)} := by
  let : Nontrivial (Order ⧸ I) := by
    obtain ⟨x,y,hxy,_⟩ := Nat.card_eq_two_iff.mp hc
    exact ⟨⟨x,y,hxy⟩⟩
  obtain ⟨x,_,hxuniq⟩ := (Nat.card_eq_two_iff' (0 : Order ⧸ I)).mp hc
  have hx₁ : x = 1 := (hxuniq 1 one_ne_zero).symm
  have hθ : Ideal.Quotient.mk I theta = 1 := by
    rw [← hx₁]
    apply hxuniq
    intro hzero
    have H := congrArg (Ideal.Quotient.mk I) theta_mul_eta
    rw [map_mul,hzero,zero_mul,map_neg,map_one] at H
    exact one_ne_zero (neg_eq_zero.mp H.symm)
  have htwo : (2 : Order ⧸ I) = 0 := by
    by_contra ht
    have H := (hxuniq 2 ht).trans hx₁
    exact one_ne_zero (by rwa [← one_add_one_eq_two, add_eq_right] at H)
  have hm : (2 : Order) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_ofNat,htwo]
  have ht : (1 : Order)-theta ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,hθ,sub_self]
  rw [← residueIdeal_two_one]
  symm
  exact (residueIdeal_isMaximal Nat.prime_two (t := 1) (by decide)).eq_of_le
    (Ideal.Quotient.nontrivial_iff.mp inferInstance)
      (Ideal.span_le.mpr (by
        intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact hm
        · exact Set.mem_singleton_iff.mp ha ▸ ht))

/-- The cubic order has a unique ideal of absolute norm two. -/
theorem ideal_of_norm_two [IsDedekindDomain Order] {I : Ideal Order}
    (HI : Ideal.absNorm I = 2) : I = Ideal.span {(1+theta : Order)} :=
  ideal_of_card_two ((Ideal.absNorm_apply I).symm.trans HI)

/-- Every nonzero ideal below the cubic Minkowski bound is principal. -/
theorem smallNorm_isPrincipal [IsDedekindDomain Order] {I : Ideal Order}
    (hI : I ≠ 0) (hbound : Ideal.absNorm I < 3) : I.IsPrincipal := by
  have h₀ : Ideal.absNorm I ≠ 0 := by
    intro h
    exact hI ((Ideal.absNorm_eq_zero_iff.mp h).trans Ideal.zero_eq_bot.symm)
  have h : Ideal.absNorm I = 1 ∨ Ideal.absNorm I = 2 := by omega
  rcases h with h | h
  · rw [Ideal.absNorm_eq_one_iff] at h
    exact ⟨1,by simp [h]⟩
  · exact ⟨1+theta, ideal_of_norm_two h⟩

end HaiWalsh.IndexTwoCubic
