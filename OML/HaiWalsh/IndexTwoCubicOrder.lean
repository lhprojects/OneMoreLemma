import OML.HaiWalsh.IndexTwoCubicArithmetic
import OML.HaiWalsh.IndexTwoQuarticComparison
import Mathlib.RingTheory.AdjoinRoot

/-! The two cubic square classes and their integer coordinates. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial

noncomputable def definingPolynomial : ℤ[X] := X^3+2*X+1

theorem definingPolynomial_monic : definingPolynomial.Monic := by
  unfold definingPolynomial
  monicity!

theorem definingPolynomial_natDegree : definingPolynomial.natDegree = 3 := by
  unfold definingPolynomial
  compute_degree!

abbrev Order := AdjoinRoot definingPolynomial

noncomputable def theta : Order := AdjoinRoot.root definingPolynomial

/-- This basis element is the negative of the inverse of theta. -/
noncomputable def eta : Order := theta^2+2

theorem theta_relation : theta^3+2*theta+1 = 0 := by
  have H : (X^3+2*X+1 : ℤ[X]).eval₂ (AdjoinRoot.of definingPolynomial) theta = 0 :=
    AdjoinRoot.eval₂_root definingPolynomial
  rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_ofNat, eval₂_one] at H
  exact H

theorem theta_mul_eta : theta*eta = -1 := by
  unfold eta
  linear_combination theta_relation

private noncomputable def coordinates (d b c : ℤ) : Order :=
  (d : Order)+(b : Order)*theta+(c : Order)*eta

private noncomputable def coordinatePolynomial (d b c : ℤ) : ℤ[X] :=
  C (d+2*c)+C b*X+C c*X^2

private theorem coordinatePolynomial_mk (d b c : ℤ) :
    AdjoinRoot.mk definingPolynomial (coordinatePolynomial d b c) = coordinates d b c := by
  have Hof (n : ℤ) : AdjoinRoot.of definingPolynomial n = (n : Order) := by
    simp
  simp only [coordinatePolynomial, coordinates, theta, eta, map_add, map_mul, map_pow,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X, Hof]
  push_cast
  ring

private theorem coordinatePolynomial_degree_lt (d b c : ℤ) :
    (coordinatePolynomial d b c).degree < (3 : WithBot ℕ) := by
  have H : (coordinatePolynomial d b c).degree ≤ (2 : WithBot ℕ) := by
    unfold coordinatePolynomial
    compute_degree!
  exact H.trans_lt (by decide)

private theorem coordinates_injective {d b c d' b' c' : ℤ}
    (h : coordinates d b c = coordinates d' b' c') : d = d' ∧ b = b' ∧ c = c' := by
  have hmk :
      AdjoinRoot.mk definingPolynomial (coordinatePolynomial d b c) =
        AdjoinRoot.mk definingPolynomial (coordinatePolynomial d' b' c') := by
    simp only [coordinatePolynomial_mk, h]
  have hdeg : (coordinatePolynomial d b c - coordinatePolynomial d' b' c').degree <
      definingPolynomial.degree := by
    rw [degree_eq_natDegree definingPolynomial_monic.ne_zero, definingPolynomial_natDegree]
    exact (degree_sub_le _ _).trans_lt (max_lt (coordinatePolynomial_degree_lt _ _ _)
      (coordinatePolynomial_degree_lt _ _ _))
  have he : coordinatePolynomial d b c = coordinatePolynomial d' b' c' := by
    apply sub_eq_zero.mp
    by_contra hn
    exact (definingPolynomial_monic.not_dvd_of_degree_lt hn hdeg) (AdjoinRoot.mk_eq_mk.mp hmk)
  have hc := congrArg (fun p : ℤ[X] => p.coeff 2) he
  have hb := congrArg (fun p : ℤ[X] => p.coeff 1) he
  have hd := congrArg (fun p : ℤ[X] => p.coeff 0) he
  simp only [coordinatePolynomial, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at hc hb hd
  norm_num at hc hb hd
  exact ⟨by omega, hb, hc⟩

private theorem every_element_has_coordinates (v : Order) :
    ∃ d b c : ℤ, v = coordinates d b c := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective v
  let Q := P %ₘ definingPolynomial
  have hne : definingPolynomial ≠ 1 := by
    intro h
    have H := definingPolynomial_natDegree
    simp [h] at H
  have hdeg : Q.natDegree < 3 := by
    simpa [Q, definingPolynomial_natDegree] using
      natDegree_modByMonic_lt P definingPolynomial_monic hne
  have hrep := Q.as_sum_range_C_mul_X_pow' hdeg
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one] at hrep
  refine ⟨Q.coeff 0-2*Q.coeff 2, Q.coeff 1, Q.coeff 2, ?_⟩
  rw [← coordinatePolynomial_mk]
  have H : coordinatePolynomial (Q.coeff 0-2*Q.coeff 2) (Q.coeff 1) (Q.coeff 2) = Q := by
    unfold coordinatePolynomial
    have he : Q.coeff 0-2*Q.coeff 2+2*Q.coeff 2 = Q.coeff 0 := by ring
    rw [he]
    exact hrep.symm
  rw [H]
  exact (AdjoinRoot.mk_leftInverse definingPolynomial_monic (AdjoinRoot.mk definingPolynomial P)).symm

theorem coordinates_square (d b c : ℤ) :
    (coordinates d b c)^2 =
      coordinates (d^2-2*b*(b+c)) (2*b*d-c^2) (b^2+2*c^2+2*d*c) := by
  unfold coordinates eta
  push_cast
  linear_combination (2*(b : Order)*c+(c : Order)^2*theta)*theta_relation

private theorem scalar_mul_coordinates (s d b c : ℤ) :
    (s : Order)*coordinates d b c = coordinates (s*d) (s*b) (s*c) := by
  simp only [coordinates, Int.cast_mul]
  ring

/-- The arithmetic square-class decomposition in the cubic order. The
class-number and norm-one unit argument in Appendix B supplies this input. -/
def SquareClasses : Prop :=
  ∀ t z σ : ℤ, (σ = 1 ∨ σ = -1) → t^3+2*t+1 = σ*z^2 →
    ∃ v : Order, (t : Order)-theta = (σ : Order)*v^2 ∨
      1+(t : Order)*eta = (σ : Order)*v^2

/-- A square-class decomposition gives the two integer coefficient systems. -/
theorem coefficientClasses_of_squareClasses (hclasses : SquareClasses) :
    IndexTwoCubicCoefficientClasses := by
  intro t z σ hσ hh
  obtain ⟨v, h⟩ := hclasses t z σ hσ hh
  obtain ⟨d,b,c,rfl⟩ := every_element_has_coordinates v
  refine ⟨b,c,d,?_⟩
  have hσ2 : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσcancel {n : ℤ} (hn : σ*n = 0) : n = 0 := by
    rcases mul_eq_zero.mp hn with hs | hn
    · nlinarith only [hσ2, hs]
    · exact hn
  rcases h with h | h <;> rw [coordinates_square, scalar_mul_coordinates] at h
  · have H : coordinates t (-1) 0 = (t : Order)-theta := by
      simp only [coordinates, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul, zero_mul,
        add_zero, sub_eq_add_neg]
    rw [← H] at h
    obtain ⟨hd,hb,hc⟩ := coordinates_injective h
    exact Or.inl ⟨hσcancel hc.symm, by linear_combination -σ*hb-(2*b*d-c^2)*hσ2, hd⟩
  · have H : coordinates 1 0 t = 1+(t : Order)*eta := by
      simp only [coordinates, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
    rw [← H] at h
    obtain ⟨hd,hb,hc⟩ := coordinates_injective h
    have HB := hσcancel hb.symm
    exact Or.inr ⟨by linarith only [HB],
      by linear_combination -σ*hd-(d^2-2*b*(b+c))*hσ2,
      by linear_combination σ*hc+(b^2+2*c^2+2*d*c)*hσ2⟩

/-- The index-two point list from the cubic square classes and the normalized
quartic congruences, including the integer deductions in both orders. -/
theorem indexTwoMinusPointList_of_order_inputs (hclasses : SquareClasses)
    (hquartic : ∀ p q : ℤ, 0 < p → Odd p → p^4+8*p*q^3-8*q^4 = 1 →
      IndexTwoQuartic.NormalizedUnitCongruences p q) :
    IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_classes_and_quartic (coefficientClasses_of_squareClasses hclasses)
    (IndexTwoQuartic.quartic_identification_of_normalized_congruences hquartic)

end HaiWalsh.IndexTwoCubic
