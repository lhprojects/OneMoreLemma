import OML.HaiWalsh.IndexTwoCubicUnitClasses
import OML.HaiWalsh.IndexTwoQuarticIndependence
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The two signed square identities from the principal-ideal square. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial

theorem cubic_value_ne_zero (t : ℤ) : t^3+2*t+1 ≠ 0 := by
  intro H
  by_cases ht : 0 ≤ t
  · have hs : 0 ≤ t^3 := pow_nonneg ht _
    omega
  · have hs : t^3 ≤ 0 := by
      have hh : t^3 = t * t^2 := by ring
      rw [hh]
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg _)
    omega

theorem definingPolynomial_irreducible : Irreducible definingPolynomial := by
  have hn : definingPolynomial ≠ 1 := by
    intro H
    simpa [H] using definingPolynomial_natDegree
  apply (definingPolynomial_monic.irreducible_iff_lt_natDegree_lt hn).mpr
  intro q hq hdeg hdiv
  have hq1 : q.natDegree = 1 := by
    rw [definingPolynomial_natDegree, Finset.mem_Ioc] at hdeg
    omega
  rw [hq.eq_X_add_C hq1, ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot] at hdiv
  exact cubic_value_ne_zero (-(q.coeff 0)) (by simpa [IsRoot,definingPolynomial] using hdiv)

/-- The integral cubic order is a domain by irreducibility of its defining cubic. -/
theorem order_isDomain : IsDomain Order :=
  AdjoinRoot.isDomain_of_prime definingPolynomial_irreducible.prime

/-- The property of cubic points whose shifted element generates a square of
a principal ideal, as in the manuscript's ideal factorization. -/
def PrincipalSquares : Prop :=
  ∀ t z σ : ℤ, (σ = 1 ∨ σ = -1) → t^3+2*t+1 = σ*z^2 →
    ∃ v : Order, Ideal.span {((t : Order)-theta)} = Ideal.span {v}^2

private theorem norm_unit_eq_sign {t z σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (H : t^3+2*t+1 = σ*z^2) {u : Orderˣ} {v : Order}
    (huv : (t : Order)-theta = (u : Order)*v^2) : Algebra.norm ℤ (u : Order) = σ := by
  have hn := congrArg (Algebra.norm ℤ) huv
  rw [norm_shifted_theta,H,map_mul,map_pow] at hn
  have hz : z ≠ 0 := by
    intro h
    exact cubic_value_ne_zero t (by simpa [h] using H)
  have hzpos : 0 < z^2 := sq_pos_of_ne_zero hz
  have hu : IsUnit (Algebra.norm ℤ (u : Order)) := u.isUnit.map (Algebra.norm ℤ)
  rcases Int.isUnit_iff.mp hu with hu | hu <;> rcases hσ with rfl | rfl <;>
    rw [hu] at hn ⊢ <;> first | rfl | nlinarith only [hn, hzpos, sq_nonneg (Algebra.norm ℤ v)]

private theorem exists_normOne_factor {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {u : Orderˣ}
    (hu : Algebra.norm ℤ (u : Order) = σ) :
    ∃ w : Orderˣ, Algebra.norm ℤ (w : Order) = 1 ∧ (u : Order) = (σ : Order)*w := by
  rcases hσ with rfl | rfl
  · exact ⟨u, hu, by simp⟩
  · refine ⟨-u, ?_, by simp⟩
    rw [Units.val_neg, ← neg_one_mul, map_mul, norm_neg_one, hu]
    norm_num

/-- Principal ideal squares and the norm-one group give the two exact cubic
identities used in the coefficient comparison. -/
theorem squareClasses_of_principalSquares (Hcyc : CyclicNormOneUnits) (Hsq : PrincipalSquares) :
    SquareClasses := by
  let : IsDomain Order := order_isDomain
  intro t z σ hσ H
  obtain ⟨v,hv⟩ := Hsq t z σ hσ H
  rw [Ideal.span_singleton_pow] at hv
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hv.symm
  have huv : (t : Order)-theta = (u : Order)*v^2 := hu.symm.trans (mul_comm _ _)
  obtain ⟨w,hwn,hw⟩ := exists_normOne_factor hσ (norm_unit_eq_sign hσ H huv)
  obtain ⟨x,hx|hx⟩ := normOne_square_classes Hcyc hwn
  · refine ⟨x*v, Or.inl ?_⟩
    rw [huv,hw,hx,mul_pow]
    ring
  · refine ⟨x*v, Or.inr ?_⟩
    calc
      1+(t : Order)*eta = ((t : Order)-theta)*eta := by
        linear_combination theta_mul_eta
      _ = (σ : Order)*(x*v)^2 := by
        rw [huv,hw,hx,mul_pow]
        linear_combination -((σ : Order)*x^2*v^2)*theta_mul_eta

/-- The point list from the ideal square and the two unit rank inputs. -/
theorem indexTwoMinusPointList_of_principalSquares (Hcyc : CyclicNormOneUnits)
    (Hsq : PrincipalSquares) (Hquartic : IndexTwoQuartic.TwoGeneratorUnitGroup) :
    IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_squareClasses_and_twoGeneratorUnitGroup
    (squareClasses_of_principalSquares Hcyc Hsq) Hquartic

end HaiWalsh.IndexTwoCubic
