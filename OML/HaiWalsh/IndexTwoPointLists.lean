import OML.HaiWalsh.IndexTwoCubicMaximalOrder
import OML.HaiWalsh.IndexTwoNumberFieldInputs
import OML.HaiWalsh.IndexTwoQuarticSignature

/-! The complete two signed cubic lists and the corresponding Pell solution. -/

namespace HaiWalsh

/-- All signed cubic points used in the index-two comparison. -/
theorem indexTwo_signed_cubic {t z σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (H : t^3+2*t+1 = σ*z^2) :
    σ = 1 ∧
      ((t = 0 ∧ (z = 1 ∨ z = -1)) ∨
       (t = 1 ∧ (z = 2 ∨ z = -2)) ∨
       (t = 8 ∧ (z = 23 ∨ z = -23))) := by
  let e := IndexTwoCubic.ringOfIntegersModel
  have hp := IndexTwoCubic.principalIdealRing_of_numberField e
  have hc := IndexTwoCubic.cyclicNormOneUnits_of_ringOfIntegers e
    (IndexTwoCubic.degree_of_ringOfIntegers_model e) (IndexTwoCubic.real_places_of_ringOfIntegers_model e)
  have hclasses := IndexTwoCubic.squareClasses_of_principalSquares hc
    (IndexTwoCubic.principalSquares_of_principalIdealRing hp)
  have hidx := IndexTwoQuartic.odd_index_of_twoGeneratorUnitGroup IndexTwoQuartic.twoGeneratorUnitGroup_model
  have hquartic := IndexTwoQuartic.quartic_identification_of_normalized_congruences
    (fun _p _q _ _ hq => IndexTwoQuartic.normalizedCongruences_of_unitCongruences
      (IndexTwoQuartic.unitCongruences_of_odd_index hidx hq))
  exact indexTwo_signed_cubic_of_classes_and_quartic
    (IndexTwoCubic.coefficientClasses_of_squareClasses hclasses) hquartic hσ H

/-- The negative-shift index-two point list with no external inputs. -/
theorem indexTwoMinusPointList : IndexTwoMinusPointList := by
  intro t z H
  exact (indexTwo_signed_cubic (σ := 1) (Or.inl rfl) (by simpa using H.symm)).2

/-- The cubic with constant term one has exactly the six indicated integer points. -/
theorem index_two_minus_curve_points {t z : ℤ} :
    z^2 = t^3+2*t+1 ↔
      (t = 0 ∧ (z = 1 ∨ z = -1)) ∨
      (t = 1 ∧ (z = 2 ∨ z = -2)) ∨
      (t = 8 ∧ (z = 23 ∨ z = -23)) := by
  refine ⟨indexTwoMinusPointList t z,?_⟩
  rintro (⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩) <;> norm_num

/-- The cubic with constant term minus one has no integer points. -/
theorem index_two_plus_curve_impossible (t z : ℤ) : z^2 ≠ t^3+2*t-1 := by
  intro H
  have h : (-t)^3+2*(-t)+1 = (-1 : ℤ)*z^2 := by linear_combination H
  have hσ := (indexTwo_signed_cubic (Or.inr rfl) h).1
  norm_num at hσ

/-- Exactly one positive solution occurs at Pell index two. -/
theorem index_two_solution_iff {x y z s : ℤ} :
    IsSolution x y z s ∧ z^2+s = V y 2 ↔ x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1 := by
  refine ⟨fun H => index_two indexTwoMinusPointList H.1 H.2,?_⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  norm_num [IsSolution,V_two]

end HaiWalsh
