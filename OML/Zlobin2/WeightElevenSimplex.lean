import OML.Zlobin2.CutoffChains
import OML.Zlobin2.SimplexIntegral
import Mathlib.Tactic.FinCases

namespace Zlobin2

open MeasureTheory Set
open scoped BigOperators

private inductive DualityForm where
  | zero
  | negative
  | difference
  deriving DecidableEq

private noncomputable def DualityForm.kernel : DualityForm → ℝ → ℝ
  | .zero => letterKernel .zero
  | .negative => letterKernel (.sign true)
  | .difference => dualityDifferenceKernel

private def DualityForm.swap : DualityForm → DualityForm
  | .zero => .difference
  | .negative => .negative
  | .difference => .zero

private def leftForms (i : Fin 11) : DualityForm :=
  if i = 0 ∨ i = 2 then .zero else if i = 10 then .difference else .negative

private def rightForms (i : Fin 11) : DualityForm :=
  if i = 0 then .zero else if i = 8 ∨ i = 10 then .difference else .negative

private theorem rightForms_rev (i : Fin 11) : rightForms i.rev = (leftForms i).swap := by
  fin_cases i <;> decide +kernel

private theorem left_density (x : Fin 11 → ℝ) :
    (∏ i, (leftForms i).kernel (x i)) =
      simplexWordDensity (encode (dualityLeftBlocks true)) x -
        simplexWordDensity (encode (dualityLeftBlocks false)) x := by
  change (∏ i, (leftForms i).kernel (x i)) =
      (∏ i : Fin 11, letterKernel ((encode (dualityLeftBlocks true)).get i) (x i)) -
      (∏ i : Fin 11, letterKernel ((encode (dualityLeftBlocks false)).get i) (x i))
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [leftForms, DualityForm.kernel, dualityDifferenceKernel, dualityLeftBlocks, encode, encodeFrom]
  ring

private theorem right_density (x : Fin 11 → ℝ) :
    (∏ i, (rightForms i).kernel (x i)) =
      simplexWordDensity (encode (dualityRightBlocks false false)) x -
        simplexWordDensity (encode (dualityRightBlocks false true)) x -
        simplexWordDensity (encode (dualityRightBlocks true false)) x +
        simplexWordDensity (encode (dualityRightBlocks true true)) x := by
  change (∏ i, (rightForms i).kernel (x i)) =
      (∏ i : Fin 11, letterKernel ((encode (dualityRightBlocks false false)).get i) (x i)) -
      (∏ i : Fin 11, letterKernel ((encode (dualityRightBlocks false true)).get i) (x i)) -
      (∏ i : Fin 11, letterKernel ((encode (dualityRightBlocks true false)).get i) (x i)) +
      (∏ i : Fin 11, letterKernel ((encode (dualityRightBlocks true true)).get i) (x i))
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [rightForms, DualityForm.kernel, dualityDifferenceKernel, dualityRightBlocks, encode, encodeFrom]
  ring

private theorem left_interior_integral :
    (∫ x in decreasingSimplex 11 1, ∏ i, (leftForms i).kernel (x i)) =
      outerCutoffValue (dualityLeftBlocks true) - outerCutoffValue (dualityLeftBlocks false) := by
  have ht := simplexIntegral_eq_outerCutoffValue (dualityLeftBlocks true) (Or.inr (by simp [AdmissibleBlocks, dualityLeftBlocks]))
  have hf := simplexIntegral_eq_outerCutoffValue (dualityLeftBlocks false) (Or.inr (by simp [AdmissibleBlocks, dualityLeftBlocks]))
  simp_rw [left_density]
  change (∫ x in decreasingSimplex 11 1,
      simplexWordDensity (encode (dualityLeftBlocks true)) x -
        simplexWordDensity (encode (dualityLeftBlocks false)) x) = _
  exact (integral_sub ht.1 hf.1).trans (congrArg₂ (· - ·) ht.2 hf.2)

private theorem right_interior_integral :
    (∫ x in decreasingSimplex 11 1, ∏ i, (rightForms i).kernel (x i)) =
      outerCutoffValue (dualityRightBlocks false false) - outerCutoffValue (dualityRightBlocks false true) -
        outerCutoffValue (dualityRightBlocks true false) + outerCutoffValue (dualityRightBlocks true true) := by
  have hff := simplexIntegral_eq_outerCutoffValue (dualityRightBlocks false false)
    (Or.inr (by simp [AdmissibleBlocks, dualityRightBlocks]))
  have hft := simplexIntegral_eq_outerCutoffValue (dualityRightBlocks false true)
    (Or.inr (by simp [AdmissibleBlocks, dualityRightBlocks]))
  have htf := simplexIntegral_eq_outerCutoffValue (dualityRightBlocks true false)
    (Or.inr (by simp [AdmissibleBlocks, dualityRightBlocks]))
  have htt := simplexIntegral_eq_outerCutoffValue (dualityRightBlocks true true)
    (Or.inr (by simp [AdmissibleBlocks, dualityRightBlocks]))
  simp_rw [right_density]
  change (∫ x in decreasingSimplex 11 1,
      simplexWordDensity (encode (dualityRightBlocks false false)) x -
        simplexWordDensity (encode (dualityRightBlocks false true)) x -
        simplexWordDensity (encode (dualityRightBlocks true false)) x +
        simplexWordDensity (encode (dualityRightBlocks true true)) x) = _
  exact (integral_add ((hff.1.sub hft.1).sub htf.1) htt.1).trans
    (congrArg₂ (· + ·) ((integral_sub (hff.1.sub hft.1) htf.1).trans
      (congrArg₂ (· - ·) ((integral_sub hff.1 hft.1).trans (congrArg₂ (· - ·) hff.2 hft.2)) htf.2)) htt.2)

/-- The numerical six-term identity in Theorem 2. The substitution on the
strict simplex reverses the order of the integration variables and exchanges
the zero and difference kernels. -/
theorem weightEleven_sixTerm_identity :
    outerCutoffValue (dualityLeftBlocks true) - outerCutoffValue (dualityLeftBlocks false) =
      outerCutoffValue (dualityRightBlocks false false) - outerCutoffValue (dualityRightBlocks false true) -
        outerCutoffValue (dualityRightBlocks true false) + outerCutoffValue (dualityRightBlocks true true) := by
  rw [← left_interior_integral, ← right_interior_integral]
  apply integral_duality_simplex (k := fun i => (leftForms i).kernel)
    (l := fun i => (rightForms i).kernel)
  intro i t ht
  rw [rightForms_rev]
  obtain ⟨ha, hd, hc⟩ := duality_pullback_kernels ht
  cases h : leftForms i
  · exact ha
  · exact hc
  · exact hd

/-- The absolute cutoff sums for all six terms in the numerical identity converge. -/
theorem weightEleven_absolute_convergence (s t : Bool) :
    (∃ z, Filter.Tendsto
      (fun N => ((chainsThrough (dualityLeftBlocks t).length N).map
        fun ns => ‖chainSummand (dualityLeftBlocks t) ns‖).sum) Filter.atTop (nhds z)) ∧
    (∃ z, Filter.Tendsto
      (fun N => ((chainsThrough (dualityRightBlocks s t).length N).map
        fun ns => ‖chainSummand (dualityRightBlocks s t) ns‖).sum) Filter.atTop (nhds z)) := by
  exact ⟨⟨_, tendsto_absolute_chainSum _ _ (by decide)⟩,
    ⟨_, tendsto_absolute_chainSum _ _ (by decide)⟩⟩

end Zlobin2
