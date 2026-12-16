import OML.Zlobin2.IntegralWords
import Mathlib.Tactic.Module

namespace Zlobin2

/-- The factor relating BBV's positive negative-letter form to the signed
integral form used in the paper. -/
def bbvWordSign {R : Type*} [Ring R] (w : Word) : R :=
  (-1) ^ (w.filter fun a => decide (a = Letter.sign true)).length

theorem bbvWordSign_append {R : Type*} [Ring R] (u v : Word) :
    (bbvWordSign (u ++ v) : R) = bbvWordSign u * bbvWordSign v := by
  simp [bbvWordSign, List.filter_append, pow_add]

noncomputable def bbvLetterKernel (a : Letter) (t : ℝ) : ℝ :=
  bbvWordSign [a] * letterKernel a t

@[simp] theorem bbvLetterKernel_negative (t : ℝ) :
    bbvLetterKernel (.sign true) t = 1 / (1 + t) := by
  norm_num [bbvLetterKernel, bbvWordSign, letterKernel, signValue, div_eq_mul_inv]

/-- Iteration of BBV's letter kernels with the same outer cutoff. -/
noncomputable def bbvIteratedIntegral : Word → ℝ → ℝ
  | [], _ => 1
  | a :: w, t => ∫ x in 0..t, bbvLetterKernel a x * bbvIteratedIntegral w x

theorem bbvIteratedIntegral_sign (w : Word) (t : ℝ) :
    bbvIteratedIntegral w t = bbvWordSign w * iteratedWordIntegral w t := by
  induction w generalizing t with
  | nil => simp [bbvIteratedIntegral, bbvWordSign, iteratedWordIntegral]
  | cons a w ih =>
    rw [bbvIteratedIntegral, iteratedWordIntegral,
      show (bbvWordSign (a :: w) : ℝ) = bbvWordSign [a] * bbvWordSign w from
        bbvWordSign_append [a] w, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [ih, bbvLetterKernel]
    ring

theorem bbvIteratedIntegral_tendsto (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    Filter.Tendsto (bbvIteratedIntegral (encode u)) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((bbvWordSign (encode u) : ℝ) * outerCutoffValue u)) := by
  change Filter.Tendsto (fun t => bbvIteratedIntegral (encode u) t) _ _
  simp only [bbvIteratedIntegral_sign]
  exact tendsto_const_nhds.mul (tendsto_iteratedWordIntegral u hu)

noncomputable def bbvSignChange : WordSpace →ₗ[ℚ] WordSpace :=
  Finsupp.linearCombination ℚ fun w => (bbvWordSign w : ℚ) • basis w

@[simp] theorem bbvSignChange_basis (w : Word) :
    bbvSignChange (basis w) = (bbvWordSign w : ℚ) • basis w := by
  simp [bbvSignChange, basis]

private def bbv62Word (a c : Bool) : Word :=
  List.replicate 5 .zero ++ [Letter.sign a, Letter.zero, Letter.sign c]

/-- The single ordinary doubling row printed by the Data Mine driver at (6,2). -/
noncomputable def bbvOrdinaryDoubling62 : WordSpace :=
  (64 : ℚ) • basis (bbv62Word true true) - 64 • basis (bbv62Word true false) -
    64 • basis (bbv62Word false true) + 63 • basis (bbv62Word false false)

theorem bbvSignChange_distributionDifference :
    bbvSignChange distributionDifference = -bbvOrdinaryDoubling62 := by
  simp [distributionDifference, wordSum, distributionWord, encodeFrom, bbvWordSign,
    bbvOrdinaryDoubling62, bbv62Word]
  module

end Zlobin2
