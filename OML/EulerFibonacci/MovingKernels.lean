import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OML.EulerFibonacci.Deletion

/-! # Pointwise identities in the moving-pole differential equation -/

namespace EulerFibonacci

open MovingLetter DeletionPoint

/-- The two contributions on the common face of adjacent integration variables. -/
theorem adjacent_face_partial_fraction {t b d b' d' : ℝ} (hb : t ≠ b) (hd : t ≠ d)
    (hbd : b ≠ d) :
    (b' - d') / ((t - b) * (t - d)) =
      (b' - d') / (b - d) * (1 / (t - b) - 1 / (t - d)) := by
  field_simp [sub_ne_zero.mpr hb, sub_ne_zero.mpr hd, sub_ne_zero.mpr hbd]
  ring

/-- At fixed integration variable the moving kernel differentiates by
minus the pole velocity times its derivative in the integration variable. -/
theorem hasDerivAt_movingKernel {b : ℝ → ℝ} {z velocity t : ℝ}
    (h : HasDerivAt b velocity z) (ht : t ≠ b z) :
    HasDerivAt (fun s => (t - b s)⁻¹) (velocity / (t - b z) ^ 2) z := by
  change HasDerivAt ((fun s => t - b s)⁻¹) (velocity / (t - b z) ^ 2) z
  simpa only [neg_neg] using (h.const_sub t).inv (sub_ne_zero.mpr ht)

def squaredCoordinate : MovingLetter → ℝ → ℝ
  | X => fun _ => 0
  | A => fun _ => -1
  | D => fun z => -z ^ 2

private def squaredVelocity : MovingLetter → ℝ → ℝ
  | X | A => fun _ => 0
  | D => fun z => -(2 * z)

private theorem hasDerivAt_squaredCoordinate (a : MovingLetter) (z : ℝ) :
    HasDerivAt (squaredCoordinate a) (squaredVelocity a z) z := by
  cases a with
  | X => exact hasDerivAt_const _ _
  | A => exact hasDerivAt_const _ _
  | D =>
    change HasDerivAt (-(id : ℝ → ℝ) ^ 2) (-(2 * z)) z
    simpa using ((hasDerivAt_id z).pow 2).neg

/-- The outer edge contributes the simple poles recorded by its order table. -/
theorem hasDerivAt_log_squaredOuter (a : MovingLetter) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => Real.log (x - squaredCoordinate a x))
      ((outerOrder zero a : ℝ) / z + (outerOrder negOne a : ℝ) / (z + 1)) z := by
  have hp : 0 < z + 1 := by linarith
  have hsq : 0 < z + z ^ 2 := by positivity
  have hne : z - squaredCoordinate a z ≠ 0 := by
    cases a with
    | X => simpa [squaredCoordinate] using hz.ne'
    | A => simpa [squaredCoordinate] using hp.ne'
    | D => simpa [squaredCoordinate] using hsq.ne'
  have h := ((hasDerivAt_id z).sub (hasDerivAt_squaredCoordinate a z)).log hne
  convert! h using 1
  all_goals
    cases a <;> simp [squaredCoordinate, squaredVelocity, outerOrder]
    field_simp [hz.ne', hp.ne', hsq.ne']
    ring

/-- The internal squared-alphabet logarithmic derivative, before parity reduction. -/
theorem hasDerivAt_log_squaredInner (a b : MovingLetter) {z : ℝ} (hz : 0 < z) (hz₁ : z < 1) :
    HasDerivAt (fun x => Real.log (squaredCoordinate a x - squaredCoordinate b x))
      ((innerOrder zero a b : ℝ) / z + (innerOrder one a b : ℝ) / (z - 1) +
        (innerOrder negOne a b : ℝ) / (z + 1)) z := by
  by_cases hab : a = b
  · subst b
    cases a <;> simpa [innerOrder] using (hasDerivAt_const z (Real.log 0))
  have hp : 0 < z + 1 := by linarith
  have hq : z - 1 < 0 := by linarith
  have hs : 0 < z ^ 2 := sq_pos_of_pos hz
  have hr : z ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hz₁) hp]
  have hdiff : squaredCoordinate a z - squaredCoordinate b z ≠ 0 := by
    cases a <;> cases b <;> simp [squaredCoordinate] at hab ⊢
    all_goals first | positivity | linarith
  have h := ((hasDerivAt_squaredCoordinate a z).sub (hasDerivAt_squaredCoordinate b z)).log hdiff
  have hq' : -1 + z ≠ 0 := by linarith
  have hr' : -1 + z ^ 2 ≠ 0 := by linarith
  have hr'' : -z ^ 2 + 1 ≠ 0 := by linarith
  convert! h using 1
  all_goals cases a <;> cases b <;> simp [squaredCoordinate, squaredVelocity, innerOrder] <;>
    field_simp [hz.ne', hp.ne', hq.ne, hs.ne', hq', hr', hr''] <;> ring

/-- The first alphabet uses the same three label slots, with `D` denoting
the moving endpoint rather than the negative square. -/
def firstCoordinate : MovingLetter → ℝ → ℝ
  | X => fun _ => 0
  | A => fun _ => -1
  | D => id

private def firstVelocity : MovingLetter → ℝ
  | X | A => 0
  | D => 1

private theorem hasDerivAt_firstCoordinate (a : MovingLetter) (z : ℝ) :
    HasDerivAt (firstCoordinate a) (firstVelocity a) z := by
  cases a with
  | X => exact hasDerivAt_const _ _
  | A => exact hasDerivAt_const _ _
  | D => exact hasDerivAt_id _

def firstInnerOrder : DeletionPoint → MovingLetter → MovingLetter → ℕ
  | zero, X, D | zero, D, X | negOne, A, D | negOne, D, A => 1
  | _, _, _ => 0

def firstOuterOrder : DeletionPoint → MovingLetter → ℕ
  | zero, X | negOne, A => 1
  | _, _ => 0

/-- Only the points zero and minus one occur in the first alphabet's edge derivatives. -/
theorem hasDerivAt_log_firstInner (a b : MovingLetter) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => Real.log (firstCoordinate a x - firstCoordinate b x))
      ((firstInnerOrder zero a b : ℝ) / z + (firstInnerOrder negOne a b : ℝ) / (z + 1)) z := by
  by_cases hab : a = b
  · subst b
    cases a <;> simpa [firstInnerOrder] using (hasDerivAt_const z (Real.log 0))
  have hp : 0 < z + 1 := by linarith
  have hd : firstCoordinate a z - firstCoordinate b z ≠ 0 := by
    cases a <;> cases b <;> simp [firstCoordinate] at hab ⊢
    all_goals linarith
  have h := ((hasDerivAt_firstCoordinate a z).sub (hasDerivAt_firstCoordinate b z)).log hd
  convert! h using 1
  all_goals
    cases a <;> cases b <;> simp [firstCoordinate, firstVelocity, firstInnerOrder]
    field_simp [hz.ne', hp.ne', show -1 - z ≠ 0 by linarith]
    ring

/-- The outer edge at the moving endpoint uses the same two simple kernels. -/
theorem hasDerivAt_log_firstOuter (a : MovingLetter) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => Real.log (x - firstCoordinate a x))
      ((firstOuterOrder zero a : ℝ) / z + (firstOuterOrder negOne a : ℝ) / (z + 1)) z := by
  have h := hasDerivAt_log_firstInner D a hz
  cases a <;> exact h


end EulerFibonacci
