import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Kernel identities and bounds for the zero-end confluence calculation -/

namespace EulerFibonacci

/-- After scaling `t = zy`, an occurrence of the pole at `-1` supplies
a factor bounded by `z` on the unit interval. -/
theorem firstAlphabet_kernel_bound {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    0 ≤ z / (1 + z * y) ∧ z / (1 + z * y) ≤ z := by
  have hzy := mul_nonneg hz hy
  have hdenom : 0 < 1 + z * y := by linarith
  refine ⟨div_nonneg hz hdenom.le, (div_le_iff₀ hdenom).mpr ?_⟩
  nlinarith [mul_nonneg hz hzy]

/-- On the truncated interval, replacing the pole at `-1` by `-z²`
bounds each replaced factor by `z` times its replacement. -/
theorem squaredAlphabet_kernel_ratio_bound {z t : ℝ} (hz₁ : z ≤ 1)
    (ht : 0 ≤ t) (htz : t ≤ z) :
    0 ≤ (t + z ^ 2) / (1 + t) ∧ (t + z ^ 2) / (1 + t) ≤ z := by
  have hdenom : 0 < 1 + t := by linarith
  refine ⟨div_nonneg (by positivity) hdenom.le, (div_le_iff₀ hdenom).mpr ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hz₁) (sub_nonneg.mpr htz)]

/-- The transformed endpoint and its logarithm for `y = t/(t+z²)`. -/
theorem squaredAlphabet_endpoint {z : ℝ} (hz : 0 < z) :
    z / (z + z ^ 2) = 1 / (1 + z) ∧
      Real.log (1 - 1 / (1 + z)) = Real.log z - Real.log (1 + z) := by
  have hz₁ : 0 < 1 + z := by linarith
  constructor
  · field_simp [hz.ne', hz₁.ne']
  · have h : 1 - 1 / (1 + z) = z / (1 + z) := by
      field_simp [hz₁.ne']
      ring
    rw [h, Real.log_div hz.ne' hz₁.ne']

/-- The two differential forms under `u = t/(1+t)` in the half-argument row. -/
theorem half_pullback_kernels {t : ℝ} (ht : 0 < t) :
    let u := t / (1 + t)
    let du := 1 / (1 + t) ^ 2
    du / u = 1 / t - 1 / (1 + t) ∧ du / (u - 1) = -(1 / (1 + t)) := by
  have ht₁ : 0 < 1 + t := by linarith
  have h : t / (1 + t) - 1 = -(1 / (1 + t)) := by
    field_simp [ht₁.ne']
    ring
  dsimp only
  constructor
  · field_simp [ht.ne', ht₁.ne']
    ring
  · rw [h]
    field_simp [ht₁.ne']

end EulerFibonacci
