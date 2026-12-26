import OML.HaiWalsh.MovingForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The moving quartic for arbitrary shifts and a bound on the radical. -/

open Polynomial Real UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

/-- The degree-four instance of the manuscript's moving estimate at `[v:1]`.
The coefficient of `X` makes the homogenized quartic primitive. -/
def RadicalQuarticEstimate (η C : ℝ) : Prop :=
  ∀ (f : ℤ[X]) (v : ℤ), f.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (f.coeff 1).natAbs = 1 →
    0 < v → f.eval v ≠ 0 →
    (2 - η) * log (v : ℝ) ≤
      log ((radical (f.eval v).natAbs : ℕ) : ℝ) +
        C * (1 + log (coefficientHeight f : ℝ))

theorem affineCubic_height_le {D s : ℤ} (hD : 0 < D) :
    coefficientHeight (affineCubic D s) ≤ D.natAbs * max 1 s.natAbs := by
  have hD1 : 1 ≤ D.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hD.ne')
  have hs : s.natAbs ≤ max 1 s.natAbs := le_max_right ..
  have h1 : 1 ≤ max 1 s.natAbs := le_max_left ..
  have hleD : D.natAbs ≤ D.natAbs * max 1 s.natAbs := by
    calc
      D.natAbs = D.natAbs * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hles : s.natAbs ≤ D.natAbs * max 1 s.natAbs := by
    calc
      s.natAbs ≤ max 1 s.natAbs := hs
      _ = 1 * max 1 s.natAbs := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hD1
  apply Finset.sup_le
  intro i hi
  have hi' : i < 4 := Finset.mem_range.mp hi
  interval_cases i <;> norm_num [affineCubic_coeff, Int.natAbs_mul]
  · exact hles
  · exact hD1.trans hleD
  · rw [mul_comm s.natAbs D.natAbs]
    exact Nat.mul_le_mul_left D.natAbs hs
  · exact hleD

theorem nat_radical_mul_le {u v : ℕ} : radical (u * v) ≤ radical u * radical v :=
  Nat.le_of_dvd (by positivity [Nat.radical_pos u, Nat.radical_pos v]) radical_mul_dvd

theorem weighted_power_radical_le {b z k : ℕ} (hb : b ≠ 0) (hz : z ≠ 0) (hk : k ≠ 0) :
    radical (b * z ^ k) ≤ b * z := by
  calc
    radical (b * z ^ k) ≤ radical b * radical (z ^ k) := nat_radical_mul_le
    _ = radical b * radical z := by rw [radical_pow z hk]
    _ ≤ b * z := Nat.mul_le_mul (Nat.radical_le_self_iff.mpr hb)
      (Nat.radical_le_self_iff.mpr hz)

theorem radical_eval_affineCubic_le {D s x v w : ℤ}
    (hx : 0 < x) (hshift : v = w + s) (hpell : x ^ 2 - D * v ^ 2 = 1) :
    radical ((affineCubic D s).eval v).natAbs ≤ x.natAbs * radical w.natAbs := by
  have hp : D * v ^ 2 + 1 = x ^ 2 := by linarith only [hpell]
  have heval : (affineCubic D s).eval v = w * x ^ 2 := by
    have hs : v - s = w := by omega
    simp [affineCubic, hp, hs]
  rw [heval, Int.natAbs_mul, Int.natAbs_pow]
  calc
    radical (w.natAbs * x.natAbs ^ 2) ≤ radical w.natAbs * radical (x.natAbs ^ 2) :=
      nat_radical_mul_le
    _ = radical x.natAbs * radical w.natAbs := by rw [radical_pow _ (by decide : 2 ≠ 0), mul_comm]
    _ ≤ x.natAbs * radical w.natAbs :=
      Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hx.ne'))

/-- The first moving-form application with its two arithmetic inputs.
The form and its primitive coordinates are verified within the proof. -/
theorem radical_quartic_evaluate {η C B θ : ℝ} (hC : 0 ≤ C)
    (hEstimate : RadicalQuarticEstimate η C) {D s x v w : ℤ}
    (hD : 0 < D) (hx : 0 < x) (hv : 0 < v) (hw : 0 < w)
    (hshift : v = w + s) (hpell : x ^ 2 - D * v ^ 2 = 1) (hB : 0 < B)
    (hRad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    (2 - η) * log (v : ℝ) ≤
      log (x : ℝ) + log B + θ * log (w : ℝ) +
        C * (1 + log (D : ℝ) + log ((max 1 s.natAbs : ℕ) : ℝ)) := by
  let f := affineCubic D s
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hmax : (0 : ℝ) < (max 1 s.natAbs : ℕ) := by positivity
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    simpa [f, affineCubic] using affineCubic_separable (s := (s : ℚ))
      (by exact_mod_cast hD : (0 : ℚ) < (D : ℚ))
  have hcoef : (f.coeff 1).natAbs = 1 := by norm_num [f, affineCubic_coeff]
  have hp : D * v ^ 2 + 1 = x ^ 2 := by linarith only [hpell]
  have heval : f.eval v = w * x ^ 2 := by
    have hs : v - s = w := by omega
    simp [f, affineCubic, hp, hs]
  have h := hEstimate f v (affineCubic_degree hD.ne') hsep hcoef hv (by rw [heval]; positivity)
  have hDcast : (D.natAbs : ℝ) = (D : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hD.le]
  have hxcast : (x.natAbs : ℝ) = (x : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hx.le]
  have hHeight : (coefficientHeight f : ℝ) ≤ (D : ℝ) * (max 1 s.natAbs : ℕ) := by
    rw [← hDcast, ← Nat.cast_mul]
    exact_mod_cast affineCubic_height_le (s := s) hD
  have hHeight0 : 0 < coefficientHeight f := by
    have h := Finset.le_sup (f := fun i => (f.coeff i).natAbs)
      (show 1 ∈ Finset.range 4 by decide)
    rw [hcoef] at h
    exact h
  have hlogHeight := log_le_log (by exact_mod_cast hHeight0) hHeight
  rw [log_mul hD0.ne' hmax.ne'] at hlogHeight
  have hRadVal : ((radical (f.eval v).natAbs : ℕ) : ℝ) ≤
      (x : ℝ) * ((radical w.natAbs : ℕ) : ℝ) := by
    rw [← hxcast, ← Nat.cast_mul]
    exact_mod_cast radical_eval_affineCubic_le hx hshift hpell
  have hlogRad := log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    (hRadVal.trans (mul_le_mul_of_nonneg_left hRad hx0.le))
  rw [log_mul hx0.ne' (mul_ne_zero hB.ne' (Real.rpow_pos_of_pos hw0 θ).ne'),
    log_mul hB.ne' (Real.rpow_pos_of_pos hw0 θ).ne', log_rpow hw0] at hlogRad
  have herror := mul_le_mul_of_nonneg_left (show 1 + log (coefficientHeight f : ℝ) ≤
      1 + log (D : ℝ) + log ((max 1 s.natAbs : ℕ) : ℝ) by
    linarith only [hlogHeight]) hC
  linarith only [h, hlogRad, herror]

/-- Equation (3) of the manuscript, with the constants in the log bound displayed. -/
theorem radical_quartic_log_bound {η C B θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hEstimate : RadicalQuarticEstimate η C) {D s x v w y q : ℤ}
    (hD : 0 < D) (hDy : D ≤ y ^ 2 + q) (hq : 1 ≤ q) (hy : 1 ≤ y)
    (hx : 0 < x) (hv : 0 < v) (hw : 0 < w)
    (hshift : v = w + s) (hpell : x ^ 2 - D * v ^ 2 = 1) (hB : 1 ≤ B)
    (hRad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    let M : ℝ := 2 + (q : ℝ) + (s.natAbs : ℝ) + B
    (1 - θ - η) * log (v : ℝ) ≤
      (1 + 2 * C) * log (2 * (y : ℝ)) + (2 + θ + C * (3 + 1 / log 2)) * log M := by
  intro M
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDy' : (D : ℝ) ≤ (y : ℝ) ^ 2 + (q : ℝ) := by exact_mod_cast hDy
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hv0 : (0 : ℝ) < v := by linarith only [hv1]
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hB0 : 0 < B := by linarith only [hB]
  have hs0 : 0 ≤ (s.natAbs : ℝ) := by positivity
  have hM2 : 2 ≤ M := by dsimp [M]; linarith only [hq1, hB, hs0]
  have hM0 : 0 < M := by linarith only [hM2]
  have hB_M : B ≤ M := by dsimp [M]; linarith only [hq1, hs0]
  have hs_M : (max 1 s.natAbs : ℕ) ≤ M := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hM2]) (by dsimp [M]; linarith only [hq1, hB])
  have hW_M : (w : ℝ) ≤ M * (v : ℝ) := by
    have hminus : -(s : ℝ) ≤ (s.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact neg_le_abs _
    have hshift' : (v : ℝ) = (w : ℝ) + (s : ℝ) := by exact_mod_cast hshift
    have hM_s : 1 + (s.natAbs : ℝ) ≤ M := by dsimp [M]; linarith only [hq1, hB]
    calc
      (w : ℝ) ≤ (v : ℝ) + (s.natAbs : ℝ) := by linarith only [hshift', hminus]
      _ ≤ (1 + (s.natAbs : ℝ)) * (v : ℝ) := by
        nlinarith only [mul_nonneg hs0 (show 0 ≤ (v : ℝ) - 1 by linarith only [hv1])]
      _ ≤ M * (v : ℝ) := mul_le_mul_of_nonneg_right hM_s hv0.le
  let Y : ℝ := (y : ℝ) + (q : ℝ) + 1
  have hY0 : 0 < Y := by dsimp [Y]; linarith only [hy1, hq1]
  have hY_le : Y ≤ (2 * (y : ℝ)) * M := by
    have hqM : (q : ℝ) + 1 ≤ M := by dsimp [M]; linarith only [hB, hs0]
    have hY' : Y ≤ (y : ℝ) + M := by dsimp [Y]; linarith only [hqM]
    have hproduct := mul_nonneg (show 0 ≤ (y : ℝ) - 1 by linarith only [hy1])
      (show 0 ≤ M - 1 by linarith only [hM2])
    calc
      Y ≤ (y : ℝ) + M := hY'
      _ ≤ (2 * (y : ℝ)) * M := by nlinarith only [hy1, hM2, hproduct]
  have hYsq : (D : ℝ) + 1 ≤ Y ^ 2 := by
    dsimp [Y]
    have hproduct := mul_nonneg (show 0 ≤ (y : ℝ) by linarith only [hy1])
      (show 0 ≤ (q : ℝ) by linarith only [hq1])
    nlinarith only [hDy', hq1, hy1, sq_nonneg (q : ℝ), hproduct]
  have hpell' : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
  have hxY : (x : ℝ) ≤ Y * (v : ℝ) := by
    apply le_of_sq_le_sq _ (mul_nonneg hY0.le hv0.le)
    have hv_sq : 1 ≤ (v : ℝ) ^ 2 := by nlinarith only [hv1, sq_nonneg ((v : ℝ) - 1)]
    have h := mul_le_mul_of_nonneg_right hYsq (sq_nonneg (v : ℝ))
    nlinarith only [hpell', h, hv_sq]
  have hy0 : (0 : ℝ) < 2 * (y : ℝ) := by linarith only [hy1]
  have hlogY := log_le_log hY0 hY_le
  rw [log_mul hy0.ne' hM0.ne'] at hlogY
  have hlogD := log_le_log hD0 (show (D : ℝ) ≤ Y ^ 2 by linarith only [hYsq])
  rw [log_pow] at hlogD
  have hlogx := log_le_log hx0 hxY
  rw [log_mul hY0.ne' hv0.ne'] at hlogx
  have hlogw := log_le_log hw0 hW_M
  rw [log_mul hM0.ne' hv0.ne'] at hlogw
  have hlogwθ := mul_le_mul_of_nonneg_left hlogw hθ
  have hlogB := log_le_log hB0 hB_M
  have hlogS := log_le_log (by positivity : 0 < ((max 1 s.natAbs : ℕ) : ℝ)) hs_M
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hone : 1 ≤ (1 / log 2) * log M := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog2).mpr (log_le_log (by norm_num) hM2)
  have herror := mul_le_mul_of_nonneg_left (show 1 + log (D : ℝ) +
      log ((max 1 s.natAbs : ℕ) : ℝ) ≤
      2 * log (2 * (y : ℝ)) + (3 + 1 / log 2) * log M by
    push_cast at hlogD
    linarith only [hlogD, hlogY, hlogS, hone]) hC
  have h := radical_quartic_evaluate hC hEstimate hD hx hv hw hshift hpell hB0 hRad
  linarith only [h, herror, hlogx, hlogY, hlogwθ, hlogB]

end HaiWalsh
