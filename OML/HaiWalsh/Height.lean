import OML.HaiWalsh.Pell
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Radical.NatInt

/-! Specialization of the height inequality and the numerical Pell index bound. -/

open Real UniqueFactorizationMonoid

namespace HaiWalsh

/-- The degree-four moving-form estimate at the primitive point `[z²+s:1]`. -/
def MovingFormEstimate (C : ℝ) : Prop :=
  ∀ x y z s : ℤ, IsSolution x y z s →
    (7 / 4 : ℝ) * log ((z ^ 2 + s : ℤ) : ℝ) ≤
      log ((radical (x * z).natAbs : ℕ) : ℝ) + C * (1 + log ((y : ℝ) ^ 2 + 1))

theorem index_bound {C : ℝ} (hC : 0 ≤ C) (hmove : MovingFormEstimate C)
    {x y z s : ℤ} (h : IsSolution x y z s) {n : ℕ} (hn : 0 < n)
    (hv : z ^ 2 + s = V y n) :
    2 * (n : ℝ) - 1 ≤ 6 + 4 * C * (2 + 1 / log 2) := by
  have hheight := hmove x y z s h
  obtain ⟨hx, hy, hz, hs, he⟩ := h
  have hv0 : (0 : ℤ) < z ^ 2 + s := by
    rw [hv]
    exact lt_of_lt_of_le (by positivity) (V_growth hy.le hn)
  let a : ℝ := x
  let b : ℝ := y
  let c : ℝ := z
  let v : ℝ := ((z ^ 2 + s : ℤ) : ℝ)
  have ha : 0 < a := by
    change (0 : ℝ) < (x : ℝ)
    exact_mod_cast (show 0 < x by omega)
  have hb : 1 ≤ b := by
    change (1 : ℝ) ≤ (y : ℝ)
    exact_mod_cast (show 1 ≤ y by omega)
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hc : 0 < c := by
    change (0 : ℝ) < (z : ℝ)
    exact_mod_cast hz
  have hv1 : 1 ≤ v := by
    change (1 : ℝ) ≤ ((z ^ 2 + s : ℤ) : ℝ)
    exact_mod_cast (show 1 ≤ z ^ 2 + s by omega)
  have hvpos : 0 < v := zero_lt_one.trans_le hv1
  have he' : a ^ 2 - 1 = (b ^ 2 + 1) * v ^ 2 := by
    dsimp [a, b, v]
    exact_mod_cast he
  have hrad : log ((radical (x * z).natAbs : ℕ) : ℝ) ≤ log a + log c := by
    have hpos : 0 < (x * z).natAbs := Int.natAbs_pos.mpr (by positivity)
    have hle : ((radical (x * z).natAbs : ℕ) : ℝ) ≤ a * c := by
      have hr : radical (x * z).natAbs ≤ (x * z).natAbs := Nat.le_of_dvd hpos radical_dvd_self
      have hcast : ((x * z).natAbs : ℝ) = a * c := by
        have hcast' := Int.natAbs_of_nonneg (show 0 ≤ x * z by positivity)
        dsimp [a, c]
        rw [← Int.cast_natCast, hcast', Int.cast_mul]
      rw [← hcast]
      exact Nat.cast_le.mpr hr
    rw [← log_mul ha.ne' hc.ne']
    exact log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _)) hle
  have hloga : log a ≤ log (2 * b) + log v := by
    have hvsq : 1 ≤ v ^ 2 := by nlinarith
    have hbsq : 1 ≤ b ^ 2 := by nlinarith
    have hsq : a ^ 2 ≤ ((2 * b) * v) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 3 * b ^ 2 - 2 by linarith)
        (show 0 ≤ v ^ 2 by positivity)]
    rw [← log_mul (by positivity : 2 * b ≠ 0) hvpos.ne']
    exact log_le_log ha (le_of_sq_le_sq hsq (by positivity))
  have hlogc : 2 * log c ≤ log (2 * b) + log v := by
    have hcident : v = c ^ 2 + (s : ℝ) := by simp [v, c]
    have hsle : (s : ℝ) ≥ -1 := by rcases hs with rfl | rfl <;> norm_num
    have hcv : c ^ 2 ≤ 2 * v := by
      linarith only [hcident, hv1, hsle]
    have hm : 2 * v ≤ (2 * b) * v := by gcongr; linarith
    have hl := log_le_log (sq_pos_of_pos hc) (hcv.trans hm)
    rw [log_mul (by positivity : 2 * b ≠ 0) hvpos.ne', log_pow] at hl
    simpa using hl
  have hlogD : log (b ^ 2 + 1) ≤ 2 * log (2 * b) := by
    have hm : b ^ 2 + 1 ≤ (2 * b) ^ 2 := by nlinarith
    have hl := log_le_log (by positivity) hm
    rw [log_pow] at hl
    simpa using hl
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogb : log 2 ≤ log (2 * b) := log_le_log (by norm_num) (by linarith)
  have hone : 1 ≤ (1 / log 2) * log (2 * b) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog2).mpr hlogb
  have hheight' : (7 / 4 : ℝ) * log v ≤
      log ((radical (x * z).natAbs : ℕ) : ℝ) + C * (1 + log (b ^ 2 + 1)) := by
    simpa [b, v] using hheight
  have herror : C * (1 + log (b ^ 2 + 1)) ≤
      C * ((2 + 1 / log 2) * log (2 * b)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    rw [add_mul]
    linarith only [hlogD, hone]
  have hu : log v ≤ (6 + 4 * C * (2 + 1 / log 2)) * log (2 * b) := by
    rw [add_mul, mul_assoc (4 * C), mul_assoc 4 C]
    linarith only [hheight', hrad, hloga, hlogc, herror]
  have hgrowth : (2 * b) ^ (2 * n - 1) ≤ v := by
    have hi := V_growth hy.le hn
    rw [← hv] at hi
    dsimp [b, v]
    exact_mod_cast hi
  have hl := log_le_log (by positivity : 0 < (2 * b) ^ (2 * n - 1)) hgrowth
  rw [log_pow] at hl
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * n by omega)]
    push_cast
    ring
  rw [hcast] at hl
  exact le_of_mul_le_mul_right (hl.trans hu) (hlog2.trans_le hlogb)

end HaiWalsh
