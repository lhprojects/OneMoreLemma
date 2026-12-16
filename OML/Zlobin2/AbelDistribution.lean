import OML.Zlobin2.AbelCutoff
import OML.Zlobin2.FiniteDistribution

namespace Zlobin2

/-- In the interior, sign summation selects even indices and squares the Abel
parameter. This identity includes compositions with first exponent one. -/
theorem outerPowerSeries_distribution (ps : List ℕ) {t : ℝ} (ht : ‖t‖ < 1) :
    (2 : ℝ) ^ ps.sum * ((signedChoices ps).map (outerPowerSeries t)).sum =
      outerPowerSeries (t ^ 2) (ps.map (·, false)) := by
  have ht₂ : ‖t ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg t, mul_nonneg (norm_nonneg t) (sub_nonneg.mpr ht.le)]
  let S n := outerCutoff n (ps.map (·, false))
  let c : ℝ := (2 : ℝ)⁻¹ ^ ps.sum
  let a n := S n * (t ^ 2) ^ n
  let f n := c * S (n / 2) * t ^ n
  have ha : Summable a := summable_cutoff_mul_geom _ _ ht₂
  have he (n : ℕ) : f (2 * n) = c * a n := by
    simp [f, a, pow_mul]
    ring
  have ho (n : ℕ) : f (2 * n + 1) = (c * t) * a n := by
    simp [f, a, Nat.mul_add_div (by decide : 0 < 2), pow_succ, pow_mul]
    ring
  have hfe : Summable (fun n => f (2 * n)) := by simpa only [he] using ha.mul_left c
  have hfo : Summable (fun n => f (2 * n + 1)) := by simpa only [ho] using ha.mul_left (c * t)
  have hsum : ∑' n, f n = (c + c * t) * ∑' n, a n := by
    rw [← tsum_even_add_odd hfe hfo]
    simp_rw [he, ho, tsum_mul_left]
    ring
  rw [sum_outerPowerSeries_eq_abel _ _ ht, outerPowerSeries_eq_abel _ _ ht₂]
  change (2 : ℝ) ^ ps.sum * ((1 - t) * ∑' n, signedCutoffSum n ps * t ^ n) =
    (1 - t ^ 2) * ∑' n, (t ^ 2) ^ n * S n
  simp_rw [signedCutoffSum_eq]
  change (2 : ℝ) ^ ps.sum * ((1 - t) * ∑' n, f n) =
    (1 - t ^ 2) * ∑' n, (t ^ 2) ^ n * S n
  have hc : (2 : ℝ) ^ ps.sum * c = 1 := by
    dsimp [c]
    rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  rw [hsum, show (∑' n, (t ^ 2) ^ n * S n) = ∑' n, a n from
    tsum_congr fun n => mul_comm _ _]
  calc
    _ = ((2 : ℝ) ^ ps.sum * c) * ((1 - t ^ 2) * ∑' n, a n) := by ring
    _ = _ := by rw [hc, one_mul]

end Zlobin2
