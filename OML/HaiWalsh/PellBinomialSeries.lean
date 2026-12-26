import Mathlib.Analysis.Analytic.Binomial

/-! Real binomial sums and coefficient recurrences used by the Pell comparisons. -/

namespace HaiWalsh

open Polynomial

/-- The recurrence for generalized binomial coefficients in a characteristic-zero field. -/
theorem choose_succ_eq_mul_div {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    Ring.choose a (n+1)=((a-(n : K))/((n : K)+1))*Ring.choose a n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul (n := n),descPochhammer_succ_right,
    smeval_mul,smeval_sub,smeval_X,smeval_natCast,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  simp only [smul_eq_mul]
  have h₁ : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : (n : K)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  simp only [pow_zero,pow_one,nsmul_one]
  field_simp

/-- Mathlib's real binomial expansion in the normalized scalar form. -/
theorem hasSum_real_choose_mul_pow {a x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.choose a n*x^n) ((1+x)^a) := by
  have H := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)
  have hBall : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball,edist_eq_enorm_sub,sub_zero]
    rw [enorm_eq_nnnorm]
    have hn : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
    exact_mod_cast hn
  simpa only [sub_zero,binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
    using H.hasSum_sub hBall

/-- Any multiple of a rational denominator clears that rational in the real field. -/
theorem rational_cleared_integral (q : ℚ) (D : ℕ) (H : q.den ∣ D) :
    ∃ n : ℤ, (n : ℝ)=(D : ℝ)*(q : ℝ) := by
  obtain ⟨k,hk⟩ := H
  refine ⟨k*q.num,?_⟩
  have hq : (q : ℝ) = (q.num : ℝ)/q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hk,hq]
  push_cast
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  field_simp

end HaiWalsh
