import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-! The two-adic size of the terms beyond the linear term in the logarithm. -/

namespace HaiWalsh

local instance primeTwoLog : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem log_denominator_norm_lower (n : ℕ) (hn : 0 < n) :
    (1/2 : ℝ)^(n-1) ≤ ‖(n : ℚ_[2])‖ := by
  by_contra! h
  have hcast (k : ℕ) : ((2 : ℕ) : ℝ)^(-(k : ℤ)) = (1/2 : ℝ)^k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    norm_num
  have hpow : ‖((n : ℤ) : ℚ_[2])‖ ≤ ((2 : ℕ) : ℝ)^(-(n : ℤ)) := by
    have H := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (p := 2)
      ((n : ℤ) : ℚ_[2]) (-(n : ℤ)+1)).mp
    rw [show -(n : ℤ)+1-1 = -(n : ℤ) by omega] at H
    apply H
    rw [show -(n : ℤ)+1 = -((n-1 : ℕ) : ℤ) by omega, hcast, Int.cast_natCast]
    exact h
  have hd := (Padic.norm_int_le_pow_iff_dvd (p := 2) (n : ℤ) n).mp hpow
  have hd' : 2^n ∣ n := by exact_mod_cast hd
  exact n.lt_two_pow_self.not_ge (Nat.le_of_dvd hn hd')

private theorem log_argument_norm_le_quarter {x : ℤ_[2]} (hx : (4 : ℤ_[2]) ∣ x) :
    ‖(x : ℚ_[2])‖ ≤ 1/4 := by
  have htwo : ‖(2 : ℚ_[2])‖ = 1/2 := by
    simpa using Padic.norm_p_pow (p := 2) 1
  obtain ⟨u, rfl⟩ := hx
  have hu : ‖(u : ℚ_[2])‖ ≤ 1 := u.2
  rw [PadicInt.coe_mul, show ((4 : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2])^2 by
    rw [show (4 : ℤ_[2]) = ((4 : ℕ) : ℤ_[2]) from rfl, PadicInt.coe_natCast]
    norm_num,
    norm_mul, norm_pow, htwo]
  linarith

private theorem log_tail_term_norm_le {x : ℤ_[2]} (hx : (4 : ℤ_[2]) ∣ x) (n : ℕ) :
    ‖(-1 : ℚ_[2])^(n+1) * (x : ℚ_[2])^(n+2) / ((n+2 : ℕ) : ℚ_[2])‖ ≤
      ‖2*(x : ℚ_[2])‖ := by
  have htwo : ‖(2 : ℚ_[2])‖ = 1/2 := by
    simpa using Padic.norm_p_pow (p := 2) 1
  have hxnorm := log_argument_norm_le_quarter hx
  have hpow : ‖(x : ℚ_[2])‖^(n+1) ≤ (1/2 : ℝ)^(n+2) := calc
    _ ≤ (1/4 : ℝ)^(n+1) := pow_le_pow_left₀ (norm_nonneg _) hxnorm _
    _ = (1/2 : ℝ)^(2*(n+1)) := by rw [pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hden := log_denominator_norm_lower (n+2) (by omega)
  have hdenpos : 0 < ‖((n+2 : ℕ) : ℚ_[2])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast (show n+2 ≠ 0 by omega))
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, htwo]
  apply (div_le_iff₀ hdenpos).mpr
  rw [show n+2 = (n+1)+1 by omega, pow_succ]
  calc
    _ ≤ (1/2 : ℝ)^(n+2) * ‖(x : ℚ_[2])‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 1/2 * ‖(x : ℚ_[2])‖ * (1/2 : ℝ)^(n+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The sum of the terms beyond the linear term in the logarithm of
`1+x` is a multiple of `2*x` in the two-adic integers when `4 ∣ x`. -/
theorem two_adic_log_tail_multiple {x : ℤ_[2]} (hx : (4 : ℤ_[2]) ∣ x) {y : ℚ_[2]}
    (hy : HasSum
      (fun n : ℕ => (-1 : ℚ_[2])^(n+1)*(x : ℚ_[2])^(n+2)/((n+2 : ℕ) : ℚ_[2])) y) :
    ∃ w : ℤ_[2], y = 2*(x : ℚ_[2])*(w : ℚ_[2]) := by
  let f (n : ℕ) := (-1 : ℚ_[2])^(n+1)*(x : ℚ_[2])^(n+2)/((n+2 : ℕ) : ℚ_[2])
  let B := ‖2*(x : ℚ_[2])‖
  have hclosed : IsClosed {z : ℚ_[2] | ‖z‖ ≤ B} :=
    isClosed_le continuous_norm continuous_const
  have hsum (S : Finset ℕ) : ‖∑ n ∈ S, f n‖ ≤ B := by
    induction S using Finset.induction_on with
    | empty => simp [B]
    | insert n S hn ih =>
      rw [Finset.sum_insert hn]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (log_tail_term_norm_le hx n) ih)
  have hyB : ‖y‖ ≤ B :=
    hclosed.mem_of_tendsto hy (Filter.Eventually.of_forall hsum)
  by_cases hx0 : (x : ℚ_[2]) = 0
  · have hy0 : y = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa [B, hx0] using hyB) (norm_nonneg _)
    exact ⟨0, by simp [hx0, hy0]⟩
  have h2x : 2*(x : ℚ_[2]) ≠ 0 := mul_ne_zero (by norm_num) hx0
  let w : ℤ_[2] := ⟨y/(2*(x : ℚ_[2])), by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr h2x)).mpr hyB⟩
  refine ⟨w, ?_⟩
  change y = 2*(x : ℚ_[2])*(y/(2*(x : ℚ_[2])))
  field_simp

/-- The series beyond the linear term converges for multiples of four. -/
theorem two_adic_log_tail_summable {x : ℤ_[2]} (hx : (4 : ℤ_[2]) ∣ x) :
    Summable (fun n : ℕ =>
      (-1 : ℚ_[2])^(n+1)*(x : ℚ_[2])^(n+2)/((n+2 : ℕ) : ℚ_[2])) := by
  have H := (summable_geometric_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_right ((1/2 : ℝ)^3)
  simp_rw [← pow_add] at H
  refine H.of_norm_bounded fun n => ?_
  have hden := log_denominator_norm_lower (n+2) (by omega)
  have hdenpos : 0 < ‖((n+2 : ℕ) : ℚ_[2])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast (show n+2 ≠ 0 by omega))
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply (div_le_iff₀ hdenpos).mpr
  calc
    _ ≤ (1/4 : ℝ)^(n+2) :=
      pow_le_pow_left₀ (norm_nonneg _) (log_argument_norm_le_quarter hx) _
    _ = (1/2 : ℝ)^(n+3) * (1/2 : ℝ)^(n+1) := by
      rw [← pow_add, show n+3+(n+1) = 2*(n+2) by omega, pow_mul]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The logarithm of `1+x` on the disk where `4 ∣ x`. -/
noncomputable def twoAdicLogAtOne (x : ℤ_[2]) : ℚ_[2] :=
  (x : ℚ_[2]) + ∑' n : ℕ, (-1 : ℚ_[2])^(n+1)*(x : ℚ_[2])^(n+2)/((n+2 : ℕ) : ℚ_[2])

theorem two_adic_log_at_one_linear_term {x : ℤ_[2]} (hx : (4 : ℤ_[2]) ∣ x) :
    ∃ w : ℤ_[2], twoAdicLogAtOne x = (x : ℚ_[2]) + 2*(x : ℚ_[2])*(w : ℚ_[2]) := by
  obtain ⟨w, hw⟩ := two_adic_log_tail_multiple hx (two_adic_log_tail_summable hx).hasSum
  exact ⟨w, congrArg ((x : ℚ_[2]) + ·) hw⟩

/-- The linear approximation gives an integral logarithm and a
divisibility statement entirely in the ring of two-adic integers. -/
theorem two_adic_log_at_one_integral_linear_term {x : ℤ_[2]} (hx : (4 : ℤ_[2]) ∣ x) :
    ∃ d : ℤ_[2], (d : ℚ_[2]) = twoAdicLogAtOne x ∧ 2*x ∣ d-x := by
  obtain ⟨w, hw⟩ := two_adic_log_at_one_linear_term hx
  refine ⟨x+2*x*w, ?_, w, by ring⟩
  rw [hw, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_mul]
  have htwo : ((2 : ℤ_[2]) : ℚ_[2]) = 2 :=
    PadicInt.coe_natCast (p := 2) 2
  rw [htwo]

end HaiWalsh
