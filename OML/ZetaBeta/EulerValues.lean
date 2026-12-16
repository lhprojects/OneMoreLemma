module

public import OML.ZetaBeta.Values
import OML.ZetaBeta.GaussianSeries
import OML.ZetaBeta.Specialization
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import OAI.NumberTheory.Transcendence.Shared.TatePi

/-! # The complementary parity of the two L-functions -/

@[expose] public noncomputable section

open Complex HurwitzZeta
open OAI.NumberTheory.Transcendence

namespace ZetaBeta

private theorem expZeta_eq_polylog {n : ℕ} (hn : 2 ≤ n) {x : ℝ} {z : ℂ}
    (hexp : exp (2 * (Real.pi : ℂ) * I * x) = z) :
    expZeta x n = polylog n z := by
  have hre : 1 < (n : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < n from hn)
  rw [← (hasSum_expZeta_of_one_lt_re x hre).tsum_eq, polylog]
  refine tsum_congr fun k => ?_
  rw [mul_comm _ (k : ℂ), Complex.exp_nat_mul, hexp, Complex.cpow_natCast]

theorem beta_eq_sinZeta {n : ℕ} (hn : 2 ≤ n) :
    (beta n : ℂ) = sinZeta ((1 / 4 : ℝ) : UnitAddCircle) n := by
  have hp : exp (2 * (Real.pi : ℂ) * I * ((1 / 4 : ℝ) : ℂ)) = I := by
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have hm : exp (2 * (Real.pi : ℂ) * I * ((-(1 / 4) : ℝ) : ℂ)) = -I := by
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hp]
    exact Complex.inv_I
  rw [sinZeta_eq, ← QuotientAddGroup.mk_neg, expZeta_eq_polylog hn hp, expZeta_eq_polylog hn hm,
    polylog_sub hn, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) I_ne_zero)]

/-- The rational coefficient Bₙ(x)/(2 n!) in the Fourier evaluations. -/
def bernoulliFactor (n : ℕ) (x : ℚ) : ℚ :=
  (Polynomial.bernoulli n).eval x / (2 * (Nat.factorial n : ℚ))

private theorem fourier_coefficient (k n : ℕ) (x : ℝ) (a : ℚ)
    (ha : (x : ℂ) = algebraMap ℚ ℂ a) :
    (-1 : ℂ)^(k + 1) * (2 * (Real.pi : ℂ))^n / 2 / Nat.factorial n *
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (x : ℂ) =
    -(bernoulliFactor n a : ℂ) * ((2 * (Real.pi : ℂ))^n * (-1)^k) := by
  rw [Polynomial.eval_map, ha, Polynomial.eval₂_at_apply, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast, bernoulliFactor, ← div_div]
  push_cast
  ring

private theorem tate_even (k : ℕ) :
    tatePeriod^(2*k) = (2 * (Real.pi : ℂ))^(2*k) * (-1)^k := by
  rw [tatePeriod, mul_pow, pow_mul I, I_sq]

private theorem tate_odd (k : ℕ) :
    tatePeriod^(2*k + 1) = (2 * (Real.pi : ℂ))^(2*k + 1) * (-1)^k * I := by
  rw [pow_succ, tate_even, pow_succ, tatePeriod]
  ring

/-- The cosine series at zero gives the even zeta term in (2.5). -/
theorem zeta_even_tate (k : ℕ) (hk : k ≠ 0) :
    (zetaReal (2*k) : ℂ) = -(bernoulliFactor (2*k) 0 : ℂ) * tatePeriod^(2*k) := by
  rw [← zeta_series (by omega), Nat.cast_mul, Nat.cast_two, ← cosZeta_zero,
    ← QuotientAddGroup.mk_zero, cosZeta_two_mul_nat hk (Set.left_mem_Icc.mpr zero_le_one),
    tate_even]
  exact fourier_coefficient k (2*k) 0 0 (by norm_num)

/-- The sine series at one quarter gives the odd beta term in (2.5). -/
theorem beta_odd_tate (k : ℕ) (hk : k ≠ 0) :
    I * (beta (2*k + 1) : ℂ) =
      -(bernoulliFactor (2*k + 1) (1/4) : ℂ) * tatePeriod^(2*k + 1) := by
  rw [beta_eq_sinZeta (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
    sinZeta_two_mul_nat_add_one hk (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num),
    fourier_coefficient k (2*k + 1) (1/4) (1/4) (by norm_num), tate_odd]
  ring

theorem zeta_even (k : ℕ) (hk : k ≠ 0) :
    ∃ c : ℚ, (zetaReal (2*k) : ℂ) = c * (Real.pi : ℂ)^(2*k) := by
  refine ⟨-bernoulliFactor (2*k) 0 * 2^(2*k) * (-1)^k, ?_⟩
  rw [zeta_even_tate k hk, tate_even, mul_pow]
  push_cast
  ring

theorem beta_odd (k : ℕ) (hk : k ≠ 0) :
    ∃ c : ℚ, (beta (2*k + 1) : ℂ) = c * (Real.pi : ℂ)^(2*k + 1) := by
  refine ⟨-bernoulliFactor (2*k + 1) (1/4) * 2^(2*k + 1) * (-1)^k, ?_⟩
  apply mul_left_cancel₀ I_ne_zero
  rw [beta_odd_tate k hk, tate_odd, mul_pow]
  push_cast
  ring

end ZetaBeta
