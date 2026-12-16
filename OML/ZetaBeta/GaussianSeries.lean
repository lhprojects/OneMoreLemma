module

public import OML.ZetaBeta.Values
import Mathlib.Analysis.PSeries

/-!
# Polylogarithms at the fourth roots of unity

Adding the two series selects the even terms. Taking the difference selects
the odd terms. The two projections isolate the desired real constants without
evaluating the complementary parity of either L-function.
-/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate

namespace ZetaBeta

theorem polylog_hasSum {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun k : ℕ => z^k / (k : ℂ)^n) (polylog n z) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_div, norm_pow, hz, one_pow, Complex.norm_natCast] using
    (Real.summable_one_div_nat_pow.mpr (show 1 < n from hn))

/-- The absolutely convergent series of Section 2, starting with the term at one. -/
theorem polylog_series {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    polylog n z = ∑' a : ℕ, z^(a+1) / (a+1 : ℂ)^n := by
  rw [polylog, (polylog_hasSum hn hz).summable.tsum_eq_zero_add]
  simp [zero_pow (show n ≠ 0 by omega)]

theorem polylog_conj {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    conj (polylog n z) = polylog n (conj z) := by
  apply (polylog_hasSum hn hz).star.unique
  simpa using polylog_hasSum hn (show ‖conj z‖ = 1 by simp [hz])

/-- The order-two distribution relation on the unit circle. -/
theorem polylog_distribution {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    polylog n z + polylog n (-z) = (2 / (2 : ℂ)^n) * polylog n (z^2) := by
  have hp := polylog_hasSum hn hz
  have hm := polylog_hasSum hn (show ‖-z‖ = 1 by simp [hz])
  have hs := polylog_hasSum hn (show ‖z^2‖ = 1 by simp [norm_pow, hz])
  apply (hp.add hm).unique
  rw [← add_zero ((2 / (2 : ℂ)^n) * _)]
  apply HasSum.even_add_odd
  · apply (hs.mul_left (2 / (2 : ℂ)^n)).congr_fun
    intro k
    simp only [pow_mul, neg_sq, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    rw [← add_div, ← two_mul, div_mul_div_comm]
  · have zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
    apply zero.congr_fun
    intro k
    simp [pow_succ, pow_mul, neg_div]

/-- The coefficient of ζ(n) in the sum of the conjugate polylogarithms. -/
def zetaFactor (n : ℕ) : ℂ := (2 / (2 : ℂ)^n) * (2 / (2 : ℂ)^n - 1)

/-- The rational coefficient aₙ = 2⁻ⁿ(1 - 2¹⁻ⁿ) of Section 2. -/
def zetaCoefficient (n : ℕ) : ℚ := 1 / 2^n * (1 - 2 / 2^n)

theorem zetaFactor_eq (n : ℕ) : zetaFactor n = -2 * (zetaCoefficient n : ℂ) := by
  unfold zetaFactor zetaCoefficient
  push_cast
  ring

theorem zetaFactor_ne_zero {n : ℕ} (hn : 2 ≤ n) : zetaFactor n ≠ 0 := by
  have hlt : (2 : ℕ) < 2^n := by
    simpa using (pow_lt_pow_right₀ (show (1 : ℕ) < 2 by decide) (show 1 < n from hn))
  have hne : (2 : ℂ) ≠ 2^n := by exact_mod_cast hlt.ne
  have hp : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_ne_zero (div_ne_zero (by norm_num) hp)
  exact sub_ne_zero.mpr (fun h => hne ((div_eq_one_iff_eq hp).mp h))

theorem polylog_add {n : ℕ} (hn : 2 ≤ n) :
    polylog n I + polylog n (-I) = zetaFactor n * (zetaReal n : ℂ) := by
  have hi := polylog_distribution hn norm_I
  have ho := polylog_distribution hn (norm_one (α := ℂ))
  have h1 : polylog n 1 = (zetaReal n : ℂ) := by
    rw [polylog_series hn (norm_one (α := ℂ)), zetaReal, Complex.ofReal_tsum]
    simp
  rw [I_sq] at hi
  rw [one_pow, h1] at ho
  rw [hi, show polylog n (-1) = _ from (eq_sub_of_add_eq' ho)]
  unfold zetaFactor
  ring

theorem polylog_sub {n : ℕ} (hn : 2 ≤ n) :
    polylog n I - polylog n (-I) = (2 * I) * (beta n : ℂ) := by
  have hp := polylog_hasSum hn norm_I
  have hm := polylog_hasSum hn (show ‖-I‖ = 1 by simp)
  have he : HasSum (fun k : ℕ => I^(2*k) / ((↑(2*k : ℕ) : ℂ)^n) -
      (-I)^(2*k) / ((↑(2*k : ℕ) : ℂ)^n)) 0 := by
    simp [pow_mul]
  let f := fun k : ℕ => I^k / (k : ℂ)^n - (-I)^k / (k : ℂ)^n
  have hs : Summable (fun k : ℕ => f (2*k + 1)) :=
    (hp.sub hm).summable.comp_injective (fun a b (h : 2*a + 1 = 2*b + 1) => by omega)
  have ho : HasSum (fun k : ℕ => f (2*k + 1)) ((2 * I) * (beta n : ℂ)) := by
    rw [beta, Complex.ofReal_tsum, ← tsum_mul_left]
    convert hs.hasSum using 1
    apply tsum_congr
    intro k
    dsimp [f]
    rw [pow_succ, pow_succ (-I), pow_mul, pow_mul, neg_sq, I_sq]
    push_cast
    ring
  simpa using (hp.sub hm).unique (he.even_add_odd (f := f) ho)

/-- The complex identity in weight n ≥ 2. -/
theorem polylog_I {n : ℕ} (hn : 2 ≤ n) :
    polylog n I = zetaFactor n / 2 * (zetaReal n : ℂ) + I * (beta n : ℂ) := by
  linear_combination (polylog_add hn) / 2 + (polylog_sub hn) / 2

/-- Lemma 2.1, equation (2.2), with the rational coefficient of the paper. -/
theorem polylog_decomposition {n : ℕ} (hn : 2 ≤ n) :
    polylog n I = -(zetaCoefficient n : ℂ) * zetaReal n + I * beta n := by
  rw [polylog_I hn, zetaFactor_eq]
  ring

/-- The plus component in odd weight and the minus component in even weight. -/
def projection (n : ℕ) : ℂ := polylog n I - (-1 : ℂ)^n * polylog n (-I)

end ZetaBeta
