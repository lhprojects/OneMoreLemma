import OML.HaiWalsh.Pell
import OML.HaiWalsh.PellPowerGap
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The integer-gap inference in the common-prime argument. -/

namespace HaiWalsh

/-- The arithmetic of the large-parameter contradiction. Here `N` is the
integer obtained by clearing the denominator `H` of the truncated trace. -/
theorem odd_plus_degree_gap_of_approximation {Q N : ℤ} {H : ℕ} {R c t : ℝ}
    (hH : 0 < H) (hHmax : H ≤ 243) (ht : 0 < t) (htmax : t < 1/160)
    (hcmin : (14 : ℝ)/729 ≤ |c|) (hcmax : (H : ℝ) * |c| ≤ 14/3)
    (hN : (N : ℝ) = (H : ℝ)*R)
    (herr : |(Q : ℝ)-R-c*t| < 3*t^2) : False := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hHRmax : (H : ℝ) ≤ 243 := by exact_mod_cast hHmax
  have hc : 3*t < |c| := by linarith
  have hc' : 3*t^2 < |c| *t := by
    have := mul_lt_mul_of_pos_right hc ht
    linarith
  have hdiff : (Q : ℝ)-R ≠ 0 := by
    intro he
    rw [he, zero_sub, abs_neg, abs_mul, abs_of_pos ht] at herr
    linarith
  have htri := abs_sub_le ((Q : ℝ)-R) (c*t) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_pos ht] at htri
  have hu : |(Q : ℝ)-R| < |c| *t+3*t^2 := by linarith
  have hX : (H : ℝ) * |(Q : ℝ)-R| < (H : ℝ) * |c| *t+3*(H : ℝ)*t^2 := by
    nlinarith only [mul_lt_mul_of_pos_left hu hHR]
  have hCt : (H : ℝ) * |c| *t ≤ (14/3 : ℝ)*t :=
    mul_le_mul_of_nonneg_right hcmax ht.le
  have hHt : (H : ℝ)*t^2 ≤ 243*t^2 := mul_le_mul_of_nonneg_right hHRmax (sq_nonneg t)
  have ht2 : t^2 < (1/160 : ℝ)^2 := by nlinarith only [ht, htmax, mul_pos ht (sub_pos.mpr htmax)]
  have hUpper : (H : ℝ) * |(Q : ℝ)-R| < 1 := by linarith
  let j : ℤ := (H : ℤ)*Q-N
  have hj : (j : ℝ) = (H : ℝ)*((Q : ℝ)-R) := by
    dsimp [j]
    push_cast
    rw [hN]
    ring
  have hjAbs : |(j : ℝ)| = (H : ℝ) * |(Q : ℝ)-R| := by
    rw [hj, abs_mul, abs_of_pos hHR]
  have hj_lt : |j| < 1 := by exact_mod_cast (hjAbs.trans_lt hUpper)
  have hj_ne : j ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hj
    exact (mul_ne_zero hHR.ne' hdiff) hj.symm
  have hjBounds := abs_lt.mp hj_lt
  omega

/-- The small-parameter portion of the common-prime argument. -/
def OddPlusSmallDegreeExclusion : Prop :=
  ∀ {y Q s : ℤ} {m p : ℕ}, 1 ≤ y → y ≤ 79 → 1 ≤ Q → (s = -1 ∨ s = 1) →
    2 ≤ m → m ≤ 16 → p.Prime → p ∣ 2*m-1 → V y m ≠ Q^p+s

/-- The large-parameter outputs of the truncated binomial and trace argument.
The denominators and linear coefficients are subject to the bounds in the paper. -/
def OddPlusDegreeApproximation : Prop :=
  ∀ {y Q s : ℤ} {m p : ℕ}, 80 ≤ y → 1 ≤ Q → (s = -1 ∨ s = 1) →
    2 ≤ m → m ≤ 16 → p.Prime → p ∣ 2*m-1 → V y m = Q^p+s →
    ∃ (H : ℕ) (N : ℤ) (R c t : ℝ), 0 < H ∧ H ≤ 243 ∧ 0 < t ∧ t < 1/160 ∧
      (14 : ℝ)/729 ≤ |c| ∧ (H : ℝ) * |c| ≤ 14/3 ∧
      (N : ℝ) = (H : ℝ)*R ∧ |(Q : ℝ)-R-c*t| < 3*t^2

/-- Exclude a prime degree divisor at a prime-exponent solution. -/
theorem odd_plus_prime_not_dvd_degree (hsmall : OddPlusSmallDegreeExclusion)
    (hlarge : OddPlusDegreeApproximation) {y Q s : ℤ} {m p : ℕ}
    (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hs : s = -1 ∨ s = 1) (hm : 2 ≤ m) (hm' : m ≤ 16)
    (hp : p.Prime) (he : V y m = Q^p+s) : ¬ p ∣ 2*m-1 := by
  intro hd
  by_cases hy' : y ≤ 79
  · exact hsmall hy hy' hQ hs hm hm' hp hd he
  · obtain ⟨H, N, R, c, t, hH, hHmax, ht, htmax, hc, hcmax, hN, herr⟩ :=
      hlarge (by omega) hQ hs hm hm' hp hd he
    exact odd_plus_degree_gap_of_approximation hH hHmax ht htmax hc hcmax hN herr

/-- The statement of the manuscript's common-prime lemma for arbitrary
exponents, from the prime-exponent argument. -/
theorem odd_plus_coprime_degree (hsmall : OddPlusSmallDegreeExclusion)
    (hlarge : OddPlusDegreeApproximation) {y z s : ℤ} {m k : ℕ}
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : s = -1 ∨ s = 1) (hm : 2 ≤ m) (hm' : m ≤ 16)
    (he : V y m = z^k+s) : Nat.Coprime k (2*m-1) := by
  change k.gcd (2*m-1) = 1
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hdeg := hd.trans (Nat.gcd_dvd_right k (2*m-1))
  obtain ⟨q, hq⟩ := hd.trans (Nat.gcd_dvd_left k (2*m-1))
  rw [hq, Nat.mul_comm p q, pow_mul] at he
  exact odd_plus_prime_not_dvd_degree hsmall hlarge hy (one_le_pow₀ hz) hs hm hm' hp he hdeg

end HaiWalsh
