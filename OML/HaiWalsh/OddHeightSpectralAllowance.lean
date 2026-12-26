import OML.HaiWalsh.OddHeightSpectralPlaceSums
import Mathlib.Data.Nat.Choose.Cast

/-! The two-root discriminant weight and the prime coefficient allowances in Appendix J. -/

namespace HaiWalsh

open Real Polynomial

/-- The factor charged to each prime exponent of the discriminant. -/
noncomputable def oddHeightDiscriminantWeight (d : ℕ) : ℝ :=
  (2*(d : ℝ)-13/6)/((d : ℝ)*((d : ℝ)-1))

theorem odd_height_discriminant_weight_from_pair_count {d : ℕ} (hd : 3 ≤ d) :
    (2*((d : ℝ)-2)/2+11/12)/(d.choose 2 : ℝ) = oddHeightDiscriminantWeight d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (d : ℝ) ≠ 0 := by linarith
  have hd₁ : (d : ℝ)-1 ≠ 0 := by linarith
  rw [Nat.cast_choose_two, oddHeightDiscriminantWeight]
  field_simp [hD, hd₁]
  ring

/-- The coefficient allowance at a rational prime before summing over primes. -/
noncomputable def oddHeightCoefficientPrimeAllowance (m p : ℕ) (w : ℤ) (ℓ : ℕ) : ℝ :=
  let d : ℝ := (2*m-1 : ℕ)
  let Δ := (shiftedPellCurve m).discr.natAbs
  spectralPrimeCharge 2 (log 2) ℓ+spectralPrimeCharge 3 (log 3) ℓ+
    (if p = 5 then (p : ℝ)/d/30*spectralPrimeLog w.natAbs ℓ else 0)+
    oddHeightDiscriminantWeight (2*m-1)*spectralPrimeLog Δ ℓ

theorem odd_height_coefficient_sum_of_prime_readings {m p : ℕ} {w : ℤ} {P : Finset ℕ}
    (hw : w.natAbs.factorization.support ⊆ P)
    (hΔ : (shiftedPellCurve m).discr.natAbs.factorization.support ⊆ P)
    (h₂ : 2 ∈ P) (h₃ : 3 ∈ P) (allowance : ℕ → ℝ)
    (h : ∀ ℓ ∈ P, allowance ℓ ≤ oddHeightCoefficientPrimeAllowance m p w ℓ) :
    (∑ ℓ ∈ P, allowance ℓ) ≤
      (if p = 5 then ((p : ℝ)/(↑(2*m-1 : ℕ) : ℝ)*log |(w : ℝ)|)/30 else 0)+
        log 6+oddHeightDiscriminantAllowance m := by
  have H := Finset.sum_le_sum h
  have hwAbs : (w.natAbs : ℝ) = |(w : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hlog : log 6 = log 2+log 3 := by
    rw [show (6 : ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)]
  rw [hlog]
  unfold oddHeightDiscriminantAllowance
  by_cases hp : p = 5
  · simp only [oddHeightCoefficientPrimeAllowance, hp, ite_true, Finset.sum_add_distrib,
      sum_spectralPrimeCharge h₂, sum_spectralPrimeCharge h₃, ← Finset.mul_sum,
      sum_spectralPrimeLog _ hw, sum_spectralPrimeLog _ hΔ, hwAbs] at H ⊢
    unfold oddHeightDiscriminantWeight at H
    linarith only [H]
  · simp only [oddHeightCoefficientPrimeAllowance, hp, ite_false, Finset.sum_add_distrib, add_zero,
      sum_spectralPrimeCharge h₂, sum_spectralPrimeCharge h₃, ← Finset.mul_sum,
      sum_spectralPrimeLog _ hΔ, zero_add] at H ⊢
    unfold oddHeightDiscriminantWeight at H
    linarith only [H]

end HaiWalsh
