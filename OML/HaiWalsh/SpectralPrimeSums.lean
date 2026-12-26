import OML.HaiWalsh.SpectralSmallPrimes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Prime factorization sums for the local spectral estimates. -/

namespace HaiWalsh

open Real

/-- The contribution of a single prime to the logarithm of a natural number. -/
noncomputable def spectralPrimeLog (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * log p

/-- A contribution charged only at one prime. -/
def spectralPrimeCharge (q : ℕ) (c : ℝ) (p : ℕ) : ℝ :=
  if p = q then c else 0

/-- The sum of prime logarithms over any finite set containing the factorization support. -/
theorem sum_spectralPrimeLog (n : ℕ) {P : Finset ℕ}
    (hP : n.factorization.support ⊆ P) :
    ∑ p ∈ P, spectralPrimeLog n p = log n := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  symm
  apply Finset.sum_subset hP
  intro p _ hp
  rw [Finsupp.notMem_support_iff.mp hp]
  simp

theorem sum_spectralPrimeCharge {P : Finset ℕ} {q : ℕ} (hq : q ∈ P) (c : ℝ) :
    ∑ p ∈ P, spectralPrimeCharge q c p = c := by
  simp [spectralPrimeCharge, hq]

/-- At five we retain the exponent in excess of one. At seven and above we
retain the entire discriminant exponent. -/
def spectralDiscriminantExponent (D p : ℕ) : ℕ :=
  if 7 ≤ p then D.factorization p
  else if p = 5 then D.factorization p - 1
  else 0

/-- The retained logarithmic contribution of the discriminant at a prime. -/
noncomputable def spectralDiscriminantLog (D p : ℕ) : ℝ :=
  (spectralDiscriminantExponent D p : ℝ) * log p

private theorem spectral_discriminant_at_prime (y p : ℕ) :
    spectralPrimeLog (y^2+1) p ≤ spectralDiscriminantLog (y^2+1) p +
      spectralPrimeCharge 2 (log 2) p + spectralPrimeCharge 5 (log 5) p := by
  by_cases hp : 7 ≤ p
  · have h2 : p ≠ 2 := by omega
    have h5 : p ≠ 5 := by omega
    simp [spectralPrimeLog, spectralDiscriminantLog, spectralDiscriminantExponent,
      spectralPrimeCharge, hp, h2, h5]
  · have h := spectral_discriminant_small_prime_exponents y
    have hbound : spectralPrimeLog (y^2+1) 2 ≤ log 2 := by
      unfold spectralPrimeLog
      have hh : ((y^2+1).factorization 2 : ℝ) ≤ 1 := by exact_mod_cast h.2.1
      simpa only [one_mul, Nat.cast_ofNat] using
        mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
    have hbound₅ : spectralPrimeLog (y^2+1) 5 ≤ spectralDiscriminantLog (y^2+1) 5 + log 5 := by
      have hn : (y^2+1).factorization 5 ≤ ((y^2+1).factorization 5 - 1)+1 := by omega
      have hh : ((y^2+1).factorization 5 : ℝ) ≤ (((y^2+1).factorization 5 - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hn
      have hm := mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
      norm_num [spectralPrimeLog, spectralDiscriminantLog, spectralDiscriminantExponent] at *
      linarith only [hm]
    interval_cases p <;>
      simp_all [spectralPrimeLog, spectralDiscriminantLog, spectralDiscriminantExponent,
        spectralPrimeCharge, spectral_discriminant_small_prime_exponents]
    all_goals first
      | exact hbound
      | exact hbound₅
      | rw [Nat.factorization_eq_zero_of_not_prime _ (by decide)]; simp

/-- The retained contacts account for the logarithm of the discriminant
except for an allowance of one factor of two and one factor of five. -/
theorem spectral_discriminant_sum_lower (y : ℕ) {P : Finset ℕ}
    (hP : (y^2+1).factorization.support ⊆ P) (h₂ : 2 ∈ P) (h₅ : 5 ∈ P) :
    log (((y^2+1 : ℕ) : ℝ)/10) ≤ ∑ p ∈ P, spectralDiscriminantLog (y^2+1) p := by
  have H := Finset.sum_le_sum (s := P) (fun p _ => spectral_discriminant_at_prime y p)
  rw [sum_spectralPrimeLog _ hP, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_spectralPrimeCharge h₂, sum_spectralPrimeCharge h₅] at H
  rw [log_div (by positivity) (by norm_num), log_ten_eq]
  linarith only [H]

/-- Summing the contact estimates gives the flag mass lower bound. The
local bound at each prime already includes the choice of its flag weight. -/
theorem spectral_flag_mass_lower {P : Finset ℕ} (z : ℕ) (weight : ℕ → ℝ)
    (hP : z.factorization.support ⊆ P) (h₃ : 3 ∈ P) (h₅ : 5 ∈ P)
    (hlocal : ∀ p ∈ P, spectralPrimeLog z p -
      spectralPrimeCharge 3 (if 3 ∣ z then log 3 else 0) p -
      spectralPrimeCharge 5 (if 5 ∣ z then log 5/4 else 0) p ≤ 2*weight p) :
    log z - log 3 - log 5/4 ≤ 2*∑ p ∈ P, weight p := by
  have H := Finset.sum_le_sum hlocal
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_spectralPrimeLog _ hP, sum_spectralPrimeCharge h₃, sum_spectralPrimeCharge h₅] at H
  have h3 : (if 3 ∣ z then log 3 else 0) ≤ log 3 := by
    split_ifs <;> first | rfl | positivity
  have h5 : (if 5 ∣ z then log 5/4 else 0) ≤ log 5/4 := by
    split_ifs <;> first | rfl | positivity
  linarith only [H, h3, h5]

end HaiWalsh
