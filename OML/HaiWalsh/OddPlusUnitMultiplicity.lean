import OML.HaiWalsh.OddPlusUnitForms
import Mathlib.Data.Nat.Factorization.Basic

/-! The norm-multiplicity step in the global odd-power form. -/

namespace HaiWalsh

open IsDedekindDomain

/-- The arithmetic consequence of the prime ideal norm calculation and
principality. The multiplicity hypothesis permits the zero multiplicities
and identifies each nonzero one with a prime valuation of the norm. -/
theorem exists_integral_unit_power_of_norm_multiplicities {R : Type*}
    [CommRing R] [IsDedekindDomain R] [IsPrincipalIdealRing R]
    {x : R} (hx : x ≠ 0) {N w p : ℕ} (hp : 0 < p) (hN : N = w^p)
    (H : ∀ v : HeightOneSpectrum R,
      let e := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors
      e = 0 ∨ ∃ q : ℕ, q.Prime ∧ e = N.factorization q) :
    ∃ (u : Rˣ) (z : R), x = (u : R)*z^p := by
  have hI : Ideal.span {x} ≠ (0 : Ideal R) := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  have H' (v : HeightOneSpectrum R) :
      p ∣ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors := by
    rcases H v with he | ⟨q, _, he⟩
    · rw [he]
      exact dvd_zero _
    · rw [he, hN, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
      exact dvd_mul_right _ _
  obtain ⟨J, hJ⟩ := ideal_eq_pow_of_dvd_prime_multiplicities hI hp H'
  exact exists_unit_mul_pow_of_span_eq_pow hJ

end HaiWalsh
