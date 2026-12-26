import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! The integral ideal and unit algebra preceding the residue computations. -/

namespace HaiWalsh

open Polynomial IsDedekindDomain Function

/-- An integral ideal is an integral power if each of its prime ideal
multiplicities is divisible by the exponent. -/
theorem ideal_eq_pow_of_dvd_prime_multiplicities {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI : I ≠ 0) {p : ℕ} (hp : 0 < p)
    (H : ∀ v : HeightOneSpectrum R,
      p ∣ (Associates.mk v.asIdeal).count (Associates.mk I).factors) :
    ∃ J : Ideal R, I = J^p := by
  let val (v : HeightOneSpectrum R) := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let factors (v : HeightOneSpectrum R) := v.asIdeal^(val v/p)
  have he (v : HeightOneSpectrum R) : (factors v)^p = v.maxPowDividing I := by
    change (v.asIdeal^(val v/p))^p = v.asIdeal^(val v)
    rw [← pow_mul, Nat.div_mul_cancel (H v)]
  have hf : HasFiniteMulSupport factors := by
    apply (Ideal.hasFiniteMulSupport hI).subset
    intro v hv h
    have hpow : (factors v)^p = ⊤ := (he v).trans (by simpa only [Ideal.one_eq_top] using h)
    exact hv (by simpa only [Ideal.one_eq_top] using ((Ideal.pow_eq_top_iff.mp hpow).resolve_right hp.ne'))
  refine ⟨∏ᶠ v, factors v, ?_⟩
  rw [finprod_pow hf, finprod_congr he, Ideal.finprod_heightOneSpectrum_factorization hI]

/-- A principal ideal that is an integral ideal power over a principal
ideal domain gives an element power up to a unit. -/
theorem exists_unit_mul_pow_of_span_eq_pow {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {x : R} {n : ℕ}
    {J : Ideal R} (h : Ideal.span {x} = J^n) : ∃ (u : Rˣ) (z : R), x = (u : R)*z^n := by
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal J
  rw [hz, Ideal.span_singleton_pow] at h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
  exact ⟨u, z, by rw [← hu, mul_comm]⟩

/-- Transfer a power form in the monogenic integral order to polynomial
divisibility over the integers. -/
theorem exists_polynomial_power_form {f : ℤ[X]} {a : ℤ} {i p : ℕ}
    {γ : AdjoinRoot f}
    (h : AdjoinRoot.of f a-AdjoinRoot.root f = (-AdjoinRoot.root f)^i*γ^p) :
    ∃ B : ℤ[X], f ∣ C a-X-(-X)^i*B^p := by
  obtain ⟨B, rfl⟩ := AdjoinRoot.mk_surjective γ
  refine ⟨B, AdjoinRoot.mk_eq_zero.mp ?_⟩
  simp only [map_sub, map_mul, map_pow, map_neg, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr h

end HaiWalsh
