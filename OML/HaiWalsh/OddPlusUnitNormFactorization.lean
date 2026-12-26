import OML.HaiWalsh.OddPlusUnitPrimeNorm
import OML.HaiWalsh.OddPlusUnitMultiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/-! Prime factorization of the absolute norm of a linear evaluation. -/

namespace HaiWalsh

open Polynomial Ideal IsDedekindDomain UniqueFactorizationMonoid Associates

private theorem ideal_count_eq_normalizedFactors_count {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI : I ≠ 0) (v : HeightOneSpectrum R) :
    (Associates.mk v.asIdeal).count (Associates.mk I).factors =
      (normalizedFactors I).count v.asIdeal := by
  rw [factors_mk _ hI, count_some (irreducible_mk.mpr v.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, map_subtype_coe_factors',
    factors_eq_normalizedFactors, ← Multiset.count_map_eq_count' _ _ (mk_injective (M := Ideal R))]

/-- At each prime of the monogenic order, the ideal multiplicity of the
difference agrees with the rational multiplicity of its norm. -/
theorem adjoinRoot_eval_ideal_multiplicities {f : ℤ[X]} [IsDedekindDomain (AdjoinRoot f)]
    [Infinite (AdjoinRoot f)] {a : ℤ} (hf : f.eval a ≠ 0) (v : HeightOneSpectrum (AdjoinRoot f)) :
    let I : Ideal (AdjoinRoot f) := Ideal.span {AdjoinRoot.of f a-AdjoinRoot.root f}
    let e := (Associates.mk v.asIdeal).count (Associates.mk I).factors
    e = 0 ∨ ∃ q : ℕ, q.Prime ∧ e = (f.eval a).natAbs.factorization q := by
  classical
  intro I e
  have hN : I.absNorm = (f.eval a).natAbs := card_quotient_adjoinRoot_sub f a
  have hI : I ≠ 0 := by
    intro h
    rw [h, map_zero] at hN
    exact hf (Int.natAbs_eq_zero.mp hN.symm)
  have hc : e = (normalizedFactors I).count v.asIdeal := ideal_count_eq_normalizedFactors_count hI v
  by_cases hv : v.asIdeal ∈ normalizedFactors I
  · have hmem {P : Ideal (AdjoinRoot f)} (hP : P ∈ normalizedFactors I) :
        AdjoinRoot.of f a-AdjoinRoot.root f ∈ P :=
      (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hP)) (Ideal.subset_span (Set.mem_singleton _))
    have hprime {P : Ideal (AdjoinRoot f)} (hP : P ∈ normalizedFactors I) :
        P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor _ hP)
    have hNprime {P : Ideal (AdjoinRoot f)} (hP : P ∈ normalizedFactors I) :
        P.absNorm.Prime := by
      obtain ⟨q, hq, _, hq'⟩ :=
        adjoinRoot_prime_norm_eq_contracted_prime (hprime hP) (hmem hP) hf
      rwa [hq']
    have hinj : Set.InjOn (Ideal.absNorm (S := AdjoinRoot f)) {P | P ∈ normalizedFactors I} :=
      fun _ hP _ hQ heq => adjoinRoot_prime_eq_of_eval_norm_eq
        (hprime hP) (hprime hQ) (hmem hP) (hmem hQ) hf heq
    refine Or.inr ⟨v.asIdeal.absNorm, hNprime hv, ?_⟩
    rw [hc, ← Multiset.count_map_eq_count _ _ hinj _ hv, ← hN]
    have hprod : ((normalizedFactors I).map (Ideal.absNorm (S := AdjoinRoot f))).prod = I.absNorm := by
      rw [← map_multiset_prod, prod_normalizedFactors_eq hI, normalize_eq]
    have hfact := normalizedFactors_prod_eq ((normalizedFactors I).map
      (Ideal.absNorm (S := AdjoinRoot f))) (by
        intro q hq
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hq
        exact (Nat.prime_iff.mp (hNprime hP)).irreducible)
    rw [hprod, Multiset.map_congr rfl (fun q _ => normalize_eq q)] at hfact
    calc
      _ = (normalizedFactors I.absNorm).count v.asIdeal.absNorm := by rw [hfact, Multiset.map_id']
      _ = I.absNorm.factorization v.asIdeal.absNorm := by
        rw [Nat.factors_eq]
        simpa using (Nat.primeFactorsList_count_eq (n := I.absNorm) (p := v.asIdeal.absNorm))
  · exact Or.inl (hc.trans (Multiset.count_eq_zero_of_notMem hv))

/-- The nonunit factor of a linear evaluation is an integral power in a
principal monogenic model when the polynomial value is a nonzero power. -/
theorem adjoinRoot_exists_unit_power_of_eval_pow {f : ℤ[X]}
    [IsDedekindDomain (AdjoinRoot f)] [Infinite (AdjoinRoot f)]
    [IsPrincipalIdealRing (AdjoinRoot f)] {a w : ℤ} {p : ℕ}
    (hw : w ≠ 0) (hp : 0 < p) (h : f.eval a = w^p) :
    ∃ (u : (AdjoinRoot f)ˣ) (z : AdjoinRoot f),
      AdjoinRoot.of f a-AdjoinRoot.root f = (u : AdjoinRoot f)*z^p := by
  have hf : f.eval a ≠ 0 := h ▸ pow_ne_zero p hw
  have hx : AdjoinRoot.of f a-AdjoinRoot.root f ≠ 0 := by
    intro he
    have hNorm := card_quotient_adjoinRoot_sub f a
    have hNorm' : (Ideal.span {AdjoinRoot.of f a-AdjoinRoot.root f}).absNorm = (f.eval a).natAbs :=
      hNorm
    rw [he, Ideal.span_singleton_zero, Ideal.absNorm_bot] at hNorm'
    exact hf (Int.natAbs_eq_zero.mp hNorm'.symm)
  have hN : (f.eval a).natAbs = w.natAbs^p := by rw [h, Int.natAbs_pow]
  exact exists_integral_unit_power_of_norm_multiplicities hx hp hN
    (adjoinRoot_eval_ideal_multiplicities hf)

/-- The negative root is a unit if the defining polynomial has constant
coefficient one. -/
theorem isUnit_neg_adjoinRoot_of_eval_zero_eq_one {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.eval 0 = 1) : IsUnit (-AdjoinRoot.root f) := by
  have H := Polynomial.modByMonic_add_div f (X-C 0)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hf, map_one, map_zero, sub_zero] at H
  have H' := congrArg (AdjoinRoot.mk f) H
  rw [map_add, map_one, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_self] at H'
  refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk f (f /ₘ X), ?_⟩
  rw [neg_mul]
  exact (eq_neg_of_add_eq_zero_left H').symm

/-- The integral power form with the distinguished unit factored out.
The remaining unit is the one tested by the residue-field linear system. -/
theorem adjoinRoot_exists_normalized_unit_power_of_eval_pow {f : ℤ[X]}
    [IsDedekindDomain (AdjoinRoot f)] [Infinite (AdjoinRoot f)]
    [IsPrincipalIdealRing (AdjoinRoot f)] {a w : ℤ} {p : ℕ}
    (hf : f.eval 0 = 1) (hw : w ≠ 0) (hp : 0 < p) (h : f.eval a = w^p) :
    ∃ (u : (AdjoinRoot f)ˣ) (z : AdjoinRoot f),
      AdjoinRoot.of f a-AdjoinRoot.root f =
        (-AdjoinRoot.root f)*(u : AdjoinRoot f)*z^p := by
  obtain ⟨v,hv⟩ := isUnit_neg_adjoinRoot_of_eval_zero_eq_one hf
  obtain ⟨u,z,huz⟩ := adjoinRoot_exists_unit_power_of_eval_pow hw hp h
  refine ⟨v⁻¹*u,z,?_⟩
  rw [huz, ← hv, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

end HaiWalsh
