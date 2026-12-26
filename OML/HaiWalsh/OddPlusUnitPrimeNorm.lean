import OML.HaiWalsh.OddPlusUnitQuotient
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Norms of the prime ideals dividing a linear evaluation in a monogenic order. -/

namespace HaiWalsh

open Polynomial Ideal

/-- At any ideal containing the root difference, evaluating the defining
polynomial at the argument gives zero in the residue quotient. -/
theorem eval_mem_contraction_of_adjoinRoot_sub_mem {R : Type*} [CommRing R] {f : R[X]}
    {P : Ideal (AdjoinRoot f)} {a : R} (ha : AdjoinRoot.of f a-AdjoinRoot.root f ∈ P) :
    f.eval a ∈ P.comap (AdjoinRoot.of f) := by
  have H := Polynomial.modByMonic_add_div f (X-C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at H
  have He := congrArg (AdjoinRoot.mk f) H
  rw [map_add, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.mk_self] at He
  change AdjoinRoot.of f (f.eval a) ∈ P
  have hm := P.mul_mem_right (AdjoinRoot.mk f (f /ₘ (X-C a))) (P.neg_mem ha)
  rw [neg_sub] at hm
  rw [eq_neg_of_add_eq_zero_left He]
  exact P.neg_mem hm

/-- A prime ideal containing the difference from an integer argument has
absolute norm equal to the rational prime that it lies over. -/
theorem adjoinRoot_prime_norm_eq_contracted_prime {f : ℤ[X]} [IsDedekindDomain (AdjoinRoot f)]
    [Infinite (AdjoinRoot f)] {P : Ideal (AdjoinRoot f)} (hP : P.IsPrime)
    {a : ℤ} (ha : AdjoinRoot.of f a-AdjoinRoot.root f ∈ P) (hf : f.eval a ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ P.comap (AdjoinRoot.of f) = Ideal.span {(q : ℤ)} ∧ P.absNorm = q := by
  let Q : Ideal ℤ := P.comap (AdjoinRoot.of f)
  have hQ : Q.IsPrime := hP.comap _
  have hQ₀ : Q ≠ ⊥ := by
    intro h
    exact hf (by simpa [Q, h] using (show f.eval a ∈ Q from eval_mem_contraction_of_adjoinRoot_sub_mem ha))
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal Q
  change Q = Ideal.span {z} at hz
  have hz₀ : z ≠ 0 := by intro h; exact hQ₀ (by simp [hz, h])
  have hzPrime : Prime z := (Ideal.span_singleton_prime hz₀).mp (hz ▸ hQ)
  let q := z.natAbs
  have hq : q.Prime := Int.prime_iff_natAbs_prime.mp hzPrime
  have hQ' : Q = Ideal.span {(q : ℤ)} := by
    rw [hz, show (q : ℤ) = |z| by simp [q]]
    rcases abs_choice z with h | h <;> simp [h]
  refine ⟨q, hq, hQ', ?_⟩
  change Nat.card (AdjoinRoot f ⧸ P) = q
  rw [← Nat.card_congr (quotientAdjoinRootOfMemEquiv ha).toEquiv]
  change Nat.card (ℤ ⧸ Q) = q
  rw [hQ', Int.card_ideal_quot]

/-- Distinct prime ideals dividing the same linear evaluation have
distinct absolute norms in the monogenic order. -/
theorem adjoinRoot_prime_eq_of_eval_norm_eq {f : ℤ[X]} [IsDedekindDomain (AdjoinRoot f)]
    [Infinite (AdjoinRoot f)] {P Q : Ideal (AdjoinRoot f)} (hP : P.IsPrime) (hQ : Q.IsPrime)
    {a : ℤ} (hp : AdjoinRoot.of f a-AdjoinRoot.root f ∈ P)
    (hq : AdjoinRoot.of f a-AdjoinRoot.root f ∈ Q) (hf : f.eval a ≠ 0)
    (hn : P.absNorm = Q.absNorm) : P = Q := by
  obtain ⟨p, _, hp', hpN⟩ := adjoinRoot_prime_norm_eq_contracted_prime hP hp hf
  obtain ⟨q, _, hq', hqN⟩ := adjoinRoot_prime_norm_eq_contracted_prime hQ hq hf
  have he : p = q := hpN.symm.trans (hn.trans hqN)
  exact adjoinRoot_ideal_eq_of_contractions hp hq (by rw [hp', hq', he])

end HaiWalsh
