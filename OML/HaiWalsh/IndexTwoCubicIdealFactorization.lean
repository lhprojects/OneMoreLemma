import OML.HaiWalsh.IndexTwoCubicPrincipalSquares
import OML.HaiWalsh.IndexTwoCubicResidue
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! A signed square norm forces even exponents in the cubic ideal factorization. -/

namespace HaiWalsh.IndexTwoCubic

open UniqueFactorizationMonoid

local instance : IsDomain Order := order_isDomain
local instance : Module.Free ℤ Order := definingPolynomial_monic.free_adjoinRoot
local instance : Module.Finite ℤ Order := definingPolynomial_monic.finite_adjoinRoot
local instance : Infinite Order := Module.Free.infinite ℤ Order

private theorem prime_mem_of_natCast_mem {P : Ideal Order} (hP : P.IsPrime) (n : ℕ) :
    n ≠ 0 → (n : Order) ∈ P → ∃ p : ℕ, p.Prime ∧ (p : Order) ∈ P ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => (h rfl).elim
  | one => exact fun _ h => (hP.ne_top (P.eq_top_of_isUnit_mem h (by simp))).elim
  | prime p hp => exact fun _ h => ⟨p,hp,h,dvd_rfl⟩
  | mul a b ha hb =>
    intro H Hmem
    rw [Nat.cast_mul] at Hmem
    rcases hP.mem_or_mem Hmem with h | h
    · obtain ⟨l,hl,hl',hld⟩ := ha (left_ne_zero_of_mul H) h
      exact ⟨l,hl,hl',dvd_mul_of_dvd_left hld _⟩
    · obtain ⟨l,hl,hl',hld⟩ := hb (right_ne_zero_of_mul H) h
      exact ⟨l,hl,hl',dvd_mul_of_dvd_right hld _⟩

private theorem prime_norm_eq_residue [IsDedekindDomain Order] {t : ℤ} {P : Ideal Order}
    (hP : P.IsPrime) (ht : ((t : Order)-theta) ∈ P) :
    (Ideal.absNorm P).Prime ∧ P = residueIdeal (Ideal.absNorm P) t := by
  let I : Ideal Order := Ideal.span {((t : Order)-theta)}
  have hnorm : Ideal.absNorm I = (t^3+2*t+1).natAbs := by
    rw [Ideal.absNorm_span_singleton]
    exact congrArg Int.natAbs (norm_shifted_theta t)
  have hnorm₀ : Ideal.absNorm I ≠ 0 := by
    rw [hnorm]
    exact Int.natAbs_ne_zero.mpr (cubic_value_ne_zero t)
  have HI : I ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr ht
  obtain ⟨p,hp,hm,hd⟩ := prime_mem_of_natCast_mem hP _ hnorm₀ (HI (Ideal.absNorm_mem I))
  have hd' : (p : ℤ) ∣ t^3+2*t+1 := by
    rw [hnorm] at hd
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  have hP' : P = residueIdeal p t := eq_residueIdeal_of_prime hp hd' hP hm ht
  have Hcard : Ideal.absNorm P = p := by
    rw [hP', Ideal.absNorm_apply]
    change Nat.card (Order ⧸ residueIdeal p t) = p
    rw [Nat.card_congr (residueEquiv p t hd').toEquiv, Nat.card_zmod]
  rw [Hcard]
  exact ⟨hp,hP'⟩

private theorem ideal_square_of_norm_square [IsDedekindDomain Order] {t : ℤ} {n : ℕ}
    (hn : n ≠ 0) (H : Ideal.absNorm (Ideal.span {((t : Order)-theta)}) = n^2) :
    ∃ J : Ideal Order, Ideal.span {((t : Order)-theta)} = J^2 := by
  classical
  let I : Ideal Order := Ideal.span {((t : Order)-theta)}
  let S := normalizedFactors I
  have hI : I ≠ 0 := by
    intro hz
    change Ideal.absNorm I = n^2 at H
    rw [hz, map_zero] at H
    exact (pow_ne_zero 2 hn) H.symm
  have habs (P : Ideal Order) (hP : P ∈ S) :
      (Ideal.absNorm P).Prime ∧ P = residueIdeal (Ideal.absNorm P) t :=
    prime_norm_eq_residue (Ideal.isPrime_of_prime (prime_of_normalized_factor _ hP))
      ((Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hP)) (Ideal.mem_span_singleton_self _))
  have hinj : Set.InjOn Ideal.absNorm {P | P ∈ S} := by
    intro P hP Q hQ he
    rw [(habs P hP).2, (habs Q hQ).2, he]
  have hprod : S.prod = I := associated_iff_eq.mp (prod_normalizedFactors hI)
  have hnp : (S.map Ideal.absNorm).prod = n^2 := by
    rw [← map_multiset_prod, hprod]
    exact H
  have hfac : normalizedFactors (n^2) = S.map Ideal.absNorm := by
    rw [← hnp]
    apply normalizedFactors_prod_of_prime
    intro p hp
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hp
    exact Nat.prime_iff.mp (habs P hP).1
  have heven (P : Ideal Order) (hp : P ∈ S) : Even (S.count P) := by
    rw [← Multiset.count_map_eq_count Ideal.absNorm S hinj P hp, ← hfac, normalizedFactors_pow]
    simp only [two_nsmul, Multiset.count_add]
    exact ⟨_,rfl⟩
  refine ⟨∏ P ∈ S.toFinset, P^(S.count P/2), ?_⟩
  change I = _
  rw [← hprod, ← Finset.prod_pow, Finset.prod_multiset_count]
  apply Finset.prod_congr rfl
  intro P hp
  rw [← pow_mul]
  congr 1
  obtain ⟨j,hj⟩ := heven P (Multiset.mem_toFinset.mp hp)
  omega

/-- The cubic class-number input supplies the principal ideal squares. -/
theorem principalSquares_of_principalIdealRing (Hprincipal : IsPrincipalIdealRing Order) :
    PrincipalSquares := by
  let : IsPrincipalIdealRing Order := Hprincipal
  intro t z σ hσ H
  have hz : z.natAbs ≠ 0 := by
    intro hz₀
    exact cubic_value_ne_zero t (by simpa [Int.natAbs_eq_zero.mp hz₀] using H)
  have hnorm : Ideal.absNorm (Ideal.span {((t : Order)-theta)}) = z.natAbs^2 := by
    calc
      _ = (Algebra.norm ℤ ((t : Order)-theta)).natAbs := Ideal.absNorm_span_singleton _
      _ = (σ*z^2).natAbs := congrArg Int.natAbs ((norm_shifted_theta t).trans H)
      _ = _ := by
        rw [Int.natAbs_mul,Int.natAbs_pow]
        rcases hσ with rfl | rfl <;> simp
  obtain ⟨J,hJ⟩ := ideal_square_of_norm_square hz hnorm
  exact ⟨Submodule.IsPrincipal.generator J,
    by simpa only [Submodule.IsPrincipal.span_singleton_generator] using hJ⟩

/-- The point list from the cubic class number and the two unit group inputs. -/
theorem indexTwoMinusPointList_of_classNumber_and_unitRank
    (Hprincipal : IsPrincipalIdealRing Order) (Hcyc : CyclicNormOneUnits)
    (Hquartic : IndexTwoQuartic.TwoGeneratorUnitGroup) : IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_principalSquares Hcyc
    (principalSquares_of_principalIdealRing Hprincipal) Hquartic

end HaiWalsh.IndexTwoCubic
