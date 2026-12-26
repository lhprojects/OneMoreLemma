import OML.HaiWalsh.IndexTwoQuarticDirichlet
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! The quartic number field and the embedding of the displayed integral order. -/

namespace HaiWalsh.IndexTwoQuartic

open Polynomial NumberField
open scoped NumberField

private theorem polynomial_expand :
    definingPolynomial = X^4+C 6*X^3+C 12*X^2+C 8*X+C (-2) := by
  unfold definingPolynomial
  norm_num
  ring

theorem definingPolynomial_irreducible : Irreducible definingPolynomial := by
  let I : Ideal ℤ := Ideal.span {2}
  have hp : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have he : definingPolynomial.IsEisensteinAt I := by
    constructor
    · rw [definingPolynomial_monic.leadingCoeff]
      exact fun h => hp.ne_top (I.eq_top_iff_one.mpr h)
    · intro n hn
      rw [definingPolynomial_natDegree] at hn
      change definingPolynomial.coeff n ∈ Ideal.span {(2 : ℤ)}
      rw [Ideal.mem_span_singleton]
      have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        norm_num [polynomial_expand,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X]
    · change definingPolynomial.coeff 0 ∉ Ideal.span {(2 : ℤ)}^2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [polynomial_expand,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X]
  exact he.irreducible hp definingPolynomial_monic.isPrimitive (by rw [definingPolynomial_natDegree]; decide)

noncomputable def rationalPolynomial : ℚ[X] :=
  definingPolynomial.map (algebraMap ℤ ℚ)

instance : Fact (Irreducible rationalPolynomial) :=
  ⟨(definingPolynomial_monic.irreducible_iff_irreducible_map_fraction_map).mp
    definingPolynomial_irreducible⟩

abbrev Model := AdjoinRoot rationalPolynomial

theorem degree_model : Module.finrank ℚ Model = 4 := by
  exact (AdjoinRoot.powerBasis' (definingPolynomial_monic.map (algebraMap ℤ ℚ))).finrank.trans
    ((natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ)) definingPolynomial).trans definingPolynomial_natDegree)

noncomputable def fieldRoot : Model := AdjoinRoot.root rationalPolynomial

private noncomputable def fieldHom : Order →ₐ[ℤ] Model where
  toRingHom := AdjoinRoot.map (algebraMap ℤ ℚ) definingPolynomial rationalPolynomial dvd_rfl
  commutes' t := by
    change (AdjoinRoot.map (algebraMap ℤ ℚ) definingPolynomial rationalPolynomial dvd_rfl)
      (t : Order) = (t : Model)
    exact map_intCast _ t

private theorem fieldHom_injective : Function.Injective fieldHom := by
  apply (injective_iff_map_eq_zero (G := Order) fieldHom).mpr
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    have H : AdjoinRoot.mk rationalPolynomial (f.map (algebraMap ℤ ℚ)) = 0 := by
      have h := AdjoinRoot.aeval_eq_of_algebra (f := rationalPolynomial) f
      change AdjoinRoot.map (algebraMap ℤ ℚ) definingPolynomial rationalPolynomial
        (by unfold rationalPolynomial; exact dvd_rfl) (AdjoinRoot.mk definingPolynomial f) = 0 at hx
      rw [AdjoinRoot.map, AdjoinRoot.lift_mk] at hx
      exact h.symm.trans hx
    apply AdjoinRoot.mk_eq_zero.mpr
    exact definingPolynomial_monic.isPrimitive.dvd_of_fraction_map_dvd_fraction_map
      (AdjoinRoot.mk_eq_zero.mp H)

/-- The displayed quartic order embeds in the field's ring of integers. -/
noncomputable def integersEmbedding : Order →+* 𝓞 Model := by
  let : Module.Finite ℤ Order := definingPolynomial_monic.finite_adjoinRoot
  exact (fieldHom.codRestrict (integralClosure ℤ Model) (fun x =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).map fieldHom)).toRingHom

theorem integersEmbedding_injective : Function.Injective integersEmbedding := by
  intro x y H
  exact fieldHom_injective (congrArg (fun z : 𝓞 Model => (z : Model)) H)

end HaiWalsh.IndexTwoQuartic
