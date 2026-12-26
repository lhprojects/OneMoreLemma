import OML.HaiWalsh.IndexTwoCubicBasisDiscr
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! The cubic field as a localization of the displayed integral order. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial NumberField
open scoped NumberField

noncomputable def rationalPolynomial : ℚ[X] :=
  definingPolynomial.map (algebraMap ℤ ℚ)

instance : Fact (Irreducible rationalPolynomial) :=
  ⟨(definingPolynomial_monic.irreducible_iff_irreducible_map_fraction_map).mp
    definingPolynomial_irreducible⟩

abbrev Model := AdjoinRoot rationalPolynomial

theorem degree_model : Module.finrank ℚ Model = 3 :=
  (AdjoinRoot.powerBasis' (definingPolynomial_monic.map (algebraMap ℤ ℚ))).finrank.trans
    ((natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ)
      (Int.cast_injective (α := ℚ)) definingPolynomial).trans definingPolynomial_natDegree)

noncomputable def fieldEmbedding : Order →ₐ[ℤ] Model where
  toRingHom := AdjoinRoot.map (algebraMap ℤ ℚ) definingPolynomial rationalPolynomial dvd_rfl
  commutes' t := by
    change (AdjoinRoot.map (algebraMap ℤ ℚ) definingPolynomial rationalPolynomial dvd_rfl)
      (t : Order) = (t : Model)
    exact map_intCast _ t

theorem fieldEmbedding_mk (f : ℤ[X]) :
    fieldEmbedding (AdjoinRoot.mk definingPolynomial f) =
      AdjoinRoot.mk rationalPolynomial (f.map (algebraMap ℤ ℚ)) := by
  change AdjoinRoot.map (algebraMap ℤ ℚ) definingPolynomial rationalPolynomial
    (by unfold rationalPolynomial; exact dvd_rfl) (AdjoinRoot.mk definingPolynomial f) = _
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk]
  exact AdjoinRoot.aeval_eq_of_algebra (f := rationalPolynomial) f

theorem fieldEmbedding_injective : Function.Injective fieldEmbedding := by
  apply (injective_iff_map_eq_zero (G := Order) fieldEmbedding).mpr
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [fieldEmbedding_mk] at hx
    apply AdjoinRoot.mk_eq_zero.mpr
    exact definingPolynomial_monic.isPrimitive.dvd_of_fraction_map_dvd_fraction_map
      (AdjoinRoot.mk_eq_zero.mp hx)

noncomputable instance : Algebra Order Model := fieldEmbedding.toRingHom.toAlgebra

instance : IsScalarTower ℤ Order Model := IsScalarTower.of_algebraMap_eq' (by
  ext t
  exact (fieldEmbedding.commutes t).symm)

instance : IsLocalization (Algebra.algebraMapSubmonoid Order (nonZeroDivisors ℤ)) Model := by
  refine ⟨⟨?_,?_,?_⟩⟩
  · intro y
    obtain ⟨b,hb,hy⟩ := y.property
    change IsUnit (fieldEmbedding (y : Order))
    rw [← hy, fieldEmbedding.commutes]
    change IsUnit (b : Model)
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hb)
  · intro z
    induction z using AdjoinRoot.induction_on with
    | ih f =>
      obtain ⟨b,hb,hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
      refine ⟨(AdjoinRoot.mk definingPolynomial (IsLocalization.integerNormalization
        (nonZeroDivisors ℤ) f), ⟨(b : Order),b,hb,rfl⟩),?_⟩
      change AdjoinRoot.mk rationalPolynomial f * fieldEmbedding (b : Order) = fieldEmbedding _
      rw [fieldEmbedding_mk, map_intCast]
      have H := congrArg (AdjoinRoot.mk rationalPolynomial) hf
      rw [Algebra.smul_def,map_mul] at H
      have Hcast : AdjoinRoot.mk rationalPolynomial ((algebraMap ℤ ℚ[X]) b) = (b : Model) := by
        change AdjoinRoot.mk rationalPolynomial (b : ℚ[X]) = (b : Model)
        exact map_intCast _ _
      rw [Hcast] at H
      exact (mul_comm _ _).trans H.symm
  · intro x y h
    exact ⟨1, by simpa using fieldEmbedding_injective h⟩

/-- The order map factors through the actual ring of integers. -/
noncomputable def integerEmbedding : Order →ₐ[ℤ] 𝓞 Model := by
  let : Module.Finite ℤ Order := definingPolynomial_monic.finite_adjoinRoot
  exact fieldEmbedding.codRestrict (integralClosure ℤ Model) (fun x =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).map fieldEmbedding)

theorem integerEmbedding_injective : Function.Injective integerEmbedding := by
  intro x y H
  exact fieldEmbedding_injective (congrArg (fun z : 𝓞 Model => (z : Model)) H)

end HaiWalsh.IndexTwoCubic
