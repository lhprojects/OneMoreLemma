import OML.HaiWalsh.IndexTwoCubicBasisDiscr
import OML.HaiWalsh.IndexTwoQuarticDirichlet
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The two number field inputs in the index-two unit argument. -/

namespace HaiWalsh.IndexTwoCubic

open NumberField
open scoped NumberField

private theorem minkowski_bound_lt_three {K : Type*} [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 3) (hreal : InfinitePlace.nrRealPlaces K = 1)
    (hdiscr : NumberField.discr K = -59) :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) < (3 : ℝ) := by
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcomplex : InfinitePlace.nrComplexPlaces K = 1 := by omega
  rw [hcomplex,hdegree,hdiscr]
  norm_num [Nat.factorial]
  convert cubic_minkowski_bound using 1
  ring

private theorem absNorm_eq_two_principal {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K) {I : Ideal (𝓞 K)} (hn : Ideal.absNorm I = 2) : I.IsPrincipal := by
  let J := I.comap (e : Order →+* 𝓞 K)
  have hJ : I = J.map (e : Order →+* 𝓞 K) := (Ideal.map_comap_of_surjective _ e.surjective I).symm
  have hc : Nat.card (Order ⧸ J) = 2 :=
    (Nat.card_congr (Ideal.quotientEquiv J I e hJ).toEquiv).trans ((Ideal.absNorm_apply I).symm.trans hn)
  refine ⟨e (1+theta),?_⟩
  change I = Ideal.span {e (1+theta)}
  rw [hJ, ideal_of_card_two hc, Ideal.map_span, Set.image_singleton]
  rfl

/-- With the cubic ring of integers, signature, and discriminant identified,
the Minkowski theorem gives class number one. -/
theorem principalIdealRing_of_numberField {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K) : IsPrincipalIdealRing Order := by
  have hdegree := degree_of_ringOfIntegers_model e
  have hreal := real_places_of_ringOfIntegers_model e
  have hdiscr := discr_of_ringOfIntegers_model e
  have hfinite : IsPrincipalIdealRing (𝓞 K) :=
    RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le (fun I hi => by
      have hnorm : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 3 :=
        hi.trans_lt (minkowski_bound_lt_three hdegree hreal hdiscr)
      have hnorm' : Ideal.absNorm (I : Ideal (𝓞 K)) < 3 := by exact_mod_cast hnorm
      have h₀ : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors I
      have h : Ideal.absNorm (I : Ideal (𝓞 K)) = 1 ∨
          Ideal.absNorm (I : Ideal (𝓞 K)) = 2 := by omega
      rcases h with h | h
      · rw [Ideal.absNorm_eq_one_iff] at h
        exact ⟨1,by simp [h]⟩
      · exact absNorm_eq_two_principal e h)
  constructor
  intro I
  obtain ⟨a,ha⟩ := hfinite.principal (I.map (e : Order →+* 𝓞 K))
  have H := congrArg (Ideal.map (e.symm : 𝓞 K →+* Order)) ha
  change (I.map (e : Order →+* 𝓞 K)).map (e.symm : 𝓞 K →+* Order) =
    (Ideal.span {a}).map (e.symm : 𝓞 K →+* Order) at H
  rw [Ideal.map_of_equiv,Ideal.map_span,Set.image_singleton] at H
  exact ⟨e.symm a,H⟩

/-- The point list follows from the concrete number field models and
signatures in the index-two proof. -/
theorem indexTwoMinusPointList_of_numberField_models
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (ec : Order ≃+* 𝓞 K)
    (eq : IndexTwoQuartic.Order →+* 𝓞 L) (hqin : Function.Injective eq)
    (hqdegree : Module.finrank ℚ L = 4) (hqreal : InfinitePlace.nrRealPlaces L = 2) :
    IndexTwoMinusPointList :=
  indexTwoMinusPointList_of_classNumber_and_unitRank
    (principalIdealRing_of_numberField ec)
    (cyclicNormOneUnits_of_ringOfIntegers ec (degree_of_ringOfIntegers_model ec)
      (real_places_of_ringOfIntegers_model ec))
    (IndexTwoQuartic.twoGeneratorUnitGroup_of_ringOfIntegers_embedding eq hqin hqdegree hqreal)

end HaiWalsh.IndexTwoCubic
