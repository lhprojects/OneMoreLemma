import OML.Zlobin2.Regularization
import OML.Zlobin2.ZhaoStandardProperty

namespace Zlobin2

open Polynomial
open scoped ShuffleAlgebra

/-- The finite and polynomial regularized product laws at level two, in the
common-alphabet formulation of condition (i) in the two Zhao preprints. -/
structure ZhaoPreprintCharacter (R : Type) [CommRing R] [Algebra ℚ R] where
  value : ShuffleAlgebra.admissibleAlgebra →ₐ[ℚ] R
  shuffleReg : Word → R[X]
  stuffleReg : List Block → R[X]
  shuffleMultiplication : ∀ u v, RegularizationWord u → RegularizationWord v →
    ((shuffle u v).map shuffleReg).sum = shuffleReg u * shuffleReg v
  stuffleMultiplication : ∀ u v, ((stuffle u v).map stuffleReg).sum = stuffleReg u * stuffleReg v
  shuffleAdmissible : ∀ w (h : AdmissibleWord w), shuffleReg w =
    C (value ⟨basis w, Submodule.subset_span ⟨w, Or.inr h, rfl⟩⟩)
  stuffleAdmissible : ∀ u, AdmissibleBlocks u → stuffleReg u = shuffleReg (encode u)
  shuffleUnit : shuffleReg [] = 1
  stuffleUnit : stuffleReg [] = 1
  shuffleParameter : shuffleReg [.sign false] = X
  stuffleParameter : stuffleReg [(0, false)] = X
  comparison : ∀ u, shuffleReg (encode u) = zhaoRho
    (zhaoRegularizationSeries (fun w => (shuffleReg w).eval 0)) (stuffleReg u)

private theorem dualCharacter_shuffleProduct (p q : WordSpace) :
    dualCharacter (shuffleProduct p q) = dualCharacter p * dualCharacter q := by
  have hs (w : Word) (c : ℚ) : Finsupp.single w c = c • basis w := by
    simp [Finsupp.smul_single, basis]
  induction p using Finsupp.induction_linear generalizing q with
  | zero => simp
  | add p p' hp hp' => simp [hp, hp', add_mul]
  | single u c =>
    rw [hs, map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_mul_assoc]
    congr 1
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [hq, hq', mul_add]
    | single v d =>
      rw [hs, map_smul, map_smul, map_smul, mul_smul_comm]
      congr 1
      rw [shuffleProduct_basis, wordSum, map_list_sum, List.map_map]
      exact dualWord_shuffle u v

private noncomputable def dualShuffleHom : WordSpace →ₐ[ℚ] Dual :=
  AlgHom.ofLinearMap dualCharacter dualWord_nil dualCharacter_shuffleProduct

private theorem dualRegularizationSeries_eq_one :
    zhaoRegularizationSeries (fun w => (regularizedWord w).eval 0) = 1 := by
  have h (w : Word) : (regularizedWord w).eval 0 = dualWord w := by
    simp [regularizedWord]
  simp only [h, zhaoRegularizationSeries]
  change PowerSeries.subst zhaoCorrection (PowerSeries.exp Dual) = 1
  rw [zhaoCorrection_eq_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp]
  simp

/-- The weight-eight witness satisfies condition (i) in both Zhao preprints. -/
noncomputable def weightEightPreprintCharacter : ZhaoPreprintCharacter Dual where
  value := dualShuffleHom.comp ShuffleAlgebra.admissibleAlgebra.val
  shuffleReg := regularizedWord
  stuffleReg := regularizedWord ∘ encode
  shuffleMultiplication := fun u v _ _ => regularizedWord_shuffle u v
  stuffleMultiplication := regularizedWord_stuffle
  shuffleAdmissible := regularizedWord_admissible
  stuffleAdmissible := fun _ _ => rfl
  shuffleUnit := by simp [regularizedWord]
  stuffleUnit := by simp [regularizedWord, encodeFrom]
  shuffleParameter := regularizedWord_parameter
  stuffleParameter := regularizedWord_parameter
  comparison := by
    intro u
    simp [dualRegularizationSeries_eq_one]

/-- A target algebra with a model of the preprint relations. -/
structure ZhaoPreprintTarget where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra ℚ R]
  character : ZhaoPreprintCharacter R

attribute [instance] ZhaoPreprintTarget.ring ZhaoPreprintTarget.algebra

/-- The ideal of relations holding in every level-two model of the preprint laws. -/
noncomputable def zhaoPreprintModelIdeal : Ideal ShuffleAlgebra.admissibleAlgebra :=
  sInf (Set.range fun M : ZhaoPreprintTarget => RingHom.ker M.character.value.toRingHom)

abbrev ZhaoPreprintModelQuotient := ShuffleAlgebra.admissibleAlgebra ⧸ zhaoPreprintModelIdeal

noncomputable def zhaoPreprintClass :
    ShuffleAlgebra.admissibleAlgebra →ₐ[ℚ] ZhaoPreprintModelQuotient :=
  Ideal.Quotient.mkₐ ℚ zhaoPreprintModelIdeal

/-- Every model of the preprint laws factors through the quotient. -/
noncomputable def ZhaoPreprintTarget.lift (M : ZhaoPreprintTarget) :
    ZhaoPreprintModelQuotient →ₐ[ℚ] M.R :=
  Ideal.Quotient.liftₐ zhaoPreprintModelIdeal M.character.value fun _ hx =>
    (sInf_le (Set.mem_range_self M) : zhaoPreprintModelIdeal ≤
      RingHom.ker M.character.value.toRingHom) hx

@[simp] theorem ZhaoPreprintTarget.lift_class (M : ZhaoPreprintTarget)
    (x : ShuffleAlgebra.admissibleAlgebra) : M.lift (zhaoPreprintClass x) = M.character.value x :=
  rfl

theorem ZhaoPreprintTarget.lift_unique (M : ZhaoPreprintTarget)
    (f : ZhaoPreprintModelQuotient →ₐ[ℚ] M.R)
    (hf : f.comp zhaoPreprintClass = M.character.value) : f = M.lift := by
  apply AlgHom.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (AlgHom.congr_fun hf x).trans (M.lift_class x).symm

/-- A preprint target generated by its admissible values and satisfying the
universal factorization is isomorphic to the model quotient. -/
noncomputable def ZhaoPreprintTarget.modelQuotientEquiv (M : ZhaoPreprintTarget)
    (hUniversal : ∀ N : ZhaoPreprintTarget, ∃ lift : M.R →ₐ[ℚ] N.R,
      lift.comp M.character.value = N.character.value)
    (hSurj : Function.Surjective M.character.value) :
    ZhaoPreprintModelQuotient ≃ₐ[ℚ] M.R := by
  have hker : RingHom.ker M.character.value.toRingHom = zhaoPreprintModelIdeal := by
    apply le_antisymm
    · apply le_sInf
      rintro I ⟨N, rfl⟩ x hx
      obtain ⟨lift, hlift⟩ := hUniversal N
      have he := AlgHom.congr_fun hlift x
      change lift (M.character.value x) = N.character.value x at he
      change M.character.value x = 0 at hx
      change N.character.value x = 0
      rw [← he, hx, map_zero]
    · exact sInf_le (Set.mem_range_self M)
  exact (Ideal.quotientEquivAlgOfEq ℚ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hSurj)

theorem weightEightPreprintCharacter_distribution :
    weightEightPreprintCharacter.value ⟨distributionDifference, distribution_in_admissibleSpace⟩ =
      TrivSqZeroExt.inr (-1020 : ℚ) :=
  dualCharacter_distribution

theorem zhaoPreprintClass_distribution_ne_zero :
    zhaoPreprintClass ⟨distributionDifference, distribution_in_admissibleSpace⟩ ≠ 0 := by
  let M : ZhaoPreprintTarget := { R := Dual, character := weightEightPreprintCharacter }
  intro h
  have he := M.lift_class ⟨distributionDifference, distribution_in_admissibleSpace⟩
  rw [h, map_zero] at he
  exact dualCharacter_distribution_ne_zero he.symm

end Zlobin2
