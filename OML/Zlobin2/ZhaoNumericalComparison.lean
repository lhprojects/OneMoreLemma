import OML.Zlobin2.ZhaoVerifiedSpecialization
import OML.Zlobin2.PureStuffleNewton
import Mathlib.RingTheory.PowerSeries.Derivative

namespace Zlobin2

open Polynomial
open scoped ShuffleAlgebra StuffleAlgebra

private abbrev b : Block := (0, false)

private noncomputable def normalizedStuffleHom : StuffleAlgebra.Space →ₐ[ℚ] ℝ :=
  (Polynomial.eval₂AlgHom (AlgHom.id ℚ ℝ) 0 (fun _ => Commute.zero_right _)).comp
    numericalStufflePolynomial

private noncomputable def depthOneSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => (-1 : ℝ) ^ n * normalizedStuffleWord [(n, false)]

private noncomputable def pureConstantSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => normalizedStuffleWord (List.replicate n b)

private noncomputable def correctionExponent : PowerSeries ℝ :=
  PowerSeries.mk fun n => if 2 ≤ n then
    algebraMap ℚ ℝ (((-1 : ℚ) ^ n) / n) * numericalNormalizedShuffle (basis (encode [(n - 1, false)]))
    else 0

private noncomputable def correctionSeries : PowerSeries ℝ :=
  zhaoRegularizationSeries (fun w => numericalNormalizedShuffle (basis w))

private theorem normalizedDepthOne_eq (j : ℕ) (hj : 0 < j) :
    numericalNormalizedShuffle (basis (encode [(j, false)])) = normalizedStuffleWord [(j, false)] := by
  have ha : AdmissibleBlocks [(j, false)] := by simp [AdmissibleBlocks, hj.ne']
  let x : StuffleAlgebra.admissibleAlgebra :=
    ⟨StuffleAlgebra.word [(j, false)], StuffleAlgebra.word_mem_admissible _ (.inr ha)⟩
  let y : ShuffleAlgebra.admissibleAlgebra :=
    ⟨basis (encode [(j, false)]), Submodule.subset_span
      ⟨_, .inr ((admissible_encode_iff _).mpr ha), rfl⟩⟩
  change numericalNormalizedShuffle y.val = (numericalStufflePolynomial x.val).eval 0
  rw [numericalNormalizedShuffle_admissible, numericalStufflePolynomial_admissible, eval_C]
  exact (congrArg outerWordEvaluation (StuffleAlgebra.encodeLinear_word [(j, false)])).symm

private theorem normalizedStuffleWord_nil : normalizedStuffleWord [] = 1 := by
  change normalizedStuffleHom 1 = 1
  exact normalizedStuffleHom.map_one

private theorem normalizedStuffleWord_divergent : normalizedStuffleWord [b] = 0 := by
  simp [normalizedStuffleWord]

private theorem pureConstantSeries_derivative :
    PowerSeries.derivative pureConstantSeries = depthOneSeries * pureConstantSeries := by
  apply PowerSeries.ext
  intro n
  have h := congrArg normalizedStuffleHom (StuffleAlgebra.pure_stuffle_newton n)
  simp only [map_sum, map_smul, map_mul, Rat.smul_def, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast] at h
  change (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j *
      (normalizedStuffleWord [(j, false)] * normalizedStuffleWord (List.replicate (n - j) b))) =
    ((n + 1 : ℕ) : ℝ) * normalizedStuffleWord (List.replicate (n + 1) b) at h
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [pureConstantSeries, depthOneSeries, PowerSeries.coeff_mk]
  simpa only [Nat.cast_succ, mul_assoc, mul_comm, mul_left_comm] using h.symm

private theorem correctionExponent_derivative :
    PowerSeries.derivative correctionExponent = -depthOneSeries := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [correctionExponent, depthOneSeries, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [normalizedStuffleWord_divergent]
  | succ n =>
    have hn : 2 ≤ n + 1 + 1 := by omega
    have hn' : 0 < n + 1 := by omega
    rw [ite_eq_left hn, Nat.add_sub_cancel, normalizedDepthOne_eq _ hn']
    rw [map_div₀, map_pow, map_neg, map_one, map_natCast]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    have hpos : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp

private theorem correctionExponent_constantCoeff : correctionExponent.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [correctionExponent]

private theorem correctionSeries_derivative :
    PowerSeries.derivative correctionSeries = correctionSeries * (-depthOneSeries) := by
  have hE : PowerSeries.HasSubst correctionExponent :=
    PowerSeries.HasSubst.of_constantCoeff_zero correctionExponent_constantCoeff
  change PowerSeries.derivative ((PowerSeries.exp ℝ).subst correctionExponent) = _
  rw [PowerSeries.derivative_subst hE, PowerSeries.derivative_exp, correctionExponent_derivative]
  rfl

/-- In the generating series for pure divergent runs, the normalized stuffle
constants multiply the correction series to one. -/
theorem pureConstantSeries_times_correction : correctionSeries * pureConstantSeries = 1 := by
  let : IsAddTorsionFree ℝ := .of_module_rat _
  apply PowerSeries.derivative.ext
  · rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, pureConstantSeries_derivative,
      correctionSeries_derivative, PowerSeries.derivative.map_one_eq_zero]
    ring
  · have hE : MvPowerSeries.constantCoeff correctionExponent = 0 := correctionExponent_constantCoeff
    change MvPowerSeries.constantCoeff (((PowerSeries.exp ℝ).subst correctionExponent) * pureConstantSeries) = _
    rw [map_mul, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hE]
    change algebraMap ℝ ℝ (PowerSeries.constantCoeff (PowerSeries.exp ℝ)) *
      PowerSeries.constantCoeff pureConstantSeries = PowerSeries.constantCoeff (1 : PowerSeries ℝ)
    rw [PowerSeries.constantCoeff_exp, map_one, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [pureConstantSeries, normalizedStuffleWord_nil]

private noncomputable def parameterSeries : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n => C (factorialScale ℝ n) * X ^ n

private theorem deletedValue_replicate {α A : Type*} [DecidableEq α] [CommRing A]
    (a : α) (χ : List α → A)
    {j n : ℕ} (hj : j ≤ n) :
    deletedValue a χ j (List.replicate n a) = χ (List.replicate (n - j) a) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n => simpa [List.replicate_succ, deletedValue] using ih (Nat.le_of_succ_le_succ hj)

private theorem numericalStufflePure_coefficient (n : ℕ) :
    numericalStufflePure n =
      PowerSeries.coeff n (parameterSeries * PowerSeries.map C pureConstantSeries) := by
  rw [numericalStufflePure, numericalStufflePolynomial_eq_deletion, polynomialExtension,
    List.length_replicate, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [deletedValue_replicate b _ hj']
  simp only [parameterSeries, pureConstantSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    ← C_mul_X_pow_eq_monomial, map_mul]
  ring

private theorem zhaoRho_parameterSeries (n : ℕ) :
    zhaoRho correctionSeries (PowerSeries.coeff n parameterSeries) =
      PowerSeries.coeff n (PowerSeries.map C correctionSeries * parameterSeries) := by
  simpa only [parameterSeries, PowerSeries.coeff_mk, factorialScale] using
    zhaoRho_expCoefficients correctionSeries n

private theorem zhaoRho_numericalStufflePure (n : ℕ) :
    zhaoRho correctionSeries (numericalStufflePure n) = PowerSeries.coeff n parameterSeries := by
  let A := correctionSeries
  let K := PowerSeries.map C pureConstantSeries
  let E := parameterSeries
  have h : PowerSeries.map C A * K = 1 := by
    change PowerSeries.map C A * PowerSeries.map C pureConstantSeries = _
    rw [← map_mul, pureConstantSeries_times_correction, map_one]
  have hl : zhaoRho A (PowerSeries.coeff n (E * K)) =
      PowerSeries.coeff n ((PowerSeries.map C A * E) * K) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    rw [← zhaoRhoLinear_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have he (f : ℝ[X]) : f * PowerSeries.coeff p.2 K =
        PowerSeries.coeff p.2 pureConstantSeries • f := by
      rw [← C_mul', mul_comm f]
      simp [K]
    rw [he, map_smul, zhaoRhoLinear_apply, zhaoRho_parameterSeries, ← he]
  rw [numericalStufflePure_coefficient]
  change zhaoRho A (PowerSeries.coeff n (E * K)) = _
  rw [hl, mul_comm (PowerSeries.map C A) E, mul_assoc, h, mul_one]

private theorem shuffle_positive_run (n : ℕ) :
    shuffle [positiveLetter] (List.replicate n positiveLetter) =
      List.replicate (n + 1) (List.replicate (n + 1) positiveLetter) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, shuffle_singleton_cons, ih, List.map_replicate]

private theorem normalizedShuffle_pure_succ (n : ℕ) :
    numericalNormalizedShuffle (basis (List.replicate (n + 1) positiveLetter)) = 0 := by
  have h := numericalNormalizedShuffle.map_mul (basis [positiveLetter])
    (basis (List.replicate n positiveLetter))
  change numericalNormalizedShuffle (shuffleProduct (basis [positiveLetter])
      (basis (List.replicate n positiveLetter))) =
    numericalNormalizedShuffle (basis [positiveLetter]) *
      numericalNormalizedShuffle (basis (List.replicate n positiveLetter)) at h
  simp only [shuffleProduct_basis, shuffle_positive_run, numericalNormalizedShuffle_positive,
    zero_mul, wordSum, List.map_replicate, List.sum_replicate] at h
  let : IsAddTorsionFree ℝ := .of_module_rat _
  exact (smul_right_inj (Nat.succ_ne_zero n)).mp (by simpa using h)

private theorem numericalShuffle_pure (n : ℕ) :
    numericalShufflePolynomial (basis (List.replicate n positiveLetter)) =
      PowerSeries.coeff n parameterSeries := by
  rw [numericalShufflePolynomial_eq_deletion, polynomialExtension, List.length_replicate,
    Finset.sum_eq_single n]
  · rw [deletedValue_replicate positiveLetter _ le_rfl, Nat.sub_self, List.replicate_zero]
    have hunit : numericalNormalizedShuffle (basis []) = 1 := numericalNormalizedShuffle.map_one
    simp [hunit, parameterSeries, C_mul_X_pow_eq_monomial]
  · intro j hj hne
    have hj' : j < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hne
    rw [deletedValue_replicate positiveLetter _ hj'.le]
    have hpos : n - j = (n - (j + 1)) + 1 := by omega
    rw [hpos, normalizedShuffle_pure_succ, mul_zero, monomial_zero_right]
  · simp

/-- Zhao's numerical comparison, obtained from the generating series for the
pure divergent runs and the two cutoff limits. -/
theorem numericalZhaoComparison : NumericalZhaoComparison := by
  apply numericalZhaoComparison_of_pure
  intro n
  exact (numericalShuffle_pure n).trans (zhaoRho_numericalStufflePure n).symm

/-- The numerical specialization of the quotient for the preprint relations. -/
noncomputable def zhaoPreprintNumerical : ZhaoPreprintModelQuotient →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (preprintNumericalSpecialization numericalZhaoComparison)

@[simp] theorem zhaoPreprintNumerical_class (x : ShuffleAlgebra.admissibleAlgebra) :
    zhaoPreprintNumerical (zhaoPreprintClass x) = (outerWordEvaluation x.val : ℂ) := by
  simp [zhaoPreprintNumerical]

/-- The distribution difference is a nonzero class with zero numerical value
for the level-two preprint relations. -/
theorem zhaoPreprint_numerical_counterexample :
    let r := zhaoPreprintClass ⟨distributionDifference, distribution_in_admissibleSpace⟩
    r ≠ 0 ∧ zhaoPreprintNumerical r = 0 := by
  exact ⟨zhaoPreprintClass_distribution_ne_zero, by simp [outerWordEvaluation_distribution]⟩

theorem zhaoPreprint_numerical_not_injective : ¬ Function.Injective zhaoPreprintNumerical := by
  intro h
  exact preprintNumericalSpecialization_not_injective numericalZhaoComparison
    (fun _ _ he => h (congrArg (IsScalarTower.toAlgHom ℚ ℝ ℂ) he))

/-- The complex numerical specialization of the quotient for the journal
standard relations, including regularized distribution. -/
noncomputable def zhaoStandardNumerical : ZhaoStandardModelQuotient →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp
    (standardNumericalSpecialization numericalZhaoComparison numericalZhaoDistribution)

@[simp] theorem zhaoStandardNumerical_class (x : ShuffleAlgebra.admissibleAlgebra) :
    zhaoStandardNumerical (zhaoStandardModelClass x) = (outerWordEvaluation x.val : ℂ) := by
  simp [zhaoStandardNumerical]

/-- The weight-eleven duality difference has a nonzero class in the standard
quotient and belongs to the kernel of its complex numerical specialization. -/
theorem zhaoStandard_numerical_counterexample :
    let r := zhaoStandardModelClass ⟨dualityDifference, dualityDifference_mem_admissibleSpace⟩
    r ≠ 0 ∧ zhaoStandardNumerical r = 0 := by
  exact ⟨dualityDifference_class_ne_zero_of_vanishing weightEleven_shuffle_vanishes_structural weightEleven_stuffle_vanishes_structural,
    by simp [outerWordEvaluation_dualityDifference_eq_zero]⟩

theorem zhaoStandard_numerical_not_injective : ¬ Function.Injective zhaoStandardNumerical :=
  zhaoStandardComplexSpecialization_of_comparison numericalZhaoComparison
    weightEleven_shuffle_vanishes_structural weightEleven_stuffle_vanishes_structural

end Zlobin2
