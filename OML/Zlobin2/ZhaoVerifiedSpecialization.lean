import OML.Zlobin2.ZhaoNumericalDistribution
import OML.Zlobin2.NumericalStuffleAsymptotic
import OML.Zlobin2.WeightElevenProductChecks

namespace Zlobin2

open scoped ShuffleAlgebra

/-- It suffices to check Zhao's correction operator on pure divergent runs. -/
def ZhaoPureComparison : Prop :=
  ∀ n : ℕ, numericalShufflePolynomial (basis (List.replicate n positiveLetter)) =
    zhaoRho (zhaoRegularizationSeries (fun w => numericalNormalizedShuffle (basis w)))
      (numericalStufflePure n)

/-- The preprint-model specialization is noninjective under the pure-run
instance of the numerical comparison. -/
theorem zhaoPreprintSpecialization_of_pure_comparison (h : ZhaoPureComparison) :
    ¬ Function.Injective (preprintNumericalSpecialization (numericalZhaoComparison_of_pure h)) :=
  preprintNumericalSpecialization_not_injective (numericalZhaoComparison_of_pure h)

/-- The complex standard-model specialization is noninjective under the pure-run
instance of the numerical comparison. The distribution law and the finite
product checks are discharged in Lean. -/
theorem zhaoStandardSpecialization_of_pure_comparison (h : ZhaoPureComparison) :
    ¬ Function.Injective ((IsScalarTower.toAlgHom ℚ ℝ ℂ).comp
      (standardNumericalSpecialization (numericalZhaoComparison_of_pure h) numericalZhaoDistribution)) :=
  zhaoStandardComplexSpecialization_of_comparison (numericalZhaoComparison_of_pure h)
    weightElevenShuffleChecks weightElevenStuffleChecks

end Zlobin2
