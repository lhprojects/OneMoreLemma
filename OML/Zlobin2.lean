import OML.Zlobin2.Ideal
import OML.Zlobin2.Distribution

import OML.Zlobin2.Regularization
namespace Zlobin2

/-- The rational-linear extension of the signed series from admissible words.
The value assigned on words without a block encoding is immaterial on the admissible space. -/
noncomputable def wordEvaluation : WordSpace →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun w =>
    match decodeFrom false 0 w with | some u => blockValue u | none => 0

@[simp] theorem wordEvaluation_encode (u : List Block) :
    wordEvaluation (basis (encode u)) = blockValue u := by
  simp [wordEvaluation, basis, decode_encodeFrom]

@[simp] theorem wordEvaluation_distributionWord (s t : Bool) :
    wordEvaluation (basis (distributionWord s t)) = value62 s t := by
  simp [distributionWord]

/-- Every evaluation that agrees with the four alternating series vanishes on the difference. -/
theorem evaluation_distribution (Z : WordSpace →ₗ[ℚ] ℝ)
    (hZ : ∀ s t, Z (basis (distributionWord s t)) = value62 s t) :
    Z distributionDifference = 0 := by
  rw [distributionDifference, map_sub, map_smul, wordSum, map_list_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hZ]
  norm_num [Rat.smul_def]
  convert distribution_series using 1; ring

/-- Zlobin's second conjecture fails on the distribution difference for (6,2). -/
theorem weightEight_counterexample :
    distributionDifference ∈ admissibleSpace ∧
      wordEvaluation distributionDifference = 0 ∧
      distributionDifference ∉ doubleShuffleIdeal :=
  ⟨distribution_in_admissibleSpace, evaluation_distribution _ wordEvaluation_distributionWord,
    distribution_outside_ideal⟩

/-- On admissible words, any rational-linear extension of the specified four series
has a kernel different from the intersection with the full shuffle ideal. -/
theorem zlobin_conjecture_two_false (Z : admissibleSpace →ₗ[ℚ] ℝ)
    (hZ : ∀ s t (h : basis (distributionWord s t) ∈ admissibleSpace),
      Z ⟨basis (distributionWord s t), h⟩ = value62 s t) :
    ∃ r : admissibleSpace, Z r = 0 ∧ (r : WordSpace) ∉ doubleShuffleIdeal := by
  have hb (s t : Bool) : basis (distributionWord s t) ∈ admissibleSpace :=
    Submodule.subset_span ⟨_, Or.inr ((admissible_encode_iff _).mpr (by
      simp [AdmissibleBlocks])), rfl⟩
  let w (s t : Bool) : admissibleSpace := ⟨_, hb s t⟩
  refine ⟨w false false - (64 : ℚ) •
    (w false false + (w false true + (w true false + w true true))), ?_, ?_⟩
  · simp only [map_sub, map_smul, map_add, w, hZ]
    norm_num [Rat.smul_def]
    convert distribution_series using 1; ring
  · simpa [distributionDifference, wordSum, w] using distribution_outside_ideal

/-- The proposed equality on the admissible subspace fails for the word-series evaluation. -/
theorem evaluation_kernel_ne_ideal :
    LinearMap.ker (wordEvaluation.domRestrict admissibleSpace) ≠
      doubleShuffleIdeal.comap admissibleSpace.subtype := by
  intro heq
  let r : admissibleSpace := ⟨distributionDifference, distribution_in_admissibleSpace⟩
  have hr : r ∈ LinearMap.ker (wordEvaluation.domRestrict admissibleSpace) :=
    weightEight_counterexample.2.1
  have : r ∈ doubleShuffleIdeal.comap admissibleSpace.subtype := heq ▸ hr
  exact distribution_outside_ideal this

/-- The dual-number value survives the canonical regularized relations while the real
series evaluation vanishes. -/
theorem zhao_distribution_counterexample :
    wordEvaluation distributionDifference = 0 ∧
      dualCharacter distributionDifference = TrivSqZeroExt.inr (-1020 : ℚ) ∧
      dualCharacter distributionDifference ≠ 0 :=
  ⟨weightEight_counterexample.2.1, dualCharacter_distribution, dualCharacter_distribution_ne_zero⟩

end Zlobin2
