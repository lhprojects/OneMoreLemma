import OML.Zlobin2.Ideal
import OML.Zlobin2.Distribution

import OML.Zlobin2.Regularization
import OML.Zlobin2.FiniteCoordinates
import OML.Zlobin2.ModularRank
import OML.Zlobin2.ShuffleAlgebra
import OML.Zlobin2.PresentationEquivalence
import OML.Zlobin2.DistributionComparison
import OML.Zlobin2.SelectedCoordinateBounds
import OML.Zlobin2.LowerCoordinates
import OML.Zlobin2.FiniteDistribution
import OML.Zlobin2.CutoffChains
import OML.Zlobin2.IntegralWords
import OML.Zlobin2.AbelRate
import OML.Zlobin2.WeightElevenSimplex
import OML.Zlobin2.WeightElevenSeparator
import OML.Zlobin2.WeightElevenProducts
import OML.Zlobin2.ZhaoStandardModel
import OML.Zlobin2.ZhaoStandardProperty
import OML.Zlobin2.ZhaoPreprintModel
import OML.Zlobin2.StuffleComparisonIdeals
import OML.Zlobin2.ShuffleRegularizationAlgebra
namespace Zlobin2

open Filter
open scoped Topology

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

/-- The four outer-cutoff limits alone determine the value of the counterexample
for any rational-linear evaluation on the admissible words. -/
theorem zlobin_conjecture_two_false_of_outer_cutoff (Z : admissibleSpace →ₗ[ℚ] ℝ)
    (hZ : ∀ s t (h : basis (distributionWord s t) ∈ admissibleSpace),
      Filter.Tendsto (fun N => ∑ p ∈ orderedPairsThrough N, summand62 s t p.val)
        Filter.atTop (nhds (Z ⟨basis (distributionWord s t), h⟩))) :
    ∃ r : admissibleSpace, Z r = 0 ∧ (r : WordSpace) ∉ doubleShuffleIdeal := by
  apply zlobin_conjecture_two_false Z
  intro s t h
  exact tendsto_nhds_unique (hZ s t h) (tendsto_value62_outer_cutoff s t)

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

/-- Linear evaluation by the manuscript's increasing outer cutoff on the empty
word and all admissible words. -/
noncomputable def outerWordEvaluation : WordSpace →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun w =>
    match decodeFrom false 0 w with | some u => outerCutoffValue u | none => 0

@[simp] theorem outerWordEvaluation_encode (u : List Block) :
    outerWordEvaluation (basis (encode u)) = outerCutoffValue u := by
  simp [outerWordEvaluation, basis, decode_encodeFrom]

theorem outerWordEvaluation_distribution : outerWordEvaluation distributionDifference = 0 := by
  apply evaluation_distribution
  intro s t
  simp [distributionWord]

open scoped ShuffleAlgebra in
theorem weightEight_preprintModel_counterexample :
    outerWordEvaluation distributionDifference = 0 ∧
      zhaoPreprintClass ⟨distributionDifference, distribution_in_admissibleSpace⟩ ≠ 0 :=
  ⟨outerWordEvaluation_distribution, zhaoPreprintClass_distribution_ne_zero⟩

open scoped ShuffleAlgebra in
/-- The two preprint universal properties give the same obstruction through their
factorization for the square-zero model. -/
theorem zhaoPreprint_not_injective_of_universal
    {U K : Type*} [CommRing U] [Algebra ℚ U] [CommRing K] [Algebra ℚ K]
    (canonical : ShuffleAlgebra.admissibleAlgebra →ₐ[ℚ] U) (numerical : U →ₐ[ℚ] K)
    (mapReal : ℝ →ₐ[ℚ] K)
    (hUniversal : ∀ F : ZhaoPreprintCharacter Dual,
      ∃ lift : U →ₐ[ℚ] Dual, lift.comp canonical = F.value)
    (hNumerical : ∀ x : ShuffleAlgebra.admissibleAlgebra,
      numerical (canonical x) = mapReal (outerWordEvaluation x.val)) :
    ¬ Function.Injective numerical := by
  let r : ShuffleAlgebra.admissibleAlgebra :=
    ⟨distributionDifference, distribution_in_admissibleSpace⟩
  obtain ⟨lift, hlift⟩ := hUniversal weightEightPreprintCharacter
  intro hInj
  have hz : numerical (canonical r) = 0 := by
    rw [hNumerical]
    change mapReal (outerWordEvaluation distributionDifference) = 0
    rw [outerWordEvaluation_distribution, map_zero]
  have hr : canonical r = 0 := hInj (by simpa using hz)
  have he := AlgHom.congr_fun hlift r
  change lift (canonical r) = dualCharacter distributionDifference at he
  rw [hr, map_zero] at he
  exact dualCharacter_distribution_ne_zero he.symm

theorem tendsto_iteratedWordIntegral_evaluation (w : Word) (hw : AdmissibleWord w) :
    Tendsto (iteratedWordIntegral w) (𝓝[<] (1 : ℝ)) (nhds (outerWordEvaluation (basis w))) := by
  obtain ⟨u, hu, rfl⟩ := (admissible_iff_encoded w).mp hw
  simpa only [outerWordEvaluation_encode] using tendsto_iteratedWordIntegral u (.inr hu)

private theorem tendsto_list_sum_at_endpoint {α : Type*} (xs : List α) (f : α → ℝ → ℝ)
    (g : α → ℝ) (h : ∀ x ∈ xs, Tendsto (f x) (𝓝[<] (1 : ℝ)) (nhds (g x))) :
    Tendsto (fun t => (xs.map fun x => f x t).sum) (𝓝[<] (1 : ℝ)) (nhds ((xs.map g).sum)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x (by simp)).add (ih (fun y hy => h y (by simp [hy])))

/-- Evaluation at the endpoint satisfies the shuffle identity for two
admissible words. The finite-endpoint integral identity supplies the limit. -/
theorem outerWordEvaluation_shuffle (u v : Word) (hu : AdmissibleWord u) (hv : AdmissibleWord v) :
    outerWordEvaluation (wordSum (shuffle u v)) =
      outerWordEvaluation (basis u) * outerWordEvaluation (basis v) := by
  have hl := tendsto_list_sum_at_endpoint (shuffle u v) iteratedWordIntegral
    (fun w => outerWordEvaluation (basis w)) (fun w hw =>
      tendsto_iteratedWordIntegral_evaluation w
        ((admissible_shuffle_word u v w (.inr hu) (.inr hv) hw).resolve_left (by
          intro he
          have hlen := shuffle_length u v w hw
          rw [he, List.length_nil] at hlen
          cases hu.1 <;> simp_all <;> omega)))
  have hr := (tendsto_iteratedWordIntegral_evaluation u hu).mul (tendsto_iteratedWordIntegral_evaluation v hv)
  have he : (fun t => ((shuffle u v).map fun w => iteratedWordIntegral w t).sum) =ᶠ[𝓝[<] (1 : ℝ)]
      fun t => iteratedWordIntegral u t * iteratedWordIntegral v t := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact iteratedWordIntegral_shuffle _ _ (.inr hu.1) (.inr hv.1) ht.1.le ht.2
  rw [wordSum, map_list_sum, List.map_map]
  exact tendsto_nhds_unique (hl.congr' he) hr

theorem outerWordEvaluation_finiteComparison (u v : List Block)
    (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) :
    outerWordEvaluation (comparison u v) = 0 := by
  rw [comparison, map_sub, outerWordEvaluation_shuffle _ _ ((admissible_encode_iff u).mpr hu)
    ((admissible_encode_iff v).mpr hv)]
  simp only [wordSum, map_list_sum, List.map_map, Function.comp_def, outerWordEvaluation_encode]
  exact sub_eq_zero.mpr (outerCutoffValue_stuffle u v hu hv)

noncomputable def interiorWordEvaluation (t : ℝ) : WordSpace →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun w => wordPowerSeries w t

@[simp] theorem interiorWordEvaluation_basis (t : ℝ) (w : Word) :
    interiorWordEvaluation t (basis w) = wordPowerSeries w t := by
  simp [interiorWordEvaluation, basis]

private theorem tendsto_interiorWordEvaluation (p : WordSpace) (hp : p ∈ admissibleSpace) :
    Tendsto (fun t => interiorWordEvaluation t p) (𝓝[<] (1 : ℝ)) (nhds (outerWordEvaluation p)) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    rcases hw with rfl | hw
    · have h₁ (t : ℝ) : interiorWordEvaluation t (basis []) = 1 := by
        simp only [interiorWordEvaluation_basis, wordPowerSeries_nil]
      have h₂ : outerWordEvaluation (basis []) = 1 := by
        simpa only [encode, encodeFrom, outerCutoffValue_nil] using outerWordEvaluation_encode []
      simp only [h₁, h₂]
      exact tendsto_const_nhds
    · obtain ⟨u, hu, rfl⟩ := (admissible_iff_encoded w).mp hw
      have h₁ (t : ℝ) : interiorWordEvaluation t (basis (encode u)) = outerPowerSeries t u := by
        simp only [interiorWordEvaluation_basis, wordPowerSeries_encode]
      simpa only [h₁, outerWordEvaluation_encode] using tendsto_outerPowerSeries u (.inr hu)
  | zero => simp
  | add p q hp hq ihp ihq => simp only [map_add]; exact ihp.add ihq
  | smul r p hp ih =>
    simp only [map_smul, Rat.smul_def]
    exact ih.const_mul (r : ℝ)

/-- Numerical evaluation also kills the mixed comparison. Its two regularized
interior series have the same divergent term, which cancels before taking the limit. -/
theorem outerWordEvaluation_mixedComparison (u : List Block) (hu : AdmissibleBlocks u) :
    outerWordEvaluation (comparison divergentBlock u) = 0 := by
  have hl := tendsto_interiorWordEvaluation _ (admissible_mixedComparison u hu)
  have hst := tendsto_harmonic_stuffle_remainder u hu
  have hsh := tendsto_log_mul_outerPowerSeries_error u (.inr hu)
  have hlim := hst.sub hsh
  rw [sub_self] at hlim
  apply tendsto_nhds_unique hl
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hsmall : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hword : encode divergentBlock = [.sign false] := rfl
  have hsh' := wordPowerSeries_shuffle (encode divergentBlock) (encode u)
    (.inr (hword ▸ EndsInSign.last false))
    (.inr (((admissible_encode_iff u).mpr hu).1)) ht.1.le ht.2
  rw [wordPowerSeries_encode, wordPowerSeries_encode, outerPowerSeries_harmonic t hsmall] at hsh'
  simp only [comparison, map_sub, wordSum, map_list_sum, List.map_map, interiorWordEvaluation_basis,
    Function.comp_def, wordPowerSeries_encode, divergentBlock] at hsh' ⊢
  rw [hsh']
  ring

/-- A statement of Zlobin's counterexample using the cutoff evaluation on the
entire admissible space. -/
theorem outerEvaluation_kernel_ne_ideal :
    LinearMap.ker (outerWordEvaluation.domRestrict admissibleSpace) ≠
      doubleShuffleIdeal.comap admissibleSpace.subtype := by
  intro heq
  let r : admissibleSpace := ⟨distributionDifference, distribution_in_admissibleSpace⟩
  have hr : r ∈ LinearMap.ker (outerWordEvaluation.domRestrict admissibleSpace) :=
    outerWordEvaluation_distribution
  have hm : r ∈ doubleShuffleIdeal.comap admissibleSpace.subtype := heq ▸ hr
  exact distribution_outside_ideal hm

private theorem outerWordEvaluation_shuffleProduct (x y : WordSpace)
    (hx : x ∈ admissibleSpace) (hy : y ∈ admissibleSpace) :
    outerWordEvaluation (shuffleProduct x y) = outerWordEvaluation x * outerWordEvaluation y := by
  refine Submodule.span_induction₂ (p := fun x y _ _ =>
    outerWordEvaluation (shuffleProduct x y) = outerWordEvaluation x * outerWordEvaluation y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · intro x y hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have hunit : outerWordEvaluation (basis []) = 1 := by
      simpa only [encode, encodeFrom, outerCutoffValue_nil] using outerWordEvaluation_encode []
    rcases hu with rfl | hu
    · simp [shuffleProduct_basis, products, wordSum, hunit]
    rcases hv with rfl | hv
    · simp [hunit]
    rw [shuffleProduct_basis]
    exact outerWordEvaluation_shuffle u v hu hv
  · intro y hy
    simp
  · intro x hx
    simp
  · intro x y z hx hy hz h₁ h₂
    simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  · intro x y z hx hy hz h₁ h₂
    simp only [map_add, h₁, h₂, mul_add]
  · intro c x y hx hy h
    simp only [map_smul, LinearMap.smul_apply, h, smul_mul_assoc]
  · intro c x y hx hy h
    simp only [map_smul, h, mul_smul_comm]

open ShuffleAlgebra in
noncomputable def outerAdmissibleEvaluation : admissibleAlgebra →ₐ[ℚ] ℝ :=
  AlgHom.ofLinearMap (outerWordEvaluation.domRestrict admissibleSpace) (by
    change outerWordEvaluation (basis []) = 1
    simpa only [encode, encodeFrom, outerCutoffValue_nil] using outerWordEvaluation_encode [])
    (fun x y => outerWordEvaluation_shuffleProduct x.val y.val x.property y.property)

open ShuffleAlgebra in
/-- The contracted ideal is contained in the kernel of the outer-cutoff
evaluation, by the finite comparisons, the mixed limit, and contraction. -/
theorem doubleShuffleIdeal_comap_le_outerEvaluation_kernel :
    doubleShuffleIdeal.comap admissibleSpace.subtype ≤
      LinearMap.ker (outerWordEvaluation.domRestrict admissibleSpace) := by
  have hkill : admissibleIdeal ≤ RingHom.ker outerAdmissibleEvaluation.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    change outerWordEvaluation p.val = 0
    rcases hp with ⟨u, v, hu, hv, hp⟩ | ⟨v, hv, hp⟩
    · rw [hp]
      exact outerWordEvaluation_finiteComparison u v hu hv
    · rw [hp]
      exact outerWordEvaluation_mixedComparison v hv
  intro p hp
  change p.val ∈ doubleShuffleIdeal at hp
  rw [← fullIdeal_eq_doubleShuffleIdeal] at hp
  have hm : p ∈ fullIdeal.comap admissibleAlgebra.val := hp
  rw [fullIdeal_contraction] at hm
  exact hkill hm

/-- The strict containment asserted in Theorem 1 of the manuscript. -/
theorem doubleShuffleIdeal_comap_lt_outerEvaluation_kernel :
    doubleShuffleIdeal.comap admissibleSpace.subtype <
      LinearMap.ker (outerWordEvaluation.domRestrict admissibleSpace) :=
  lt_of_le_of_ne doubleShuffleIdeal_comap_le_outerEvaluation_kernel outerEvaluation_kernel_ne_ideal.symm

/-- The weight-eight distribution difference and its integer-valued separator,
together with the strict containment for the manuscript's numerical evaluation. -/
theorem weightEight_counterexample_for_outerEvaluation :
    distributionDifference ∈ admissibleSpace ∧ outerWordEvaluation distributionDifference = 0 ∧
      (∃ f : WordSpace →ₗ[ℚ] ℚ,
        (∀ w, ∃ c : ℤ, f (basis w) = c) ∧
        (∀ p ∈ doubleShuffleIdeal, f p = 0) ∧ f distributionDifference = -1020) ∧
      doubleShuffleIdeal.comap admissibleSpace.subtype <
        LinearMap.ker (outerWordEvaluation.domRestrict admissibleSpace) := by
  refine ⟨distribution_in_admissibleSpace, outerWordEvaluation_distribution,
    ⟨separatorValue, ?_, separator_ideal, separator_distribution⟩,
    doubleShuffleIdeal_comap_lt_outerEvaluation_kernel⟩
  intro w
  exact ⟨coefficient (w.map eraseSign), by simp [separatorValue, liftWord, basis]⟩

/-- The two sides of the six-term identity are evaluated in the same cutoff
model as the weight-eight comparison. -/
theorem outerWordEvaluation_dualityDifference :
    outerWordEvaluation dualityDifference =
      (outerCutoffValue (dualityLeftBlocks true) - outerCutoffValue (dualityLeftBlocks false)) -
      (outerCutoffValue (dualityRightBlocks false false) - outerCutoffValue (dualityRightBlocks false true) -
        outerCutoffValue (dualityRightBlocks true false) + outerCutoffValue (dualityRightBlocks true true)) := by
  simp only [dualityDifference, dualityLeft, dualityRight, map_sub, map_add, outerWordEvaluation_encode]

/-- The reversal identity vanishes under the real evaluation of admissible words. -/
theorem outerWordEvaluation_dualityDifference_eq_zero :
    outerWordEvaluation dualityDifference = 0 := by
  rw [outerWordEvaluation_dualityDifference, weightEleven_sixTerm_identity, sub_self]

/-- The weight-eleven difference vanishes numerically and its pairing with F is nonzero. -/
theorem weightEleven_evaluation_and_pairing :
    outerWordEvaluation dualityDifference = 0 ∧
      weightElevenPairing dualityDifference = 57316 :=
  ⟨outerWordEvaluation_dualityDifference_eq_zero, weightElevenPairing_difference⟩

open scoped ShuffleAlgebra in
/-- Zhao's universal factorization property for the dual-number target forces
noninjectivity of any compatible numerical specialization. -/
theorem zhaoStandard_not_injective_of_universal
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing)
    {U : Type*} [CommRing U] [Algebra ℚ U]
    {K : Type*} [CommRing K] [Algebra ℚ K]
    (standard : ShuffleAlgebra.admissibleAlgebra →ₐ[ℚ] U) (numerical : U →ₐ[ℚ] K)
    (realMap : ℝ →ₐ[ℚ] K)
    (hUniversal : ∀ f : ZhaoLevelTwoStandardCharacter Dual,
      ∃ lift : U →ₐ[ℚ] Dual, lift.comp standard = f.value)
    (hNumerical : ∀ x : ShuffleAlgebra.admissibleAlgebra,
      numerical (standard x) = realMap (outerWordEvaluation x.val)) : ¬ Function.Injective numerical := by
  let r : ShuffleAlgebra.admissibleAlgebra := ⟨dualityDifference, dualityDifference_mem_admissibleSpace⟩
  obtain ⟨lift, hlift⟩ := hUniversal (weightElevenStandardCharacterOfVanishing hs ht)
  intro hInj
  have hz : numerical (standard r) = 0 := by
    rw [hNumerical]
    change realMap (outerWordEvaluation dualityDifference) = 0
    rw [outerWordEvaluation_dualityDifference_eq_zero, map_zero]
  have hr : standard r = 0 := hInj (by simpa using hz)
  have he := AlgHom.congr_fun hlift r
  change lift (standard r) = weightElevenCharacter dualityDifference at he
  rw [hr, map_zero] at he
  exact weightElevenCharacter_difference_ne_zero he.symm

open scoped ShuffleAlgebra in
theorem dualityDifference_class_ne_zero_of_vanishing
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing) :
    zhaoStandardModelClass ⟨dualityDifference, dualityDifference_mem_admissibleSpace⟩ ≠ 0 := by
  let M := ZhaoLevelTwoTarget.ofCharacter (weightElevenStandardCharacterOfVanishing hs ht)
  let r : ShuffleAlgebra.admissibleAlgebra := ⟨dualityDifference, dualityDifference_mem_admissibleSpace⟩
  intro h
  have hv := M.lift_class r
  change zhaoStandardModelClass r = 0 at h
  rw [h, map_zero] at hv
  exact weightElevenCharacter_difference_ne_zero hv.symm

theorem dualityDifference_class_ne_zero_of_checks
    (hs : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (ht : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true) :
    zhaoStandardModelClass ⟨dualityDifference, dualityDifference_mem_admissibleSpace⟩ ≠ 0 :=
  dualityDifference_class_ne_zero_of_vanishing
    (weightEleven_shuffle_of_short_checks hs) (weightEleven_stuffle_of_short_checks ht)

end Zlobin2
