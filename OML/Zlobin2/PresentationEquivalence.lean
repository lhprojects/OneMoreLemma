import OML.Zlobin2.ShufflePolynomial
import OML.Zlobin2.FiniteCoordinates

noncomputable section

namespace Zlobin2

open scoped ShuffleAlgebra
open ShuffleAlgebra

abbrev AdmissibleQuotient := admissibleAlgebra ⧸ admissibleIdeal
abbrev AllShuffleQuotient := Presentation ⧸ presentationIdeal true

private abbrev mkAdmissible := Ideal.Quotient.mkₐ ℚ admissibleIdeal
private abbrev mkAllShuffle := Ideal.Quotient.mkₐ ℚ (presentationIdeal true)

private def IsAdmissibleBasisWord (w : Word) : Prop := w = [] ∨ AdmissibleWord w

private theorem basis_mem_admissibleAlgebra (w : Word) (h : IsAdmissibleBasisWord w) :
    basis w ∈ admissibleAlgebra :=
  Submodule.subset_span ⟨w, h, rfl⟩

private noncomputable def admissibleBasisElement (w : Word) (h : IsAdmissibleBasisWord w) :
    admissibleAlgebra :=
  ⟨basis w, basis_mem_admissibleAlgebra w h⟩

private noncomputable def projectBasis (w : Word) : admissibleAlgebra := by
  classical
  exact if h : IsAdmissibleBasisWord w then admissibleBasisElement w h else 0

private noncomputable def projectWords : WordSpace →ₗ[ℚ] admissibleAlgebra :=
  Finsupp.linearCombination ℚ projectBasis

private theorem projectWords_basis (w : Word) : projectWords (basis w) = projectBasis w := by
  simp [projectWords, basis]

private theorem projectBasis_of_valid (w : Word) (h : IsAdmissibleBasisWord w) :
    projectBasis w = admissibleBasisElement w h := by
  simp [projectBasis, h]

private theorem projectWords_of_admissible (x : WordSpace) (hx : x ∈ admissibleSpace) :
    (projectWords x : WordSpace) = x := by
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    rw [projectWords_basis, projectBasis_of_valid w hw]
    rfl
  | zero => simp
  | add p q hp hq ihp ihq =>
    change admissibleAlgebra.val (projectWords (p + q)) = p + q
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ihp ihq
  | smul a p hp ih =>
    change admissibleAlgebra.val (projectWords (a • p)) = a • p
    rw [map_smul, map_smul]
    exact congrArg (a • ·) ih

private noncomputable def evaluateSymbols : Presentation →ₐ[ℚ] admissibleAlgebra :=
  MvPolynomial.aeval (fun u : AdmissibleIndex =>
    admissibleBasisElement (encode u.val) (Or.inr ((admissible_encode_iff _).mpr u.property)))

private theorem evaluateSymbols_index (u : List Block) :
    evaluateSymbols (indexSymbol u) = projectBasis (encode u) := by
  classical
  by_cases hu : AdmissibleBlocks u
  · simp [indexSymbol, evaluateSymbols, hu, projectBasis_of_valid _
      (Or.inr ((admissible_encode_iff _).mpr hu))]
  by_cases he : u = []
  · subst u
    simp [indexSymbol, AdmissibleBlocks, encodeFrom, projectBasis_of_valid _ (Or.inl rfl)]
    apply Subtype.ext
    rfl
  · have hn : ¬ IsAdmissibleBasisWord (encode u) := by
      intro h
      rcases h with hw | hw
      · exact ((encode_ne_nil false _).mpr he) hw
      · exact hu ((admissible_encode_iff _).mp hw)
    simp [indexSymbol, hu, he, projectBasis, hn]

private theorem evaluateSymbols_word (w : Word) :
    evaluateSymbols (wordSymbol w) = projectBasis w := by
  cases h : decodeFrom false 0 w with
  | none =>
    have hn : ¬ IsAdmissibleBasisWord w := by
      rintro (rfl | hw)
      · contradiction
      · obtain ⟨u, _, rfl⟩ := (admissible_iff_encoded w).mp hw
        rw [decode_encodeFrom] at h
        contradiction
    simp [wordSymbol, h, projectBasis, hn]
  | some u =>
    have he : encode u = w := by simpa using encode_of_decode false 0 w u h
    simpa [wordSymbol, h, he] using evaluateSymbols_index u

private theorem evaluateSymbols_sum_word (ws : List Word) :
    evaluateSymbols (ws.map wordSymbol).sum = projectWords (wordSum ws) := by
  simp [wordSum, map_list_sum, List.map_map, Function.comp_def,
    evaluateSymbols_word, projectWords_basis]

private theorem evaluateSymbols_sum_index (us : List (List Block)) :
    evaluateSymbols (us.map indexSymbol).sum = projectWords (wordSum (us.map encode)) := by
  simp [wordSum, map_list_sum, List.map_map, Function.comp_def,
    evaluateSymbols_index, projectWords_basis]

private theorem evaluateSymbols_shuffle (u v : AdmissibleIndex) :
    evaluateSymbols (indexSymbol u.val) * evaluateSymbols (indexSymbol v.val) =
      projectWords (wordSum (shuffle (encode u.val) (encode v.val))) := by
  rw [evaluateSymbols_index, evaluateSymbols_index,
    projectBasis_of_valid _ (Or.inr ((admissible_encode_iff _).mpr u.property)),
    projectBasis_of_valid _ (Or.inr ((admissible_encode_iff _).mpr v.property))]
  apply Subtype.ext
  change shuffleProduct (basis (encode u.val)) (basis (encode v.val)) = _
  rw [shuffleProduct_basis, projectWords_of_admissible]
  exact wordSum_mem_admissible _ fun w hw => admissible_shuffle_word _ _ _
    (Or.inr ((admissible_encode_iff _).mpr u.property))
    (Or.inr ((admissible_encode_iff _).mpr v.property)) hw

private theorem projection_mem_admissibleIdeal (x : WordSpace)
    (hx : x ∈ fullGenerators) : projectWords x ∈ admissibleIdeal := by
  apply Ideal.subset_span
  change (projectWords x : WordSpace) ∈ fullGenerators
  rw [projectWords_of_admissible x (fullGenerators_admissible hx)]
  exact hx

private theorem evaluation_kills_allShuffle :
    presentationIdeal true ≤ RingHom.ker (mkAdmissible.comp evaluateSymbols).toRingHom := by
  apply Ideal.span_le.mpr
  intro p hp
  change mkAdmissible (evaluateSymbols p) = 0
  cases (show PresentationEquation true p from hp) with
  | stuffle u v =>
    rw [stuffleEquation, map_sub, map_mul, evaluateSymbols_shuffle, evaluateSymbols_sum_index]
    have h : projectWords (comparison u.val v.val) ∈ admissibleIdeal :=
      projection_mem_admissibleIdeal _ (Or.inl ⟨u.val, v.val, u.property, v.property, rfl⟩)
    rw [comparison, map_sub] at h
    change Ideal.Quotient.mk _ _ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [neg_sub] using admissibleIdeal.neg_mem h)
  | shuffle u v _ =>
    rw [shuffleEquation, map_sub, map_mul, evaluateSymbols_shuffle, evaluateSymbols_sum_word, sub_self, map_zero]
  | hoffman v =>
    rw [hoffmanEquation, map_sub, evaluateSymbols_sum_index, evaluateSymbols_sum_word]
    have h : projectWords (comparison divergentBlock v.val) ∈ admissibleIdeal :=
      projection_mem_admissibleIdeal _ (Or.inr ⟨v.val, v.property, rfl⟩)
    rw [comparison, map_sub] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- Send each variable of the all-shuffle presentation to its class in the
admissible shuffle algebra modulo the two families. -/
noncomputable def allShuffleToAdmissible : AllShuffleQuotient →ₐ[ℚ] AdmissibleQuotient :=
  Ideal.Quotient.liftₐ _ (mkAdmissible.comp evaluateSymbols)
    (fun _ hp => evaluation_kills_allShuffle hp)

@[simp] theorem allShuffleToAdmissible_mk (p : Presentation) :
    allShuffleToAdmissible (mkAllShuffle p) = mkAdmissible (evaluateSymbols p) := by
  exact Ideal.Quotient.lift_mk _ _ _

private noncomputable def symbolizeWords : WordSpace →ₗ[ℚ] AllShuffleQuotient :=
  Finsupp.linearCombination ℚ (mkAllShuffle ∘ wordSymbol)

private theorem symbolizeWords_basis (w : Word) :
    symbolizeWords (basis w) = mkAllShuffle (wordSymbol w) := by
  simp [symbolizeWords, basis]

private theorem symbolizeWords_sum (ws : List Word) :
    symbolizeWords (wordSum ws) = mkAllShuffle (ws.map wordSymbol).sum := by
  simp [wordSum, map_list_sum, List.map_map, Function.comp_def, symbolizeWords_basis]

private theorem symbolizeWords_one : symbolizeWords (basis []) = 1 := by
  rw [symbolizeWords_basis]
  have h : wordSymbol [] = 1 := by simp [wordSymbol, decodeFrom, indexSymbol, AdmissibleBlocks]
  rw [h, map_one]

private theorem allShuffleEq_zero {p : Presentation} (hp : PresentationEquation true p) :
    mkAllShuffle p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

private theorem symbolizeWords_mul (x y : WordSpace) (hx : x ∈ admissibleSpace) (hy : y ∈ admissibleSpace) :
    symbolizeWords (shuffleProduct x y) = symbolizeWords x * symbolizeWords y := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rcases hu with rfl | hu
    · rw [shuffleProduct_one_left, symbolizeWords_one, one_mul]
    rcases hv with rfl | hv
    · rw [shuffleProduct_one_right, symbolizeWords_one, mul_one]
    obtain ⟨a, ha, rfl⟩ := (admissible_iff_encoded u).mp hu
    obtain ⟨b, hb, rfl⟩ := (admissible_iff_encoded v).mp hv
    have he := allShuffleEq_zero (PresentationEquation.shuffle ⟨a, ha⟩ ⟨b, hb⟩ (Or.inl rfl))
    rw [shuffleEquation, map_sub, map_mul, sub_eq_zero] at he
    simpa [shuffleProduct_basis, symbolizeWords_basis, symbolizeWords_sum] using he.symm
  | zero_left => simp
  | zero_right => simp
  | add_left x y z hx hy hz h₁ h₂ =>
    simp [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  | add_right x y z hx hy hz h₁ h₂ =>
    simp [map_add, h₁, h₂, mul_add]
  | smul_left r x y hx hy h =>
    simp [map_smul, LinearMap.smul_apply, h, smul_mul_assoc]
  | smul_right r x y hx hy h =>
    simp [map_smul, h, mul_smul_comm]

private noncomputable def symbolizeAdmissible : admissibleAlgebra →ₐ[ℚ] AllShuffleQuotient where
  toFun x := symbolizeWords x.val
  map_zero' := map_zero symbolizeWords
  map_one' := symbolizeWords_one
  map_add' x y := map_add symbolizeWords x.val y.val
  map_mul' x y := symbolizeWords_mul x.val y.val x.property y.property
  commutes' r := by
    change symbolizeWords (r • basis []) = algebraMap ℚ AllShuffleQuotient r
    rw [map_smul, symbolizeWords_one, Algebra.algebraMap_eq_smul_one]

private theorem symbolizeComparison_zero (u v : AdmissibleIndex) :
    symbolizeWords (comparison u.val v.val) = 0 := by
  have hs := allShuffleEq_zero (PresentationEquation.stuffle u v)
  have hh := allShuffleEq_zero (PresentationEquation.shuffle u v (Or.inl rfl))
  rw [stuffleEquation, map_sub, sub_eq_zero] at hs
  rw [shuffleEquation, map_sub, sub_eq_zero] at hh
  rw [comparison, map_sub, symbolizeWords_sum, symbolizeWords_sum]
  simp only [List.map_map, Function.comp_def, wordSymbol_encode]
  rw [← hs, ← hh, sub_self]

private theorem symbolizeMixedComparison_zero (v : AdmissibleIndex) :
    symbolizeWords (comparison divergentBlock v.val) = 0 := by
  have h := allShuffleEq_zero (PresentationEquation.hoffman v)
  rw [comparison, map_sub, symbolizeWords_sum, symbolizeWords_sum]
  simpa [hoffmanEquation, List.map_map, Function.comp_def] using h

private theorem symbolize_kills_admissibleIdeal :
    admissibleIdeal ≤ RingHom.ker symbolizeAdmissible.toRingHom := by
  apply Ideal.span_le.mpr
  intro x hx
  change x.val ∈ fullGenerators at hx
  change symbolizeWords x.val = 0
  rcases hx with ⟨u, v, hu, hv, he⟩ | ⟨v, hv, he⟩
  · rw [he]
    exact symbolizeComparison_zero ⟨u, hu⟩ ⟨v, hv⟩
  · rw [he]
    exact symbolizeMixedComparison_zero ⟨v, hv⟩

/-- Send each admissible word to its symbol in the all-shuffle quotient. -/
noncomputable def admissibleToAllShuffle : AdmissibleQuotient →ₐ[ℚ] AllShuffleQuotient :=
  Ideal.Quotient.liftₐ _ symbolizeAdmissible (fun _ hx => symbolize_kills_admissibleIdeal hx)

@[simp] theorem admissibleToAllShuffle_mk (x : admissibleAlgebra) :
    admissibleToAllShuffle (mkAdmissible x) = symbolizeWords x.val := by
  exact Ideal.Quotient.lift_mk _ _ _

private theorem allShuffle_composition :
    admissibleToAllShuffle.comp allShuffleToAdmissible = AlgHom.id ℚ AllShuffleQuotient := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro u
  change admissibleToAllShuffle (allShuffleToAdmissible (mkAllShuffle (MvPolynomial.X u))) =
    mkAllShuffle (MvPolynomial.X u)
  rw [allShuffleToAdmissible_mk, admissibleToAllShuffle_mk, evaluateSymbols, MvPolynomial.aeval_X]
  change symbolizeWords (basis (encode u.val)) = _
  rw [symbolizeWords_basis, wordSymbol_encode]
  have hh : indexSymbol u.val = MvPolynomial.X u := by classical simp [indexSymbol, u.property]
  rw [hh]

private theorem admissible_composition_on_words (x : WordSpace) (hx : x ∈ admissibleSpace) :
    allShuffleToAdmissible (symbolizeWords x) = mkAdmissible (projectWords x) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    rw [symbolizeWords_basis, allShuffleToAdmissible_mk, evaluateSymbols_word, projectWords_basis]
  | zero => simp
  | add x y hx hy hx' hy' => simp [map_add, hx', hy']
  | smul r x hx h => simp [map_smul, h]

private theorem admissible_composition :
    allShuffleToAdmissible.comp admissibleToAllShuffle = AlgHom.id ℚ AdmissibleQuotient := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro x
  change allShuffleToAdmissible (admissibleToAllShuffle (mkAdmissible x)) = mkAdmissible x
  rw [admissibleToAllShuffle_mk, admissible_composition_on_words x.val x.property]
  congr 1
  exact Subtype.ext (projectWords_of_admissible x.val x.property)

/-- Imposing every shuffle equation identifies the polynomial presentation with
the actual admissible shuffle quotient. -/
noncomputable def allShufflePresentationEquiv : AllShuffleQuotient ≃ₐ[ℚ] AdmissibleQuotient :=
  { allShuffleToAdmissible with
    invFun := admissibleToAllShuffle
    left_inv := fun p => AlgHom.congr_fun allShuffle_composition p
    right_inv := fun x => AlgHom.congr_fun admissible_composition x }

private theorem evaluateSymbols_distribution62 :
    evaluateSymbols (distributionEquation [5, 1]) = projectWords distributionDifference := by
  rw [distributionEquation_62, distributionDifference, map_sub, map_sub, map_smul, map_smul]
  simp [evaluateSymbols_index, distributionWord, wordSum, projectWords_basis, add_assoc]

/-- The nonzero distribution class in the all-shuffle polynomial presentation is
the weight-eight distribution difference in the admissible shuffle quotient. -/
theorem allShuffle_distribution_62_nonzero :
    mkAllShuffle (distributionEquation [5, 1]) ≠ 0 := by
  intro h
  have hmk := congrArg allShuffleToAdmissible h
  rw [allShuffleToAdmissible_mk, map_zero, evaluateSymbols_distribution62] at hmk
  have hr : projectWords distributionDifference ∈ admissibleIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hr' : (projectWords distributionDifference : WordSpace) ∈ fullIdeal := by
    rw [← admissibleIdeal_extension]
    exact Ideal.mem_map_of_mem admissibleAlgebra.val hr
  rw [projectWords_of_admissible _ distribution_in_admissibleSpace] at hr'
  apply distribution_outside_ideal
  rw [← fullIdeal_eq_doubleShuffleIdeal]
  exact hr'

private def augmentationAlg : WordSpace →ₐ[ℚ] ℚ where
  toFun := augmentation
  map_zero' := map_zero augmentation
  map_add' := map_add augmentation
  map_one' := by change augmentation (basis []) = 1; simp [augmentation]
  map_mul' := augmentation_shuffleProduct
  commutes' r := by
    change augmentation (r • basis []) = algebraMap ℚ ℚ r
    simp [augmentation]

private theorem augmentation_evaluateSymbols (p : Presentation) :
    augmentation (evaluateSymbols p).val = MvPolynomial.constantCoeff p := by
  let c : Presentation →ₐ[ℚ] ℚ :=
    { MvPolynomial.constantCoeff with commutes' := RingHom.map_rat_algebraMap _ }
  have h : augmentationAlg.comp (admissibleAlgebra.val.comp evaluateSymbols) = c := by
    apply MvPolynomial.algHom_ext
    intro u
    change augmentation (evaluateSymbols (MvPolynomial.X u)).val = MvPolynomial.constantCoeff (MvPolynomial.X u)
    rw [MvPolynomial.constantCoeff_X, evaluateSymbols, MvPolynomial.aeval_X]
    have hn := (encode_ne_nil false u.val).mpr u.property.ne_nil
    simp [admissibleBasisElement, augmentation, hn]
  exact AlgHom.congr_fun h p

private noncomputable def separatorPolynomial : Presentation →ₗ[ℚ] ℚ :=
  separatorValue.comp (admissibleAlgebra.val.toLinearMap.comp evaluateSymbols.toLinearMap)

private theorem presentationIdeal_le_separatorKernel :
    (presentationIdeal true : Submodule Presentation Presentation).restrictScalars ℚ ≤
      LinearMap.ker separatorPolynomial := by
  intro p hp
  have he : evaluateSymbols p ∈ admissibleIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp (evaluation_kills_allShuffle hp)
  have he' : (evaluateSymbols p).val ∈ fullIdeal := by
    rw [← admissibleIdeal_extension]
    exact Ideal.mem_map_of_mem admissibleAlgebra.val he
  apply separator_ideal
  rw [← fullIdeal_eq_doubleShuffleIdeal]
  exact he'

/-- The linear separator on the full polynomial quotient. -/
noncomputable def allShuffleSeparator : AllShuffleQuotient →ₗ[ℚ] ℚ :=
  ((presentationIdeal true : Submodule Presentation Presentation).restrictScalars ℚ).liftQ
    separatorPolynomial presentationIdeal_le_separatorKernel

theorem allShuffleSeparator_mk (p : Presentation) :
    allShuffleSeparator (mkAllShuffle p) = separatorValue (evaluateSymbols p).val := rfl

theorem allShuffleSeparator_distribution_62 :
    allShuffleSeparator (mkAllShuffle (distributionEquation [5, 1])) = -1020 := by
  rw [allShuffleSeparator_mk, evaluateSymbols_distribution62,
    projectWords_of_admissible _ distribution_in_admissibleSpace, separator_distribution]

theorem allShuffleSeparator_products (p q : Presentation)
    (hp : MvPolynomial.constantCoeff p = 0) (hq : MvPolynomial.constantCoeff q = 0) :
    allShuffleSeparator (mkAllShuffle p * mkAllShuffle q) = 0 := by
  rw [← map_mul, allShuffleSeparator_mk, map_mul, Subalgebra.coe_mul]
  change separatorValue (shuffleProduct (evaluateSymbols p).val (evaluateSymbols q).val) = 0
  rw [separator_shuffleProduct, augmentation_evaluateSymbols, augmentation_evaluateSymbols,
    hp, hq, zero_mul, mul_zero, add_zero]

end Zlobin2
