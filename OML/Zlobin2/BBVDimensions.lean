import OML.Zlobin2.BBVCoordinates
import OML.Zlobin2.BBVColumnCounts
import OML.Zlobin2.BBVMinors
import OML.Zlobin2.BBVProductSpace

namespace Zlobin2

open MvPolynomial

private theorem bbvDimensionZeroUpper :
    presentationDimension false 0 ≤ (selectedExponents 0).length := by
  let col : Fin 1 → weightedHomogeneousSubmodule ℚ presentationWeight 0 :=
    fun _ => homogeneousMonomial 0 0 (map_zero _)
  have hspan : Submodule.span ℚ (Set.range (presentationComponentMk false 0 ∘ col)) = ⊤ := by
    apply degreeComponent_span_of_monomials
    intro d hd
    have hz : d = 0 := by
      ext i
      by_contra hne
      have hh := Finsupp.le_weight_of_ne_zero' presentationWeight hne
      rw [hd] at hh
      exact (not_le_of_gt (presentationWeight_pos i)) hh
    subst d
    exact Submodule.subset_span ⟨0, rfl⟩
  have hb := presentationDimension_upper_of_rows false 0 col
    (0 : Matrix (Fin 0) (Fin 1) ℚ) hspan (fun i => Fin.elim0 i)
  have hc : (selectedExponents 0).length = 1 := by decide +kernel
  simpa [hc] using hb

private theorem bbvMinor_exists_positive (n : ℕ) (hn : 0 < n) (h₈ : n ≤ 8) :
    ∃ M : BBVMinor n (bbvMinorSize n), M.check = true := by
  by_cases h : n = 1
  · subst n
    exact ⟨⟨⟨#[], rfl⟩, ⟨#[], rfl⟩⟩, by decide +kernel⟩
  · exact bbvMinor_exists n (by omega) h₈

private theorem bbvRestrictedColumn_card_le (n : ℕ) :
    Fintype.card (RestrictedColumn (@lowerLabel n) n) ≤
      (admissibleColumns n).length + (bbvLowerExponents n).length := by
  rw [Fintype.card_sum]
  apply add_le_add
  · rw [Fintype.card_coe]
    exact List.toFinset_card_le _
  · exact bbvLowerMonomial_card_le n

private theorem bbvRestrictedDimension_step (n : ℕ) (h₈ : n ≤ 8)
    (hlower : ∀ m (hm : m < n), Function.Injective (forgetRestrictions m) ∧
      Function.Injective (presentationCoordinateMap bbvCoordinateTable m
        (fun i hi => bbvCoordinateWeight i (by omega)))) :
    presentationDimension false n ≤ (selectedExponents n).length := by
  by_cases hn : n = 0
  · subst n
    exact bbvDimensionZeroUpper
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨M, hM⟩ := bbvMinor_exists_positive n hn' h₈
  let q := lowerCoordinate bbvCoordinateTable n
  let rows (i : Fin (bbvMinorSize n)) := M.rows[i]
  have hr := M.rank_lower hM (@lowerLabel n) q
  have htable := bbvLowerCoordinateWeight n h₈
  have hdim := restrictedDimension_add_rowRank_le (@lowerLabel n) n hn' q rows
    (fun u hu => lowerCoordinate_homogeneous bbvCoordinateTable n htable u hu)
    (lowerCoordinate_substitutes bbvCoordinateTable n htable bbvCoordinateNormalization
      (fun i hi => bbvCoordinateWeight i (by omega)) hlower)
  have hcolumns := bbvRestrictedColumn_card_le n
  have hbalance := bbvColumnBalance n hn' h₈
  change _ ≤ (restrictedRowsMatrix (@lowerLabel n) n q rows).rank at hr
  change _ = _ + bbvMinorSize n at hbalance
  omega

/-- The restricted and unrestricted presentations have the same dimensions
through weight eight, and their natural map is an isomorphism in these weights. -/
theorem bbvDimensionsThroughEight (n : ℕ) (hn : n ≤ 8) :
    presentationDimension false n = (selectedExponents n).length ∧
      presentationDimension true n = (selectedExponents n).length ∧
      Function.Bijective (forgetRestrictions n) ∧
      Function.Injective (presentationCoordinateMap bbvCoordinateTable n
        (fun i hi => bbvCoordinateWeight i (hi.trans hn))) := by
  exact compare_presentations_through bbvCoordinateTable 8 bbvCoordinateWeight
    bbvCoordinateNormalization bbvRestrictedDimension_step n hn

/-- The natural map itself, equipped with the verified inverse in these weights. -/
noncomputable def bbvRestrictionEquiv (n : ℕ) (hn : n ≤ 8) :
    presentationComponent false n ≃ₗ[ℚ] presentationComponent true n :=
  LinearEquiv.ofBijective (forgetRestrictions n) (bbvDimensionsThroughEight n hn).2.2.1

theorem bbvFullDimensions :
    (List.range 8).map (fun i => presentationDimension true (i + 1)) =
      [1, 2, 3, 5, 8, 13, 21, 35] := by
  rw [← selectedExponents_counts]
  apply List.map_congr_left
  intro i hi
  exact (bbvDimensionsThroughEight (i + 1) (by have := List.mem_range.mp hi; omega)).2.1

theorem bbvLowerDistributionVanishing (n : ℕ) (h : n < 8) :
    distributionComponent n = ⊥ := by
  have h₈ := Nat.le_of_lt h
  exact distributionComponent_eq_bot_of_check bbvCoordinateTable 17 n
    (fun i hi => bbvCoordinateWeight i (hi.trans h₈))
    (bbvDimensionsThroughEight n h₈).2.2.2 (bbvDistributionCoordinateWeight n h₈)
    (Nat.ne_of_lt h)

theorem bbvWeightEightDistribution :
    distributionComponent 8 = ℚ ∙ distributionClass 8 [5, 1] rfl :=
  distributionComponent_eight_eq_span_of_check bbvCoordinateTable 17 bbvCoordinateWeight
    (bbvDimensionsThroughEight 8 le_rfl).2.2.2 (bbvDistributionCoordinateWeight 8 le_rfl)

theorem bbvWeightEightAfterDistribution :
    Module.finrank ℚ (presentationComponent true 8 ⧸ distributionComponent 8) = 34 :=
  distributionDimension_eight_of_check bbvCoordinateTable 17 bbvCoordinateWeight
    (bbvDimensionsThroughEight 8 le_rfl).2.2.2 (bbvDistributionCoordinateWeight 8 le_rfl)
    ((bbvDimensionsThroughEight 8 le_rfl).2.1.trans (by decide +kernel))

/-- The selected coordinate monomials span each component through weight eight. -/
theorem bbvSelectedClass_span (n : ℕ) (hn : n ≤ 8) :
    Submodule.span ℚ (Set.range (bbvSelectedClass n)) = ⊤ := by
  have hli := bbvSelectedClass_linearIndependent bbvCoordinateTable n
    (fun i hi => bbvCoordinateWeight i (hi.trans hn)) bbvCoordinateNormalization
  apply hli.span_eq_top_of_card_eq_finrank'
  exact (selectedMonomial_card n).trans (bbvDimensionsThroughEight n hn).2.1.symm

/-- The basis used by the next step of the weight induction. -/
noncomputable def bbvSelectedBasis (n : ℕ) (hn : n ≤ 8) :
    Module.Basis (SelectedMonomial n) ℚ (presentationComponent true n) :=
  Module.Basis.mk (bbvSelectedClass_linearIndependent bbvCoordinateTable n
    (fun i hi => bbvCoordinateWeight i (hi.trans hn)) bbvCoordinateNormalization)
    (bbvSelectedClass_span n hn).ge

theorem bbvWeightEightProductDimension :
    Module.finrank ℚ (productComponent 8) = 29 := by
  rw [bbvProductComponent_eq_span 8 (by decide)
    (fun i hi => bbvSelectedClass_span i (Nat.le_of_lt hi)),
    bbvSelectedProductSpan_finrank bbvCoordinateTable 8 bbvCoordinateWeight bbvCoordinateNormalization]
  decide +kernel

theorem bbvWeightEightDistributionAndProductDimensions :
    let P := (productComponent 8).map (distributionComponent 8).mkQ
    Module.finrank ℚ P = 29 ∧ Module.finrank ℚ
      ((presentationComponent true 8 ⧸ distributionComponent 8) ⧸ P) = 5 :=
  distributionProduct_dimensions_of_check bbvCoordinateTable 17 bbvCoordinateWeight
    (bbvDimensionsThroughEight 8 le_rfl).2.2.2 (bbvDistributionCoordinateWeight 8 le_rfl)
    ((bbvDimensionsThroughEight 8 le_rfl).2.1.trans (by decide +kernel))
    bbvWeightEightProductDimension

end Zlobin2
