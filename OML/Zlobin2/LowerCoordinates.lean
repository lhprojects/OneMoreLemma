import OML.Zlobin2.RestrictedRows

namespace Zlobin2

open MvPolynomial

abbrev LowerLabel (n : ℕ) := {i : Fin 18 // selectedWeight i < n}

def lowerLabel {n : ℕ} (i : LowerLabel n) : AdmissibleIndex := selectedGenerator i.val

def lowerLabelIndex {n : ℕ} (i : LowerLabel n) : ℕ := i.val.val

/-- The selected weight of a raw coordinate label, with zero used for a label
outside the table's selected list. The checker verifies the bounds separately. -/
def coordinateLabelWeight (i : ℕ) : ℕ := selectedWeights[i]?.getD 0

private theorem coordinateLabelWeight_eq (i : Fin 18) :
    coordinateLabelWeight i.val = selectedWeight i := by
  have hi : i.val < selectedWeights.length := by simpa only [selectedWeights, List.length_ofFn] using i.isLt
  rw [coordinateLabelWeight, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [selectedWeights, List.getElem_ofFn, selectedWeight]

private def lowerLabelOf (n i : ℕ) : Option (LowerLabel n) :=
  if hi : i < 18 then
    if hw : selectedWeight ⟨i, hi⟩ < n then some ⟨⟨i, hi⟩, hw⟩ else none
  else none

private def checkTermWeight (n w : ℕ) (u : List ℕ) : Bool :=
  u.all (fun i => decide (i < 18 ∧ coordinateLabelWeight i < n)) &&
    (u.map coordinateLabelWeight).sum == w

/-- Check the support of the lower-weight substitutions and their homogeneity. -/
def checkLowerCoordinates (table : CoordinateTable) (n : ℕ) : Bool :=
  (List.range n).all fun w => (admissibleColumns w).all fun u =>
    (table.atBlocks u).all fun t => checkTermWeight n w t.2

private theorem checkLowerCoordinates_term (table : CoordinateTable) (n : ℕ)
    (h : checkLowerCoordinates table n = true) (u : AdmissibleIndex)
    (hu : presentationWeight u < n) (t : ℚ × List ℕ) (ht : t ∈ table.atBlocks u.val) :
    checkTermWeight n (presentationWeight u) t.2 = true := by
  apply List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _
      (List.mem_range.mpr hu)) _ (mem_admissibleColumns _ u.property)) _ ht

private noncomputable def lowerX (n i : ℕ) : MvPolynomial (LowerLabel n) ℚ :=
  ((lowerLabelOf n i).map X).getD 0

private theorem lowerX_eq_of_bounds {n i : ℕ} (hi : i < 18)
    (hw : coordinateLabelWeight i < n) :
    ∃ j : LowerLabel n, lowerX n i = X j ∧ lowerLabelIndex j = i ∧
      presentationWeight (lowerLabel j) = coordinateLabelWeight i := by
  have he := coordinateLabelWeight_eq ⟨i, hi⟩
  have h : selectedWeight ⟨i, hi⟩ < n := he ▸ hw
  refine ⟨⟨⟨i, hi⟩, h⟩, ?_, rfl, he.symm⟩
  simp [lowerX, lowerLabelOf, hi, h]

/-- Re-express a coordinate polynomial in the selected variables of weight
strictly below the current weight. -/
noncomputable def lowerCoordinate (table : CoordinateTable) (n : ℕ) (u : AdmissibleIndex) :
    MvPolynomial (LowerLabel n) ℚ := aeval (lowerX n) (table.atBlocks u.val).value

private theorem aeval_coordinateTerm {σ : Type*} (x : ℕ → MvPolynomial σ ℚ)
    (t : ℚ × List ℕ) :
    aeval x (CoordinatePolynomial.termValue t) = C t.1 * (t.2.map x).prod := by
  simp [CoordinatePolynomial.termValue, map_list_prod, List.map_map, Function.comp_def]

private theorem lowerCoordinateProduct_homogeneous (n : ℕ) (v : List ℕ)
    (hv : ∀ i ∈ v, i < 18 ∧ coordinateLabelWeight i < n) :
    IsWeightedHomogeneous (presentationWeight ∘ (@lowerLabel n))
      (v.map (lowerX n)).prod (v.map coordinateLabelWeight).sum := by
  induction v with
  | nil => exact isWeightedHomogeneous_one ℚ _
  | cons i v ih =>
    obtain ⟨hi, hw⟩ := hv i (by simp)
    obtain ⟨j, hej, _, hwj⟩ := lowerX_eq_of_bounds hi hw
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hej]
    have he := isWeightedHomogeneous_X ℚ (presentationWeight ∘ (@lowerLabel n)) j
    change IsWeightedHomogeneous _ _ (presentationWeight (lowerLabel j)) at he
    rw [hwj] at he
    exact he.mul (ih (fun a ha => hv a (by simp [ha])))

theorem lowerCoordinate_homogeneous (table : CoordinateTable) (n : ℕ)
    (h : checkLowerCoordinates table n = true) (u : AdmissibleIndex)
    (hu : presentationWeight u < n) :
    IsWeightedHomogeneous (presentationWeight ∘ (@lowerLabel n))
      (lowerCoordinate table n u) (presentationWeight u) := by
  simp only [lowerCoordinate, CoordinatePolynomial.value, map_list_sum, List.map_map]
  apply homogeneous_list_sum
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  have ⟨hvars, hweight⟩ := Bool.and_eq_true_iff.mp (checkLowerCoordinates_term table n h u hu t ht)
  have h := lowerCoordinateProduct_homogeneous n t.2
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp hvars _ hi))
  have hw : (t.2.map coordinateLabelWeight).sum = presentationWeight u := by simpa using hweight
  change IsWeightedHomogeneous _ (aeval (lowerX n) (CoordinatePolynomial.termValue t)) _
  rw [aeval_coordinateTerm]
  exact hw ▸ h.C_mul t.1

theorem rename_lowerCoordinate (table : CoordinateTable) (n : ℕ)
    (h : checkLowerCoordinates table n = true) (u : AdmissibleIndex)
    (hu : presentationWeight u < n) :
    rename (@lowerLabelIndex n) (lowerCoordinate table n u) = (table.atBlocks u.val).value := by
  simp only [lowerCoordinate, CoordinatePolynomial.value, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ⟨hvars, _⟩ := Bool.and_eq_true_iff.mp (checkLowerCoordinates_term table n h u hu t ht)
  change rename (@lowerLabelIndex n) (aeval (lowerX n) (CoordinatePolynomial.termValue t)) =
    CoordinatePolynomial.termValue t
  rw [aeval_coordinateTerm, CoordinatePolynomial.termValue, map_mul, rename_C, map_list_prod]
  congr 2
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hb : i < 18 ∧ coordinateLabelWeight i < n :=
    of_decide_eq_true (List.all_eq_true.mp hvars _ hi)
  obtain ⟨j, he, hj, _⟩ := lowerX_eq_of_bounds hb.1 hb.2
  simp [he, hj]

private theorem coordinateSubstitution_rename_lower (table : CoordinateTable) (n : ℕ)
    (hnorm : checkSelectedNormalization table = true) :
    (coordinateSubstitution table).comp (rename (@lowerLabel n)) = rename (@lowerLabelIndex n) := by
  apply MvPolynomial.algHom_ext
  intro i
  have h := AlgHom.congr_fun (coordinateSubstitution_selected table hnorm) (X i.val)
  simpa only [AlgHom.comp_apply, rename_X, lowerLabel, lowerLabelIndex] using h

/-- The coordinate identities in lower weights justify their use as actual
substitutions in the restricted quotient. -/
theorem lowerCoordinate_substitutes (table : CoordinateTable) (n : ℕ)
    (h : checkLowerCoordinates table n = true) (hnorm : checkSelectedNormalization table = true)
    (ht : ∀ i, i < n → checkCoordinateWeight table i = true)
    (hlower : ∀ m (hm : m < n), Function.Injective (forgetRestrictions m) ∧
      Function.Injective (presentationCoordinateMap table m (fun i hi => ht i (hi.trans_lt hm))))
    (u : AdmissibleIndex) (hu : presentationWeight u < n) :
    Ideal.Quotient.mkₐ ℚ (presentationIdeal false) (X u) =
      Ideal.Quotient.mkₐ ℚ (presentationIdeal false)
        (rename (@lowerLabel n) (lowerCoordinate table n u)) := by
  let m := presentationWeight u
  let p : weightedHomogeneousSubmodule ℚ presentationWeight m :=
    ⟨X u, isWeightedHomogeneous_X ℚ presentationWeight u⟩
  let q : weightedHomogeneousSubmodule ℚ presentationWeight m :=
    ⟨rename (@lowerLabel n) (lowerCoordinate table n u),
      rename_preserves_weight _ _ (lowerCoordinate_homogeneous table n h u hu)⟩
  obtain ⟨hf, hc⟩ := hlower m hu
  apply lower_substitution_of_injective_maps table m (fun i hi => ht i (hi.trans_lt hu)) hc hf p q
  change coordinateSubstitution table (X u) =
    ((coordinateSubstitution table).comp (rename (@lowerLabel n))) (lowerCoordinate table n u)
  rw [coordinateSubstitution_rename_lower table n hnorm, rename_lowerCoordinate table n h u hu]
  exact aeval_X _ _

end Zlobin2
