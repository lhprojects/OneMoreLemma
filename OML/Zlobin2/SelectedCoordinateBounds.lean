import OML.Zlobin2.FiniteWeightGenerators
import OML.Zlobin2.DegreeSpanning

namespace Zlobin2

open MvPolynomial

/-- Verify that each selected word has its specified single-variable image. -/
def checkSelectedNormalization (table : CoordinateTable) : Bool :=
  (List.finRange 18).all fun i =>
    (table.atBlocks (selectedGenerator i).val).equivalent (CoordinatePolynomial.singleVariable i.val)

theorem checkSelectedNormalization_sound (table : CoordinateTable)
    (h : checkSelectedNormalization table = true) (i : Fin 18) :
    (table.atBlocks (selectedGenerator i).val).value = X i.val := by
  have he := List.all_eq_true.mp h i (by simp)
  have he' := CoordinatePolynomial.value_eq_of_equivalent _ _ he
  simpa using he'

theorem coordinateSubstitution_selected (table : CoordinateTable)
    (h : checkSelectedNormalization table = true) :
    (coordinateSubstitution table).comp (rename selectedGenerator) =
      (rename (fun i : Fin 18 => i.val) : MvPolynomial (Fin 18) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, rename_X]
  have he : X (selectedGenerator i) = indexSymbol (selectedGenerator i).val := by
    classical
    simp [indexSymbol, (selectedGenerator i).property]
  rw [he, coordinateSubstitution_index _ _ (selectedGenerator i).property.ne_nil]
  exact checkSelectedNormalization_sound table h i

abbrev SelectedMonomial (n : ℕ) := {d : Fin 18 →₀ ℕ // Finsupp.weight selectedWeight d = n}

noncomputable instance (n : ℕ) : Fintype (SelectedMonomial n) :=
  Fintype.ofEquiv (↥(selectedExponentFinset n)) (selectedExponentEquiv n).symm

theorem selectedMonomial_card (n : ℕ) :
    Fintype.card (SelectedMonomial n) = (selectedExponents n).length :=
  (Fintype.card_congr (selectedExponentEquiv n)).trans
    ((Fintype.card_coe (selectedExponentFinset n)).trans (selectedExponentFinset_card n))

noncomputable def selectedHomogeneous (n : ℕ) (d : SelectedMonomial n) :
    weightedHomogeneousSubmodule ℚ presentationWeight n :=
  ⟨rename selectedGenerator (monomial d.val 1),
    rename_preserves_weight _ _
      (isWeightedHomogeneous_monomial selectedWeight d.val 1 d.property)⟩

noncomputable def selectedCoordinateExponent {n : ℕ} (d : SelectedMonomial n) : ℕ →₀ ℕ :=
  d.val.mapDomain Fin.val

theorem selectedCoordinateExponent_injective (n : ℕ) :
    Function.Injective (@selectedCoordinateExponent n) := by
  intro d d' h
  exact Subtype.ext (Finsupp.mapDomain_injective Fin.val_injective h)

theorem coordinateSubstitution_selectedHomogeneous (table : CoordinateTable)
    (hnorm : checkSelectedNormalization table = true) (n : ℕ) (d : SelectedMonomial n) :
    coordinateSubstitution table (selectedHomogeneous n d).val =
      monomial (selectedCoordinateExponent d) 1 := by
  have h := AlgHom.congr_fun (coordinateSubstitution_selected table hnorm) (monomial d.val 1)
  simpa only [AlgHom.comp_apply, rename_monomial, selectedCoordinateExponent, selectedHomogeneous]
    using h

/-- The selected monomials give the claimed lower bound when the exact coordinate
table checks through the given weight and normalizes all selected variables. -/
theorem presentationDimension_lower_of_selected (table : CoordinateTable) (n : ℕ)
    (ht : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (hnorm : checkSelectedNormalization table = true) :
    (selectedExponents n).length ≤ presentationDimension true n := by
  rw [← selectedMonomial_card]
  exact presentationDimension_lower_of_coordinates table n ht (selectedHomogeneous n)
    selectedCoordinateExponent (selectedCoordinateExponent_injective n)
    (coordinateSubstitution_selectedHomogeneous table hnorm n)

/-- A matching restricted upper bound proves equality of dimensions and gives
the two injective maps needed in the subsequent weights. -/
theorem compare_presentations_of_selected (table : CoordinateTable) (n : ℕ)
    (ht : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (hnorm : checkSelectedNormalization table = true)
    (hu : presentationDimension false n ≤ (selectedExponents n).length) :
    presentationDimension false n = (selectedExponents n).length ∧
      presentationDimension true n = (selectedExponents n).length ∧
      Function.Bijective (forgetRestrictions n) ∧
      Function.Injective (presentationCoordinateMap table n ht) := by
  have hl := presentationDimension_lower_of_selected table n ht hnorm
  have hm := presentationDimension_mono n
  refine ⟨by omega, by omega, forgetRestrictions_bijective_of_bounds n _ hl hu, ?_⟩
  exact presentationCoordinateMap_injective_of_bounds table n ht (selectedHomogeneous n)
    selectedCoordinateExponent (selectedCoordinateExponent_injective n)
    (coordinateSubstitution_selectedHomogeneous table hnorm n) (by
      rw [selectedMonomial_card]
      omega)

/-- The finite rank argument in each weight may use the quotient comparisons
already established in every lower weight. -/
theorem compare_presentations_through (table : CoordinateTable) (N : ℕ)
    (ht : ∀ i, i ≤ N → checkCoordinateWeight table i = true)
    (hnorm : checkSelectedNormalization table = true)
    (hstep : ∀ n (hn : n ≤ N),
      (∀ m (hm : m < n), Function.Injective (forgetRestrictions m) ∧
        Function.Injective (presentationCoordinateMap table m
          (fun i hi => ht i (by omega)))) →
      presentationDimension false n ≤ (selectedExponents n).length) :
    ∀ n (hn : n ≤ N), presentationDimension false n = (selectedExponents n).length ∧
      presentationDimension true n = (selectedExponents n).length ∧
      Function.Bijective (forgetRestrictions n) ∧
      Function.Injective (presentationCoordinateMap table n (fun i hi => ht i (hi.trans hn))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    apply compare_presentations_of_selected table n (fun i hi => ht i (hi.trans hn)) hnorm
    apply hstep n hn
    intro m hm
    have he := ih m hm (by omega)
    exact ⟨he.2.2.1.1, he.2.2.2⟩

end Zlobin2
