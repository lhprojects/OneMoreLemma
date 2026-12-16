import OML.Zlobin2.GradedPresentation
import OML.Zlobin2.ModularRank

namespace Zlobin2

open MvPolynomial

/-- The homogeneous representative of a monomial of weight n. -/
noncomputable def homogeneousMonomial (n : ℕ) (d : AdmissibleIndex →₀ ℕ)
    (h : Finsupp.weight presentationWeight d = n) :
    weightedHomogeneousSubmodule ℚ presentationWeight n :=
  ⟨monomial d 1, isWeightedHomogeneous_monomial presentationWeight d 1 h⟩

/-- To span a degree component it suffices to span the images of its monomials. -/
theorem degreeComponent_span_of_monomials (allShuffles : Bool) (n : ℕ)
    (S : Submodule ℚ (presentationComponent allShuffles n))
    (h : ∀ d hd, presentationComponentMk allShuffles n (homogeneousMonomial n d hd) ∈ S) :
    S = ⊤ := by
  classical
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := presentationComponentMk_surjective allShuffles n x
  let m (d : p.val.support) : weightedHomogeneousSubmodule ℚ presentationWeight n :=
    homogeneousMonomial n d.val (p.property (MvPolynomial.mem_support_iff.mp d.property))
  have hs : p = ∑ d : p.val.support, p.val.coeff d.val • m d := by
    apply Subtype.ext
    change p.val = (weightedHomogeneousSubmodule ℚ presentationWeight n).subtype _
    rw [map_sum]
    simp only [map_smul, Submodule.subtype_apply, m, homogeneousMonomial,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    exact (MvPolynomial.as_sum p.val).trans
      (Finset.sum_coe_sort p.val.support (fun d => monomial d (p.val.coeff d))).symm
  rw [hs, map_sum]
  exact S.sum_mem (fun d _ => by rw [map_smul]; exact S.smul_mem _ (h _ _))

/-- A weight-n monomial containing a variable of weight n is that variable.
Every other monomial of weight n uses only variables of lower weight. -/
theorem weightMonomial_dichotomy (n : ℕ) (d : AdmissibleIndex →₀ ℕ)
    (hd : Finsupp.weight presentationWeight d = n) :
    (∃ i : AdmissibleIndex, presentationWeight i = n ∧ d = Finsupp.single i 1) ∨
    (∀ i ∈ d.support, presentationWeight i < n) := by
  classical
  by_cases h : ∃ i ∈ d.support, presentationWeight i = n
  · obtain ⟨i, hi, hw⟩ := h
    have hn := Finsupp.mem_support_iff.mp hi
    have hv := Finsupp.weight_sub_single_add (w := presentationWeight) hn
    rw [hd, hw] at hv
    have hz : Finsupp.weight presentationWeight (d - Finsupp.single i 1) = 0 := by omega
    have he : d - Finsupp.single i 1 = 0 := by
      ext j
      by_contra hne
      have hh := Finsupp.le_weight_of_ne_zero' presentationWeight hne
      rw [hz] at hh
      have hpos := presentationWeight_pos j
      omega
    exact Or.inl ⟨i, hw, by
      have hsum := Finsupp.sub_add_single_one_cancel hn
      simpa [he] using hsum.symm⟩
  · right
    intro i hi
    have hn := Finsupp.mem_support_iff.mp hi
    have hh := Finsupp.le_weight_of_ne_zero' presentationWeight hn
    rw [hd] at hh
    exact lt_of_le_of_ne hh (fun he => h ⟨i, hi, he⟩)

/-- Substitution on the support of a monomial is enough to preserve its image. -/
theorem eval₂Hom_monomial_eq_of_support {R : Type*} [CommSemiring R]
    (C : ℚ →+* R) (f g : AdmissibleIndex → R) (d : AdmissibleIndex →₀ ℕ) (c : ℚ)
    (h : ∀ j ∈ d.support, f j = g j) :
    eval₂Hom C f (monomial d c) = eval₂Hom C g (monomial d c) := by
  rw [eval₂Hom_monomial, eval₂Hom_monomial]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact congrArg (· ^ d j) (h j hj)

/-- If the retained columns span, every independent rational row of relations
subtracts one from the upper bound on the degree component. -/
theorem presentationDimension_upper_of_rows
    {ι κ : Type*} [Fintype ι] [Finite κ]
    (allShuffles : Bool) (n : ℕ)
    (columns : ι → weightedHomogeneousSubmodule ℚ presentationWeight n)
    (rows : Matrix κ ι ℚ)
    (hspan : Submodule.span ℚ (Set.range (presentationComponentMk allShuffles n ∘ columns)) = ⊤)
    (hrows : ∀ k, (∑ i, rows k i • (presentationComponentMk allShuffles n (columns i))) = 0) :
    presentationDimension allShuffles n + rows.rank ≤ Fintype.card ι := by
  exact finrank_bound_of_relation_matrix rows
    (Fintype.linearCombination ℚ (presentationComponentMk allShuffles n ∘ columns))
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination ℚ _).mp hspan) hrows

/-- Matching bounds on the two presentations prove that the natural map is an
isomorphism in the specified weight. -/
theorem forgetRestrictions_bijective_of_bounds (n d : ℕ)
    (hl : d ≤ presentationDimension true n) (hu : presentationDimension false n ≤ d) :
    Function.Bijective (forgetRestrictions n) := by
  have hm := presentationDimension_mono n
  have he : presentationDimension false n = presentationDimension true n := by omega
  have hs := forgetRestrictions_surjective n
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩

/-- Once an upper bound matches the number of independent coordinate polynomials,
the checked coordinate map is injective on the degree component. -/
theorem presentationCoordinateMap_injective_of_bounds {ι : Type*} [Fintype ι]
    (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (family : ι → weightedHomogeneousSubmodule ℚ presentationWeight n)
    (hexp : ι → ℕ →₀ ℕ) (hinj : Function.Injective hexp)
    (himage : ∀ i, coordinateSubstitution table (family i).val = monomial (hexp i) 1)
    (hu : presentationDimension true n ≤ Fintype.card ι) :
    Function.Injective (presentationCoordinateMap table n h) := by
  let f := presentationCoordinateMap table n h
  let g (i : ι) : LinearMap.range f :=
    ⟨f (presentationComponentMk true n (family i)), ⟨_, rfl⟩⟩
  have hg : (LinearMap.range f).subtype ∘ g = (fun i => monomial (hexp i) 1) := by
    funext i
    exact (presentationCoordinateMap_mk table n h (family i)).trans (himage i)
  have hi : LinearIndependent ℚ g := by
    apply LinearIndependent.of_comp (LinearMap.range f).subtype
    rw [hg]
    exact (basisMonomials ℕ ℚ).linearIndependent.comp hexp hinj
  have hr := hi.fintype_card_le_finrank
  have hdim := f.finrank_range_add_finrank_ker
  change Module.finrank ℚ ↥(presentationComponent true n) ≤ _ at hu
  rw [← LinearMap.ker_eq_bot]
  apply Submodule.finrank_eq_zero.mp
  change Module.finrank ℚ ↥(LinearMap.ker f) = 0
  omega

end Zlobin2
