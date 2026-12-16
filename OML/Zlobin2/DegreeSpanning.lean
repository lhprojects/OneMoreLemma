import OML.Zlobin2.DimensionComparison
import Mathlib.Algebra.MvPolynomial.Rename

namespace Zlobin2

open MvPolynomial

/-- Substitution by homogeneous values preserves the degree of a monomial if
the substitution has the required degrees on the monomial's support. -/
theorem aeval_monomial_preserves_weight {α β : Type*}
    (srcWeight : α → ℕ) (dstWeight : β → ℕ) (f : α → MvPolynomial β ℚ)
    (d : α →₀ ℕ) (c : ℚ)
    (h : ∀ i ∈ d.support, IsWeightedHomogeneous dstWeight (f i) (srcWeight i)) :
    IsWeightedHomogeneous dstWeight (aeval f (monomial d c)) (Finsupp.weight srcWeight d) := by
  classical
  rw [aeval_def, eval₂_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
  exact ((IsWeightedHomogeneous.prod d.support (fun i => f i ^ d i)
    (fun i => d i • srcWeight i) (fun i hi => (h i hi).pow _)).C_mul c)

theorem aeval_preserves_weight {α β : Type*}
    (srcWeight : α → ℕ) (dstWeight : β → ℕ) (f : α → MvPolynomial β ℚ)
    (hf : ∀ i, IsWeightedHomogeneous dstWeight (f i) (srcWeight i))
    {p : MvPolynomial α ℚ} {n : ℕ} (hp : IsWeightedHomogeneous srcWeight p n) :
    IsWeightedHomogeneous dstWeight (aeval f p) n := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [← hp (MvPolynomial.mem_support_iff.mp hd)]
  exact aeval_monomial_preserves_weight _ _ _ _ _ (fun i _ => hf i)

theorem rename_preserves_weight {α β : Type*} (weight : β → ℕ) (label : α → β)
    {p : MvPolynomial α ℚ} {n : ℕ} (hp : IsWeightedHomogeneous (weight ∘ label) p n) :
    IsWeightedHomogeneous weight (rename label p) n := by
  rw [rename_eq_aeval]
  exact aeval_preserves_weight _ _ _ (fun i => isWeightedHomogeneous_X ℚ weight (label i)) hp

private noncomputable abbrev mkRestricted := Ideal.Quotient.mkₐ ℚ (presentationIdeal false)

private theorem substitute_monomial_restricted {α : Type*} (label : α → AdmissibleIndex)
    (q : AdmissibleIndex → MvPolynomial α ℚ) (d : AdmissibleIndex →₀ ℕ)
    (h : ∀ i ∈ d.support, mkRestricted (X i) = mkRestricted (rename label (q i))) :
    mkRestricted (monomial d 1) = mkRestricted (rename label (aeval q (monomial d (1 : ℚ)))) := by
  have hl : mkRestricted = aeval (fun i => mkRestricted (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hr : mkRestricted.comp ((rename label).comp (aeval q)) =
      aeval (fun i => mkRestricted (rename label (q i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hr' : mkRestricted (rename label (aeval q (monomial d (1 : ℚ)))) =
      aeval (fun i => mkRestricted (rename label (q i))) (monomial d (1 : ℚ)) :=
    AlgHom.congr_fun hr _
  have hl' : mkRestricted (monomial d (1 : ℚ)) =
      aeval (fun i => mkRestricted (X i)) (monomial d (1 : ℚ)) := AlgHom.congr_fun hl _
  calc
    mkRestricted (monomial d (1 : ℚ)) =
        aeval (fun i => mkRestricted (X i)) (monomial d (1 : ℚ)) := hl'
    _ = aeval (fun i => mkRestricted (rename label (q i))) (monomial d (1 : ℚ)) := by
      simp only [aeval_def]
      exact eval₂Hom_monomial_eq_of_support _ _ _ _ _ h
    _ = _ := hr'.symm

/-- The images of the weight-n variables and the weight-n monomials in the chosen
lower-weight variables constitute the columns for the rank bound. -/
def IsDegreeColumn {α : Type*} (label : α → AdmissibleIndex) (n : ℕ)
    (x : presentationComponent false n) : Prop :=
  (∃ i : AdmissibleIndex, presentationWeight i = n ∧ x.val = mkRestricted (X i)) ∨
    (∃ d : α →₀ ℕ, Finsupp.weight (presentationWeight ∘ label) d = n ∧
      x.val = mkRestricted (rename label (monomial d 1)))

set_option maxHeartbeats 300000 in
/-- The lower-weight coordinate substitutions imply the spanning claim used in
the finite rank argument for the restricted presentation. -/
theorem degreeColumns_span {α : Type*} (label : α → AdmissibleIndex) (n : ℕ)
    (q : AdmissibleIndex → MvPolynomial α ℚ)
    (hq : ∀ i, presentationWeight i < n →
      IsWeightedHomogeneous (presentationWeight ∘ label) (q i) (presentationWeight i))
    (hsub : ∀ i, presentationWeight i < n → mkRestricted (X i) = mkRestricted (rename label (q i))) :
    Submodule.span ℚ {x | IsDegreeColumn label n x} = ⊤ := by
  classical
  apply degreeComponent_span_of_monomials
  intro d hd
  rcases weightMonomial_dichotomy n d hd with ⟨i, hi, rfl⟩ | hlow
  · apply Submodule.subset_span
    exact Or.inl ⟨i, hi, rfl⟩
  · let p : MvPolynomial α ℚ := aeval q (monomial d (1 : ℚ))
    have hp : IsWeightedHomogeneous (presentationWeight ∘ label) p n := by
      have h := aeval_monomial_preserves_weight presentationWeight (presentationWeight ∘ label)
        q d (1 : ℚ) (fun i hi => hq i (hlow i hi))
      change IsWeightedHomogeneous (presentationWeight ∘ label) (aeval q (monomial d (1 : ℚ))) n
      exact hd ▸ h
    have he : mkRestricted (monomial d 1) = mkRestricted (rename label p) :=
      substitute_monomial_restricted label q d (fun i hi => hsub i (hlow i hi))
    let P (p : MvPolynomial α ℚ) (hp : IsWeightedHomogeneous (presentationWeight ∘ label) p n) :=
      (⟨rename label p, rename_preserves_weight presentationWeight label hp⟩ :
        weightedHomogeneousSubmodule ℚ presentationWeight n)
    have hspan : presentationComponentMk false n (P p hp) ∈
        Submodule.span ℚ {x | IsDegreeColumn label n x} := by
      let S : Submodule ℚ (presentationComponent false n) :=
        Submodule.span ℚ {x | IsDegreeColumn label n x}
      let col (i : p.support) := P (monomial i.val 1)
        (isWeightedHomogeneous_monomial _ _ _ (hp (MvPolynomial.mem_support_iff.mp i.property)))
      have hc (i : p.support) : presentationComponentMk false n (col i) ∈ S := by
        apply Submodule.subset_span
        exact Or.inr ⟨i.val, hp (MvPolynomial.mem_support_iff.mp i.property), rfl⟩
      have hh : P p hp = ∑ i : p.support, p.coeff i.val • col i := by
        apply Subtype.ext
        change rename label p = (weightedHomogeneousSubmodule ℚ presentationWeight n).subtype _
        rw [map_sum]
        change rename label p =
          ∑ i : p.support, p.coeff i.val • rename label (monomial i.val 1)
        calc
          rename label p = rename label (∑ i : p.support, monomial i.val (p.coeff i.val)) :=
            congrArg (rename label) (p.as_sum.trans
              (Finset.sum_coe_sort p.support (fun d => monomial d (p.coeff d))).symm)
          _ = ∑ i : p.support, rename label (monomial i.val (p.coeff i.val)) := map_sum _ _ _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← map_smul]
            simp [MvPolynomial.smul_monomial, smul_eq_mul]
      rw [hh, map_sum]
      exact S.sum_mem (fun i _ => by rw [map_smul]; exact S.smul_mem _ (hc i))
    have hclass : presentationComponentMk false n (homogeneousMonomial n d hd) =
        presentationComponentMk false n (P p hp) := Subtype.ext he
    exact hclass ▸ hspan

/-- Equal low-degree coordinates give an equality of low-weight classes in the
restricted quotient once the two comparison maps are injective in that weight. -/
theorem lower_substitution_of_injective_maps (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (hcoord : Function.Injective (presentationCoordinateMap table n h))
    (hforget : Function.Injective (forgetRestrictions n))
    (p q : weightedHomogeneousSubmodule ℚ presentationWeight n)
    (he : coordinateSubstitution table p.val = coordinateSubstitution table q.val) :
    mkRestricted p.val = mkRestricted q.val := by
  have hpq : presentationComponentMk false n p = presentationComponentMk false n q := by
    apply hforget
    simp only [forgetRestrictions_mk]
    apply hcoord
    simpa only [presentationCoordinateMap_mk] using he
  exact congrArg Subtype.val hpq

end Zlobin2
