import OML.Zlobin2.FiniteCoordinates
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Finiteness.Basic

namespace Zlobin2

open MvPolynomial

/-- Weight assigned to the indeterminate of an admissible block word. -/
def presentationWeight (u : AdmissibleIndex) : ℕ := signedWeight u.val

theorem signedWeight_stuffle (u v t : List Block) (ht : t ∈ stuffle u v) :
    signedWeight t = signedWeight u + signedWeight v := by
  simp only [signedWeight, blockWeight, List.map_map, Function.comp_def]
  apply products_weight (some mergeBlock) (fun b => b.1 + 1) _ u v t ht
  simp only [Option.mem_some_iff]
  rintro f rfl a b
  simp only [mergeBlock, mergeSize]
  omega

theorem indexSymbol_homogeneous (u : List Block) :
    IsWeightedHomogeneous presentationWeight (indexSymbol u) (signedWeight u) := by
  classical
  by_cases hu : AdmissibleBlocks u
  · have h : indexSymbol u = X (⟨u, hu⟩ : AdmissibleIndex) := by simp [indexSymbol, hu]
    rw [h]
    exact isWeightedHomogeneous_X ℚ presentationWeight _
  by_cases he : u = []
  · subst u
    simpa [indexSymbol, AdmissibleBlocks, signedWeight, blockWeight] using
      isWeightedHomogeneous_one ℚ presentationWeight
  · have h : indexSymbol u = 0 := by simp [indexSymbol, hu, he]
    rw [h]
    exact isWeightedHomogeneous_zero _ _ _

theorem wordSymbol_homogeneous (w : Word) :
    IsWeightedHomogeneous presentationWeight (wordSymbol w) w.length := by
  cases h : decodeFrom false 0 w with
  | none =>
    rw [wordSymbol, h]
    exact isWeightedHomogeneous_zero _ _ _
  | some u =>
    have he : encode u = w := by simpa using encode_of_decode false 0 w u h
    rw [← he, wordSymbol_encode, ← signedWeight_eq_length]
    exact indexSymbol_homogeneous u

theorem homogeneous_list_sum {σ : Type*} (weight : σ → ℕ) (n : ℕ) (ps : List (MvPolynomial σ ℚ))
    (h : ∀ p ∈ ps, IsWeightedHomogeneous weight p n) :
    IsWeightedHomogeneous weight ps.sum n := by
  induction ps with
  | nil => exact isWeightedHomogeneous_zero _ _ _
  | cons p ps ih =>
    exact (h p (by simp)).add (ih fun q hq => h q (by simp [hq]))

private theorem homogeneous_stuffle_sum (u v : List Block) :
    IsWeightedHomogeneous presentationWeight ((stuffle u v).map indexSymbol).sum
      (signedWeight u + signedWeight v) := by
  apply homogeneous_list_sum
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  rw [← signedWeight_stuffle u v t ht]
  exact indexSymbol_homogeneous t

private theorem homogeneous_shuffle_sum (u v : List Block) :
    IsWeightedHomogeneous presentationWeight ((shuffle (encode u) (encode v)).map wordSymbol).sum
      (signedWeight u + signedWeight v) := by
  apply homogeneous_list_sum
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  rw [signedWeight_eq_length, signedWeight_eq_length, ← shuffle_length _ _ t ht]
  exact wordSymbol_homogeneous t

/-- The generating relations, indexed by weight explicitly. -/
inductive GradedEquation (allShuffles : Bool) : ℕ → Presentation → Prop where
  | stuffle (u v : AdmissibleIndex) :
      GradedEquation allShuffles (presentationWeight u + presentationWeight v) (stuffleEquation u v)
  | shuffle (u v : AdmissibleIndex)
      (h : allShuffles = true ∨ u.val.length = 1 ∨ v.val.length = 1) :
      GradedEquation allShuffles (presentationWeight u + presentationWeight v) (shuffleEquation u v)
  | hoffman (v : AdmissibleIndex) :
      GradedEquation allShuffles (1 + presentationWeight v) (hoffmanEquation v)

theorem gradedEquation_homogeneous {allShuffles : Bool} {n : ℕ} {p : Presentation}
    (h : GradedEquation allShuffles n p) : IsWeightedHomogeneous presentationWeight p n := by
  cases h with
  | stuffle u v =>
    exact ((indexSymbol_homogeneous u.val).mul (indexSymbol_homogeneous v.val)).sub
      (homogeneous_stuffle_sum _ _)
  | shuffle u v _ =>
    exact ((indexSymbol_homogeneous u.val).mul (indexSymbol_homogeneous v.val)).sub
      (homogeneous_shuffle_sum _ _)
  | hoffman v =>
    exact (homogeneous_stuffle_sum _ _).sub (homogeneous_shuffle_sum _ _)

theorem presentationEquation_iff_graded (allShuffles : Bool) (p : Presentation) :
    PresentationEquation allShuffles p ↔ ∃ n, GradedEquation allShuffles n p := by
  constructor
  · intro h
    cases h with
    | stuffle u v => exact ⟨_, .stuffle u v⟩
    | shuffle u v hu => exact ⟨_, .shuffle u v hu⟩
    | hoffman v => exact ⟨_, .hoffman v⟩
  · rintro ⟨n, h⟩
    cases h with
    | stuffle u v => exact .stuffle u v
    | shuffle u v hu => exact .shuffle u v hu
    | hoffman v => exact .hoffman v

/-- The ideal generated using only equations whose stated weight is at most the cutoff. -/
noncomputable def presentationIdealThrough (allShuffles : Bool) (N : ℕ) : Ideal Presentation :=
  Ideal.span {p | ∃ n ≤ N, GradedEquation allShuffles n p}

theorem presentationIdealThrough_le (allShuffles : Bool) (N : ℕ) :
    presentationIdealThrough allShuffles N ≤ presentationIdeal allShuffles := by
  apply Ideal.span_le.mpr
  rintro p ⟨n, hn, hp⟩
  exact Ideal.subset_span ((presentationEquation_iff_graded _ _).mpr ⟨n, hp⟩)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem presentationIdealThrough_homogeneous (allShuffles : Bool) (N : ℕ) :
    (presentationIdealThrough allShuffles N).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ presentationWeight) := by
  apply Ideal.homogeneous_span
  rintro p ⟨n, hn, hg⟩
  exact ⟨n, gradedEquation_homogeneous hg⟩

/-- The ideal of polynomials supported strictly above the cutoff weight. -/
def aboveWeightIdeal {σ : Type*} (w : σ → ℕ) (N : ℕ) : Ideal (MvPolynomial σ ℚ) where
  carrier := {p | ∀ m ∈ p.support, N < Finsupp.weight w m}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    classical
    intro m hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  smul_mem' r p hp := by
    classical
    intro m hm
    change m ∈ (r * p).support at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul r p hm)
    rw [map_add]
    exact (hp b hb).trans_le (Nat.le_add_left _ _)

theorem hom_mem_aboveWeightIdeal {σ : Type*} {w : σ → ℕ} {p : MvPolynomial σ ℚ} {n N : ℕ}
    (hp : IsWeightedHomogeneous w p n) (hn : N < n) :
    p ∈ aboveWeightIdeal w N :=
  fun _ hm => hp (MvPolynomial.mem_support_iff.mp hm) ▸ hn

theorem aboveWeightIdeal_component_zero {σ : Type*} {w : σ → ℕ} {p : MvPolynomial σ ℚ} {n N : ℕ}
    (hp : p ∈ aboveWeightIdeal w N) (hn : n ≤ N) : weightedHomogeneousComponent w n p = 0 := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · by_contra hc
    exact (not_lt_of_ge hn) (h ▸ hp m (MvPolynomial.mem_support_iff.mpr hc))
  · rfl

theorem presentationIdeal_le_through_sup_above (allShuffles : Bool) (N : ℕ) :
    presentationIdeal allShuffles ≤
      presentationIdealThrough allShuffles N ⊔ aboveWeightIdeal presentationWeight N := by
  apply Ideal.span_le.mpr
  intro p hp
  obtain ⟨n, hn⟩ := (presentationEquation_iff_graded _ _).mp hp
  by_cases h : n ≤ N
  · have hl : presentationIdealThrough allShuffles N ≤
        presentationIdealThrough allShuffles N ⊔ aboveWeightIdeal presentationWeight N := le_sup_left
    exact hl (Ideal.subset_span ⟨n, h, hn⟩)
  · have hr : aboveWeightIdeal presentationWeight N ≤
        presentationIdealThrough allShuffles N ⊔ aboveWeightIdeal presentationWeight N := le_sup_right
    exact hr (hom_mem_aboveWeightIdeal (gradedEquation_homogeneous hn) (Nat.lt_of_not_ge h))

/-- Higher-weight generators cannot affect a homogeneous calculation below the cutoff. -/
theorem presentationIdeal_mem_iff_through_of_homogeneous (allShuffles : Bool) (N : ℕ)
    (p : Presentation) (n : ℕ) (hp : IsWeightedHomogeneous presentationWeight p n) (hn : n ≤ N) :
    p ∈ presentationIdeal allShuffles ↔ p ∈ presentationIdealThrough allShuffles N := by
  refine ⟨?_, fun h => presentationIdealThrough_le allShuffles N h⟩
  intro h
  have hm := presentationIdeal_le_through_sup_above allShuffles N h
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hm
  have hu' := weightedHomogeneousComponent_mem_of_mem ℚ presentationWeight
    (presentationIdealThrough_homogeneous allShuffles N) hu n
  have he' := congrArg (weightedHomogeneousComponent presentationWeight n) he
  rw [map_add, aboveWeightIdeal_component_zero hv hn, add_zero,
    hp.weightedHomogeneousComponent_same] at he'
  exact he' ▸ hu'

theorem presentationWeight_pos (u : AdmissibleIndex) : 0 < presentationWeight u := by
  rw [presentationWeight, signedWeight_eq_length]
  exact List.length_pos_iff.mpr ((encode_ne_nil false _).mpr u.property.ne_nil)

private theorem finite_admissible_below (n : ℕ) :
    Finite {u : AdmissibleIndex // presentationWeight u ≤ n} := by
  classical
  let columns := ((List.range (n + 1)).flatMap admissibleColumns).toFinset
  let f (u : {u : AdmissibleIndex // presentationWeight u ≤ n}) : ↥columns :=
    ⟨u.val.val, List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨presentationWeight u.val, List.mem_range.mpr (Nat.lt_succ_of_le u.property),
        mem_admissibleColumns u.val.val u.val.property⟩)⟩
  exact Finite.of_injective f (fun u v h => Subtype.ext (Subtype.ext (show u.val.val = v.val.val from congrArg (fun z : ↥columns => z.val) h)))

theorem finite_presentation_monomials (n : ℕ) :
    Finite {d : AdmissibleIndex →₀ ℕ // Finsupp.weight presentationWeight d = n} := by
  let V := {u : AdmissibleIndex // presentationWeight u ≤ n}
  let : Finite V := finite_admissible_below n
  let f (d : {d : AdmissibleIndex →₀ ℕ // Finsupp.weight presentationWeight d = n})
      (u : V) : Fin (n + 1) :=
    ⟨d.val u.val, Nat.lt_succ_of_le (by
      have hh := Finsupp.le_weight presentationWeight (presentationWeight_pos u.val).ne' d.val
      simpa only [d.property] using hh)⟩
  apply Finite.of_injective f
  intro d e h
  apply Subtype.ext
  ext u
  by_cases hu : presentationWeight u ≤ n
  · exact congrArg Fin.val (congrFun h ⟨u, hu⟩)
  · have hd : d.val u = 0 := by
      by_contra hn
      exact hu (by simpa only [d.property] using Finsupp.le_weight_of_ne_zero' presentationWeight hn)
    have he : e.val u = 0 := by
      by_contra hn
      exact hu (by simpa only [e.property] using Finsupp.le_weight_of_ne_zero' presentationWeight hn)
    rw [hd, he]

instance finite_presentationHomogeneous (n : ℕ) :
    Module.Finite ℚ (weightedHomogeneousSubmodule ℚ presentationWeight n) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  let : Finite ↑({d | Finsupp.weight presentationWeight d = n} : Set (AdmissibleIndex →₀ ℕ)) :=
    finite_presentation_monomials n
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℚ
    {d | Finsupp.weight presentationWeight d = n})

instance finite_presentationComponent (allShuffles : Bool) (n : ℕ) :
    Module.Finite ℚ (presentationComponent allShuffles n) := by
  exact Module.Finite.map (weightedHomogeneousSubmodule ℚ presentationWeight n)
    (Ideal.Quotient.mkₐ ℚ (presentationIdeal allShuffles)).toLinearMap

/-- Send a homogeneous presentation polynomial to its class in the weight component. -/
noncomputable def presentationComponentMk (allShuffles : Bool) (n : ℕ) :
    (weightedHomogeneousSubmodule ℚ presentationWeight n) →ₗ[ℚ] presentationComponent allShuffles n :=
  (Ideal.Quotient.mkₐ ℚ (presentationIdeal allShuffles)).toLinearMap.domRestrict _
    |>.codRestrict _ (fun x => Submodule.mem_map_of_mem x.property)

theorem presentationComponentMk_surjective (allShuffles : Bool) (n : ℕ) :
    Function.Surjective (presentationComponentMk allShuffles n) := by
  intro y
  obtain ⟨x, hx, he⟩ := y.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem boundedPresentationIdeal_eq_through (N : ℕ) :
    boundedPresentationIdeal N = presentationIdealThrough true N := by
  unfold boundedPresentationIdeal presentationIdealThrough
  congr 1
  ext p
  constructor
  · rintro (⟨u, v, h, rfl | rfl⟩ | ⟨v, h, rfl⟩)
    · exact ⟨_, h, .stuffle u v⟩
    · exact ⟨_, h, .shuffle u v (Or.inl rfl)⟩
    · exact ⟨_, by simpa [presentationWeight, Nat.add_comm] using h, .hoffman v⟩
  · rintro ⟨n, hn, hp⟩
    cases hp with
    | stuffle u v => exact Or.inl ⟨u, v, hn, Or.inl rfl⟩
    | shuffle u v _ => exact Or.inl ⟨u, v, hn, Or.inr rfl⟩
    | hoffman v => exact Or.inr ⟨v, by simpa [presentationWeight, Nat.add_comm] using hn, rfl⟩

theorem coordinateSubstitution_homogeneous_kernel (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (p : weightedHomogeneousSubmodule ℚ presentationWeight n)
    (hp : presentationComponentMk true n p = 0) : coordinateSubstitution table p.val = 0 := by
  have hp' : p.val ∈ presentationIdeal true := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg Subtype.val hp
  have hp'' := (presentationIdeal_mem_iff_through_of_homogeneous true n p.val n p.property le_rfl).mp hp'
  rw [← boundedPresentationIdeal_eq_through] at hp''
  exact coordinateSubstitution_kills_bounded table n h hp''

/-- The checked coordinates on homogeneous degree n descend to the full graded
quotient component, since higher-weight generators cannot change it. -/
noncomputable def presentationCoordinateMap (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true) :
    presentationComponent true n →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  (LinearMap.ker (presentationComponentMk true n)).liftQ
    ((coordinateSubstitution table).toLinearMap.domRestrict _)
    (fun p hp => coordinateSubstitution_homogeneous_kernel table n h p hp)
  |>.comp ((presentationComponentMk true n).quotKerEquivOfSurjective
    (presentationComponentMk_surjective true n)).symm.toLinearMap

theorem presentationCoordinateMap_mk (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (p : weightedHomogeneousSubmodule ℚ presentationWeight n) :
    presentationCoordinateMap table n h (presentationComponentMk true n p) =
      coordinateSubstitution table p.val := by
  simp [presentationCoordinateMap, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- Linearly independent checked coordinate images give the lower dimension bound
in the actual all-shuffle quotient in weight n. -/
theorem presentationDimension_lower_of_coordinates
    {ι : Type*} [Fintype ι] (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true)
    (family : ι → weightedHomogeneousSubmodule ℚ presentationWeight n)
    (hexp : ι → ℕ →₀ ℕ) (hinj : Function.Injective hexp)
    (himage : ∀ i, coordinateSubstitution table (family i).val = monomial (hexp i) 1) :
    Fintype.card ι ≤ presentationDimension true n := by
  let f := presentationCoordinateMap table n h
  let v (i : ι) := presentationComponentMk true n (family i)
  have hc : f ∘ v = fun i => monomial (hexp i) 1 := by
    funext i
    exact (presentationCoordinateMap_mk table n h (family i)).trans (himage i)
  have hi : LinearIndependent ℚ (f ∘ v) := by
    rw [hc]
    exact (basisMonomials ℕ ℚ).linearIndependent.comp hexp hinj
  exact (hi.of_comp f).fintype_card_le_finrank

/-- The natural map from the restricted degree component to the all-shuffle component. -/
noncomputable def forgetRestrictions (n : ℕ) :
    presentationComponent false n →ₗ[ℚ] presentationComponent true n :=
  let f := Ideal.Quotient.factorₐ ℚ presentationIdeal_le
  (f.toLinearMap.domRestrict _).codRestrict _ (fun x => by
    obtain ⟨p, rfl⟩ := presentationComponentMk_surjective false n x
    exact (presentationComponentMk true n p).property)

@[simp] theorem forgetRestrictions_mk (n : ℕ)
    (p : weightedHomogeneousSubmodule ℚ presentationWeight n) :
    forgetRestrictions n (presentationComponentMk false n p) =
      presentationComponentMk true n p := by
  apply Subtype.ext
  rfl

theorem forgetRestrictions_surjective (n : ℕ) : Function.Surjective (forgetRestrictions n) := by
  intro x
  obtain ⟨p, rfl⟩ := presentationComponentMk_surjective true n x
  exact ⟨presentationComponentMk false n p, forgetRestrictions_mk n p⟩

theorem presentationDimension_mono (n : ℕ) :
    presentationDimension true n ≤ presentationDimension false n :=
  LinearMap.finrank_le_finrank_of_surjective (forgetRestrictions_surjective n)

end Zlobin2
