import OML.Zlobin2.Separator
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Zlobin2

/-- The full rational word space. -/
abbrev WordSpace := Word →₀ ℚ

noncomputable def basis (w : Word) : WordSpace := Finsupp.single w 1

noncomputable def wordSum (ws : List Word) : WordSpace := (ws.map basis).sum

noncomputable def shuffleProduct : WordSpace →ₗ[ℚ] WordSpace →ₗ[ℚ] WordSpace :=
  Finsupp.linearCombination ℚ fun u =>
    Finsupp.linearCombination ℚ fun v => wordSum (shuffle u v)

noncomputable def liftWord (f : Word → ℚ) : WordSpace →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ f

@[simp] theorem liftWord_basis (f : Word → ℚ) (w : Word) : liftWord f (basis w) = f w := by
  simp [liftWord, basis]

theorem liftWord_wordSum (f : Word → ℚ) (ws : List Word) :
    liftWord f (wordSum ws) = (ws.map f).sum := by
  rw [wordSum, map_list_sum, List.map_map]
  simp [Function.comp_def]

noncomputable def separatorValue : WordSpace →ₗ[ℚ] ℚ :=
  liftWord fun w => coefficient (w.map eraseSign)

noncomputable def augmentation : WordSpace →ₗ[ℚ] ℚ :=
  liftWord fun w => if w = [] then 1 else 0

private theorem cast_coefficientSum (ws : List BinaryWord) :
    (↑(coefficientSum ws) : ℚ) = (ws.map fun w => (coefficient w : ℚ)).sum := by
  induction ws with
  | nil => simp [coefficientSum]
  | cons w ws ih => simp [coefficientSum] at ih ⊢; exact ih

theorem separator_shuffle (u v : Word) (hu : u ≠ []) (hv : v ≠ []) :
    separatorValue (wordSum (shuffle u v)) = 0 := by
  rw [separatorValue, liftWord_wordSum]
  have h := congrArg (fun ws : List BinaryWord => (ws.map fun w => (coefficient w : ℚ)).sum)
    (erase_shuffle u v)
  simp only [List.map_map, Function.comp_def] at h
  rw [h, ← cast_coefficientSum]
  simp [sum_shuffle (u.map eraseSign) (v.map eraseSign) (by simpa using hu) (by simpa using hv)]

theorem separator_stuffle (u v : List Block) (hu : u ≠ []) (hv : v ≠ []) :
    separatorValue (wordSum ((stuffle u v).map encode)) = 0 := by
  rw [separatorValue, liftWord_wordSum]
  have h := congrArg (fun ws : List BinaryWord => (ws.map fun w => (coefficient w : ℚ)).sum)
    (erase_stuffle u v)
  simp only [List.map_map, Function.comp_def] at h ⊢
  rw [h]
  change ((products (some mergeSize) (u.map Prod.fst) (v.map Prod.fst)).map
    ((fun w => (coefficient w : ℚ)) ∘ encodeBinary)).sum = 0
  rw [← List.map_map, ← cast_coefficientSum,
    sum_stuffle (u.map Prod.fst) (v.map Prod.fst) (by simpa using hu) (by simpa using hv)]
  simp

private theorem augmentation_wordSum (ws : List Word) (h : [] ∉ ws) :
    augmentation (wordSum ws) = 0 := by
  rw [augmentation, liftWord_wordSum]
  refine List.sum_eq_zero ?_
  intro c hc
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
  have hn : w ≠ [] := fun he => h (he ▸ hw)
  simp [hn]

private theorem shuffle_ne_nil (u v : Word) (hu : u ≠ []) :
    [] ∉ shuffle u v := by
  intro h
  have := shuffle_length u v [] h
  have := List.length_pos_iff.mpr hu
  simp at *
  omega

private theorem mem_products_ne_nil (m : Option (α → α → α)) (u v : List α) (hu : u ≠ []) :
    [] ∉ products m u v := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases v with
    | nil => simp [products_nil_right]
    | cons b v => cases m <;> simp [products_cons, mergedTerms]

@[simp] theorem encode_ne_nil (negative : Bool) (u : List Block) :
    encodeFrom negative u ≠ [] ↔ u ≠ [] := by
  cases u with
  | nil => simp [encodeFrom]
  | cons a u => obtain ⟨a, s⟩ := a; simp [encodeFrom]

/-- Admissible block sequences represent nonempty signed words other than those beginning in x₁. -/
def AdmissibleBlocks : List Block → Prop
  | [] => False
  | b :: _ => b ≠ (0, false)

theorem AdmissibleBlocks.ne_nil {u : List Block} (h : AdmissibleBlocks u) : u ≠ [] := by
  cases u <;> simp_all [AdmissibleBlocks]

theorem admissible_encode_iff (u : List Block) :
    AdmissibleWord (encode u) ↔ AdmissibleBlocks u := by
  cases u with
  | nil =>
    have h : ¬ EndsInSign [] := fun h => nomatch h
    simp [AdmissibleWord, AdmissibleBlocks, encodeFrom, h]
  | cons a u =>
    obtain ⟨n, s⟩ := a
    rw [AdmissibleWord, and_iff_right (encodeFrom_ends false _ (by simp))]
    cases n <;> cases s <;> simp [encodeFrom, AdmissibleBlocks, List.replicate_succ]

theorem admissible_iff_encoded (w : Word) :
    AdmissibleWord w ↔ ∃ u : List Block, AdmissibleBlocks u ∧ encode u = w := by
  constructor
  · intro h
    obtain ⟨u, _, rfl⟩ := h.1.exists_encodeFrom false
    exact ⟨u, (admissible_encode_iff u).mp h, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (admissible_encode_iff u).mpr hu

/-- The subspace spanned by the empty word and all admissible words. -/
noncomputable def admissibleSpace : Submodule ℚ WordSpace :=
  Submodule.span ℚ {p | ∃ w : Word, (w = [] ∨ AdmissibleWord w) ∧ p = basis w}

abbrev divergentBlock : List Block := [(0, false)]

noncomputable def comparison (u v : List Block) : WordSpace :=
  wordSum ((stuffle u v).map encode) - wordSum (shuffle (encode u) (encode v))

/-- The subspaces containing both families and closed under shuffle by the entire word space. -/
def IsDoubleShuffleIdeal (M : Submodule ℚ WordSpace) : Prop :=
  (∀ u v, AdmissibleBlocks u → AdmissibleBlocks v → comparison u v ∈ M) ∧
  (∀ v, AdmissibleBlocks v → comparison divergentBlock v ∈ M) ∧
  (∀ p q, q ∈ M → shuffleProduct p q ∈ M ∧ shuffleProduct q p ∈ M)

/-- The smallest full shuffle ideal containing the two families. -/
noncomputable def doubleShuffleIdeal : Submodule ℚ WordSpace :=
  sInf {M | IsDoubleShuffleIdeal M}

theorem doubleShuffleIdeal_closed : IsDoubleShuffleIdeal doubleShuffleIdeal := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    exact Submodule.mem_sInf.mpr fun M hM => hM.1 u v hu hv
  · intro v hv
    exact Submodule.mem_sInf.mpr fun M hM => hM.2.1 v hv
  · intro p q hq
    have h (M) (hM : IsDoubleShuffleIdeal M) := hM.2.2 p q (Submodule.mem_sInf.mp hq M hM)
    exact ⟨Submodule.mem_sInf.mpr fun M hM => (h M hM).1,
      Submodule.mem_sInf.mpr fun M hM => (h M hM).2⟩

theorem doubleShuffleIdeal_le (M : Submodule ℚ WordSpace) (hM : IsDoubleShuffleIdeal M) :
    doubleShuffleIdeal ≤ M :=
  sInf_le (show M ∈ {N | IsDoubleShuffleIdeal N} from hM)

private theorem separator_comparison (u v : List Block) (hu : u ≠ []) (hv : v ≠ []) :
    separatorValue (comparison u v) = 0 := by
  rw [comparison, map_sub, separator_stuffle u v hu hv,
    separator_shuffle (encode u) (encode v) (encode_ne_nil false u |>.mpr hu)
      (encode_ne_nil false v |>.mpr hv), sub_zero]

private theorem augmentation_comparison (u v : List Block) (hu : u ≠ []) :
    augmentation (comparison u v) = 0 := by
  rw [comparison, map_sub, augmentation_wordSum _ (shuffle_ne_nil _ _
    (encode_ne_nil false u |>.mpr hu)), sub_zero]
  apply augmentation_wordSum
  intro h
  obtain ⟨w, hw, he⟩ := List.mem_map.mp h
  have hw' : w = [] := by
    by_contra hn
    exact (encode_ne_nil false w).mpr hn he
  exact mem_products_ne_nil _ u v hu (hw' ▸ hw)

private theorem shuffleProduct_single (u v : Word) (a b : ℚ) :
    shuffleProduct (Finsupp.single u a) (Finsupp.single v b) =
      a • b • wordSum (shuffle u v) := by
  simp [shuffleProduct]

private theorem lift_shuffle (f g h k l : WordSpace →ₗ[ℚ] ℚ)
    (basisEq : ∀ u v : Word, f (wordSum (shuffle u v)) =
      g (basis u) * h (basis v) + k (basis u) * l (basis v))
    (p q : WordSpace) :
    f (shuffleProduct p q) = g p * h q + k p * l q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp [hp₁, hp₂, add_mul, add_assoc, add_left_comm]
  | single u a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ =>
      simp [hq₁, hq₂, mul_add, add_assoc, add_left_comm]
    | single v b =>
      rw [shuffleProduct_single, map_smul, map_smul]
      have hp : Finsupp.single u a = a • basis u := by simp [basis, Finsupp.smul_single]
      have hq : Finsupp.single v b = b • basis v := by simp [basis, Finsupp.smul_single]
      rw [hp, hq, basisEq]
      simp only [map_smul, smul_eq_mul]
      ring

theorem separator_shuffleProduct (p q : WordSpace) :
    separatorValue (shuffleProduct p q) =
      augmentation p * separatorValue q + separatorValue p * augmentation q := by
  apply lift_shuffle
  intro u v
  by_cases hu : u = []
  · subst u; simp [wordSum, products.eq_1, augmentation, separatorValue, coefficient]
  by_cases hv : v = []
  · subst v
    cases u with
    | nil => contradiction
    | cons a u => simp [wordSum, products_nil_right, augmentation, separatorValue, coefficient]
  simp [separator_shuffle u v hu hv, augmentation, hu, hv]

theorem augmentation_shuffleProduct (p q : WordSpace) :
    augmentation (shuffleProduct p q) = augmentation p * augmentation q := by
  suffices h : augmentation (shuffleProduct p q) =
      augmentation p * augmentation q + (0 : WordSpace →ₗ[ℚ] ℚ) p * augmentation q by
    simpa using h
  apply lift_shuffle
  intro u v
  by_cases hu : u = []
  · subst u; simp [wordSum, products.eq_1, augmentation]
  rw [augmentation_wordSum _ (shuffle_ne_nil u v hu)]
  simp [augmentation, hu]

theorem separator_ideal (q : WordSpace) (hq : q ∈ doubleShuffleIdeal) :
    separatorValue q = 0 := by
  let M := LinearMap.ker separatorValue ⊓ LinearMap.ker augmentation
  have hm : doubleShuffleIdeal ≤ M := by
    apply doubleShuffleIdeal_le
    refine ⟨fun u v hu hv => ⟨separator_comparison u v hu.ne_nil hv.ne_nil,
      augmentation_comparison u v hu.ne_nil⟩,
      fun v hv => ⟨separator_comparison divergentBlock v (by simp) hv.ne_nil,
        augmentation_comparison divergentBlock v (by simp)⟩, ?_⟩
    intro p r hr
    obtain ⟨hs, ha⟩ : separatorValue r = 0 ∧ augmentation r = 0 := hr
    exact ⟨⟨by simp [separator_shuffleProduct, hs, ha], by simp [augmentation_shuffleProduct, ha]⟩,
      ⟨by simp [separator_shuffleProduct, hs, ha], by simp [augmentation_shuffleProduct, ha]⟩⟩
  exact (hm hq).1

def distributionWord (s t : Bool) : Word := encode [(5, s), (1, t)]

noncomputable def distributionDifference : WordSpace :=
  basis (distributionWord false false) - (64 : ℚ) •
    wordSum [distributionWord false false, distributionWord false true,
      distributionWord true false, distributionWord true true]

theorem distribution_in_admissibleSpace : distributionDifference ∈ admissibleSpace := by
  have hb (s t : Bool) : basis (distributionWord s t) ∈ admissibleSpace :=
    Submodule.subset_span ⟨_, Or.inr ((admissible_encode_iff _).mpr (by
      simp [AdmissibleBlocks])), rfl⟩
  rw [distributionDifference]
  apply admissibleSpace.sub_mem (hb _ _)
  apply admissibleSpace.smul_mem
  simp only [wordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact admissibleSpace.add_mem (hb _ _) (admissibleSpace.add_mem (hb _ _)
    (admissibleSpace.add_mem (hb _ _) (hb _ _)))

theorem separator_distribution : separatorValue distributionDifference = -1020 := by
  simp [distributionDifference, separatorValue, liftWord_wordSum, distributionWord,
    coefficient_62]
  norm_num

theorem distribution_outside_ideal : distributionDifference ∉ doubleShuffleIdeal := by
  intro h
  have := separator_ideal _ h
  rw [separator_distribution] at this
  norm_num at this

end Zlobin2
