import OML.Zlobin2.DifferentialProducts
import OML.Zlobin2.Ideal
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Zlobin2

open Polynomial

abbrev Dual := DualNumber ℚ

private abbrev distinguishedLetter : Letter := .sign false
private abbrev distinguishedIndex : Block := (0, false)

noncomputable def dualCharacter : WordSpace →ₗ[ℚ] Dual :=
  (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ).toLinearMap.comp augmentation +
    (TrivSqZeroExt.inrHom ℚ ℚ).comp separatorValue

noncomputable def dualWord (w : Word) : Dual := dualCharacter (basis w)

@[simp] theorem dualWord_nil : dualWord [] = 1 := by
  apply TrivSqZeroExt.ext <;> simp [dualWord, dualCharacter, augmentation, separatorValue, coefficient]

theorem dualWord_of_ne_nil (w : Word) (h : w ≠ []) :
    dualWord w = TrivSqZeroExt.inr (separatorValue (basis w)) := by
  simp [dualWord, dualCharacter, augmentation, h]

private theorem dualCharacter_wordSum (ws : List Word) :
    dualCharacter (wordSum ws) = (ws.map dualWord).sum := by
  rw [wordSum, map_list_sum, List.map_map]
  rfl

private theorem augmentation_zero_of_list (ws : List Word) (h : [] ∉ ws) :
    augmentation (wordSum ws) = 0 := by
  rw [augmentation, liftWord_wordSum]
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
  have hn : w ≠ [] := fun he => h (he ▸ hw)
  simp [hn]

private theorem dualCharacter_zero_of_list (ws : List Word) (he : [] ∉ ws)
    (hs : separatorValue (wordSum ws) = 0) : (ws.map dualWord).sum = 0 := by
  rw [← dualCharacter_wordSum]
  simp [dualCharacter, augmentation_zero_of_list ws he, hs]

theorem dualWord_shuffle (u v : Word) :
    ((shuffle u v).map dualWord).sum = dualWord u * dualWord v := by
  cases u with
  | nil => simp [products.eq_1]
  | cons a u =>
    cases v with
    | nil => simp [products_nil_right]
    | cons b v =>
      have hu : a :: u ≠ [] := by simp
      have hv : b :: v ≠ [] := by simp
      rw [dualWord_of_ne_nil _ hu, dualWord_of_ne_nil _ hv, TrivSqZeroExt.inr_mul_inr]
      exact dualCharacter_zero_of_list _ (empty_not_mem_products none _ _ hu)
        (separator_shuffle _ _ hu hv)

theorem dualWord_stuffle (u v : List Block) :
    ((stuffle u v).map (dualWord ∘ encode)).sum = dualWord (encode u) * dualWord (encode v) := by
  cases u with
  | nil => simp [products.eq_1, encodeFrom]
  | cons a u =>
    cases v with
    | nil => simp [products_nil_right, encodeFrom]
    | cons b v =>
      have hu : a :: u ≠ [] := by simp
      have hv : b :: v ≠ [] := by simp
      rw [dualWord_of_ne_nil _ ((encode_ne_nil false _).mpr hu),
        dualWord_of_ne_nil _ ((encode_ne_nil false _).mpr hv), TrivSqZeroExt.inr_mul_inr]
      have h : [] ∉ (stuffle (a :: u) (b :: v)).map encode := by
        intro he
        obtain ⟨w, hw, he⟩ := List.mem_map.mp he
        have hne : w ≠ [] := fun hnil => empty_not_mem_products (some mergeBlock) _ _ hu (hnil ▸ hw)
        exact (encode_ne_nil false _).mpr hne he
      simpa only [List.map_map] using
        dualCharacter_zero_of_list _ h (separator_stuffle _ _ hu hv)

noncomputable def regularizedWord : Word → Dual[X] :=
  polynomialExtension distinguishedLetter dualWord

theorem regularizedWord_shuffle (u v : Word) :
    ((shuffle u v).map regularizedWord).sum = regularizedWord u * regularizedWord v := by
  let : IsAddTorsionFree Dual := .of_module_rat _
  exact polynomialExtension_product distinguishedLetter dualWord none (by simp)
    dualWord_nil dualWord_shuffle u v

private theorem deleted_encode (χ : Word → Dual) (j : ℕ) (u : List Block) :
    deletedValue distinguishedLetter χ j (encode u) =
      deletedValue distinguishedIndex (χ ∘ encode) j u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    cases u with
    | nil => rfl
    | cons a u =>
      obtain ⟨n, s⟩ := a
      cases n with
      | zero => cases s <;> simp [deletedValue, encodeFrom, ih]
      | succ n => simp [deletedValue, encodeFrom, List.replicate_succ]

theorem regularizedWord_encode (u : List Block) :
    regularizedWord (encode u) =
      polynomialExtension distinguishedIndex (dualWord ∘ encode) u := by
  apply Polynomial.ext
  intro j
  simp [regularizedWord, deleted_encode]

theorem regularizedWord_stuffle (u v : List Block) :
    ((stuffle u v).map (regularizedWord ∘ encode)).sum =
      regularizedWord (encode u) * regularizedWord (encode v) := by
  let : IsAddTorsionFree Dual := .of_module_rat _
  simp only [Function.comp_def, regularizedWord_encode]
  exact polynomialExtension_product distinguishedIndex (dualWord ∘ encode) (some mergeBlock)
    (by
      rintro f hf a c
      have he : mergeBlock = f := by simpa using hf
      subst f
      intro he
      have hn := congrArg Prod.fst he
      change a.1 + c.1 + 1 = 0 at hn
      omega)
    dualWord_nil dualWord_stuffle u v

theorem regularizedWord_admissible (w : Word) (hw : AdmissibleWord w) :
    regularizedWord w = C (dualWord w) := by
  cases w with
  | nil => simp [regularizedWord]
  | cons a w =>
    apply polynomialExtension_of_head_ne
    intro he
    exact hw.2 (by simp [he])

private theorem oneLetter_zero : dualWord [distinguishedLetter] = 0 := by
  simp [dualWord_of_ne_nil, separatorValue, coefficient]

theorem regularizedWord_parameter : regularizedWord [distinguishedLetter] = X := by
  apply Polynomial.ext
  intro j
  cases j with
  | zero => simp [regularizedWord, deletedValue, oneLetter_zero, coeff_X]
  | succ j =>
    cases j <;> simp [regularizedWord, deletedValue, factorialScale, coeff_X]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coefficient_depth_one : coefficient (encodeBinary [7]) = 0 := by
  decide +kernel

theorem dualWord_depth_one (n : ℕ) (s : Bool) : dualWord (encode [(n, s)]) = 0 := by
  rw [dualWord_of_ne_nil _ ((encode_ne_nil false _).mpr (by simp))]
  simp only [separatorValue, liftWord_basis, erase_encodeFrom, List.map_cons, List.map_nil]
  by_cases hn : n = 7
  · simp [hn, coefficient_depth_one]
  · have hlen : (encodeBinary [n]).length ≠ 8 := by
      rw [encodeBinary_length]
      change n + 1 + 0 ≠ 8
      omega
    rw [coefficient, ite_eq_right hlen]
    simp

/-- The exponent in Zhao's regularization operator, before multiplication by the
series for exp(T*u). -/
noncomputable def zhaoCorrection : PowerSeries Dual :=
  PowerSeries.mk fun n =>
    if 2 ≤ n then
      algebraMap ℚ Dual (((-1 : ℚ) ^ n) / n) * dualWord (encode [(n - 1, false)])
    else 0

@[simp] theorem zhaoCorrection_eq_zero : zhaoCorrection = 0 := by
  apply PowerSeries.ext
  intro n
  simp [zhaoCorrection, dualWord_depth_one]

theorem dualCharacter_distribution :
    dualCharacter distributionDifference = TrivSqZeroExt.inr (-1020 : ℚ) := by
  have ha : augmentation distributionDifference = 0 := by
    rw [distributionDifference, map_sub, map_smul, augmentation_zero_of_list]
    · simp [augmentation, distributionWord, encodeFrom]
    · simp [distributionWord, encodeFrom]
  simp [dualCharacter, separator_distribution, ha]

theorem dualCharacter_distribution_ne_zero : dualCharacter distributionDifference ≠ 0 := by
  rw [dualCharacter_distribution]
  intro h
  have := congrArg TrivSqZeroExt.snd h
  norm_num at this

/-- The basis of the regularization domain consists of the empty word and words ending
with a signed letter. -/
def RegularizationWord (w : Word) : Prop := w = [] ∨ EndsInSign w

theorem regularizationWord_tail (a : Letter) (w : Word)
    (h : RegularizationWord (a :: w)) : RegularizationWord w := by
  rcases h with he | he
  · contradiction
  · cases he with
    | last => exact Or.inl rfl
    | cons _ ht => exact Or.inr ht

theorem regularizationWord_single_shuffle (w : Word) (hw : RegularizationWord w)
    (t : Word) (ht : t ∈ shuffle [Letter.sign false] w) : RegularizationWord t := by
  induction w generalizing t with
  | nil =>
    simp [products_nil_right] at ht
    subst t
    exact Or.inr (.last _)
  | cons a w ih =>
    simp only [products_cons, products.eq_1, mergedTerms, List.append_nil,
      List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, List.mem_map] at ht
    rcases ht with rfl | ⟨v, hv, rfl⟩
    · exact Or.inr (.cons _ (hw.resolve_left (by simp)))
    · obtain he | he := ih (regularizationWord_tail _ _ hw) _ hv
      · have hlen := shuffle_length [distinguishedLetter] w v hv
        simp [he] at hlen
        omega
      · exact Or.inr (.cons _ he)

theorem merge_ne_distinguished (f : Block → Block → Block) (hf : f ∈ some mergeBlock)
    (a c : Block) : f a c ≠ (0, false) := by
  have he : mergeBlock = f := by simpa using hf
  subst f
  intro he
  have hn := congrArg Prod.fst he
  change a.1 + c.1 + 1 = 0 at hn
  omega

/-- Two shuffle polynomial characters on the regularization domain agree if they
agree on the unit, the parameter and all admissible words. -/
theorem shufflePolynomialCharacter_unique (F G : Word → Dual[X])
    (hunit : F [] = G [])
    (hparameter : F [distinguishedLetter] = G [distinguishedLetter])
    (hadmissible : ∀ w, AdmissibleWord w → F w = G w)
    (hF : ∀ u v, RegularizationWord u → RegularizationWord v →
      ((shuffle u v).map F).sum = F u * F v)
    (hG : ∀ u v, RegularizationWord u → RegularizationWord v →
      ((shuffle u v).map G).sum = G u * G v)
    (w : Word) (hw : RegularizationWord w) : F w = G w := by
  let : IsAddTorsionFree Dual[X] := .of_module_rat _
  apply multiplicativeExtension_unique distinguishedLetter none (by simp) RegularizationWord
    (regularizationWord_tail _) regularizationWord_single_shuffle F G
    (fun u hu => hF _ u (Or.inr (.last _)) hu)
    (fun u hu => hG _ u (Or.inr (.last _)) hu) hparameter _ w hw
  intro u hu hzero
  cases u with
  | nil => exact hunit
  | cons a u =>
    have hne : a ≠ distinguishedLetter := by
      intro he
      simp [leadingCopies, he] at hzero
    exact hadmissible _ ⟨hu.resolve_left (by simp), by simpa using hne⟩

/-- Two stuffle polynomial characters agree if they agree on the unit, the parameter
and all admissible sequences. -/
theorem stufflePolynomialCharacter_unique (F G : List Block → Dual[X])
    (hunit : F [] = G [])
    (hparameter : F [distinguishedIndex] = G [distinguishedIndex])
    (hadmissible : ∀ u, AdmissibleBlocks u → F u = G u)
    (hF : ∀ u v, ((stuffle u v).map F).sum = F u * F v)
    (hG : ∀ u v, ((stuffle u v).map G).sum = G u * G v)
    (u : List Block) : F u = G u := by
  let : IsAddTorsionFree Dual[X] := .of_module_rat _
  apply multiplicativeExtension_unique distinguishedIndex (some mergeBlock) merge_ne_distinguished
    (fun _ => True) (by simp) (by simp) F G
    (fun u _ => hF _ u) (fun u _ => hG _ u) hparameter _ u trivial
  intro w _ hzero
  cases w with
  | nil => exact hunit
  | cons a w =>
    have hne : a ≠ distinguishedIndex := by
      intro he
      simp [leadingCopies, he] at hzero
    exact hadmissible _ hne

/-- The shuffle extension is forced on its entire domain by its original values and
the indeterminate assigned to the divergent singleton. -/
theorem regularizedWord_shuffle_unique (G : Word → Dual[X])
    (hG_unit : G [] = 1) (hG_parameter : G [distinguishedLetter] = X)
    (hG_admissible : ∀ w, AdmissibleWord w → G w = C (dualWord w))
    (hG_product : ∀ u v, RegularizationWord u → RegularizationWord v →
      ((shuffle u v).map G).sum = G u * G v)
    (w : Word) (hw : RegularizationWord w) : G w = regularizedWord w := by
  exact shufflePolynomialCharacter_unique G regularizedWord
    (by simpa [regularizedWord] using hG_unit)
    (hG_parameter.trans regularizedWord_parameter.symm)
    (fun u hu => (hG_admissible u hu).trans (regularizedWord_admissible u hu).symm)
    hG_product (fun u v _ _ => regularizedWord_shuffle u v) w hw

/-- The stuffle extension is forced on the signed block sequences by the same data. -/
theorem regularizedWord_stuffle_unique (G : List Block → Dual[X])
    (hG_unit : G [] = 1) (hG_parameter : G [distinguishedIndex] = X)
    (hG_admissible : ∀ u, AdmissibleBlocks u → G u = C (dualWord (encode u)))
    (hG_product : ∀ u v, ((stuffle u v).map G).sum = G u * G v)
    (u : List Block) : G u = regularizedWord (encode u) := by
  exact stufflePolynomialCharacter_unique G (regularizedWord ∘ encode)
    (by simpa [regularizedWord, encodeFrom] using hG_unit)
    (hG_parameter.trans regularizedWord_parameter.symm)
    (fun v hv => (hG_admissible v hv).trans
      (regularizedWord_admissible _ ((admissible_encode_iff _).mpr hv)).symm)
    hG_product regularizedWord_stuffle u

/-- The formal power series for exp(T*u), with T the polynomial indeterminate
and u the power-series indeterminate. -/
noncomputable def parameterExponential : PowerSeries Dual[X] :=
  PowerSeries.rescale X (PowerSeries.exp Dual[X])

/-- A zero correction exponent makes the identity operator satisfy Zhao's
defining exponential-series equation. -/
theorem identityOperator_of_zeroCorrection (A : PowerSeries Dual) (hA : A = 0) :
    (PowerSeries.mk fun n => (LinearMap.id : Dual[X] →ₗ[Dual] Dual[X])
      (PowerSeries.coeff n parameterExponential)) =
        PowerSeries.subst (PowerSeries.map C A) (PowerSeries.exp Dual[X]) *
          parameterExponential := by
  rw [hA, map_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp]
  simp
  apply PowerSeries.ext
  intro n
  simp

theorem zhao_identity_operator :
    (PowerSeries.mk fun n => (LinearMap.id : Dual[X] →ₗ[Dual] Dual[X])
      (PowerSeries.coeff n parameterExponential)) =
        PowerSeries.subst (PowerSeries.map C zhaoCorrection) (PowerSeries.exp Dual[X]) *
          parameterExponential :=
  identityOperator_of_zeroCorrection _ zhaoCorrection_eq_zero

/-- The two canonical polynomial regularizations of the dual-number character
coincide, and the character separates the distribution difference. -/
theorem zhao_regularized_witness :
    ∃ (F : Word → Dual[X]) (G : List Block → Dual[X]),
      (∀ u v : Word, ((shuffle u v).map F).sum = F u * F v) ∧
      (∀ u v : List Block, ((stuffle u v).map G).sum = G u * G v) ∧
      (∀ w, AdmissibleWord w → F w = C (dualWord w)) ∧
      (∀ u, G u = F (encode u)) ∧ F [] = 1 ∧ F [distinguishedLetter] = X ∧
      zhaoCorrection = 0 ∧ dualCharacter distributionDifference ≠ 0 :=
  ⟨regularizedWord, regularizedWord ∘ encode, regularizedWord_shuffle, regularizedWord_stuffle,
    regularizedWord_admissible, fun _ => rfl, by simp [regularizedWord],
    regularizedWord_parameter, zhaoCorrection_eq_zero, dualCharacter_distribution_ne_zero⟩

/-- The unit has value one and each nonempty word has the value of the functional
times the square-zero variable. -/
noncomputable def dualFunctionalValue (ℓ : WordSpace →ₗ[ℚ] ℚ) (w : Word) : Dual :=
  if w = [] then 1 else TrivSqZeroExt.inr (ℓ (basis w))

private theorem dualFunctionalValue_product {α : Type*}
    (ℓ : WordSpace →ₗ[ℚ] ℚ) (word : List α → Word)
    (unit_word : word [] = []) (nonempty_word : ∀ u, u ≠ [] → word u ≠ [])
    (merge : Option (α → α → α)) (u v : List α)
    (h : u ≠ [] → v ≠ [] → ℓ (wordSum ((products merge u v).map word)) = 0) :
    ((products merge u v).map (dualFunctionalValue ℓ ∘ word)).sum =
      dualFunctionalValue ℓ (word u) * dualFunctionalValue ℓ (word v) := by
  by_cases hu : u = []
  · subst u
    simp [products.eq_1, dualFunctionalValue, unit_word]
  by_cases hv : v = []
  · subst v
    cases u <;> simp [products_nil_right, products.eq_1, dualFunctionalValue, unit_word]
  rw [dualFunctionalValue, ite_eq_right (nonempty_word _ hu),
    dualFunctionalValue, ite_eq_right (nonempty_word _ hv), TrivSqZeroExt.inr_mul_inr]
  have hs : ((products merge u v).map (dualFunctionalValue ℓ ∘ word)).sum =
      TrivSqZeroExt.inr (ℓ (wordSum ((products merge u v).map word))) := by
    simp only [wordSum, map_list_sum, List.map_map]
    change _ = (TrivSqZeroExt.inrHom ℚ ℚ)
      ((List.map (ℓ ∘ basis ∘ word) (products merge u v)).sum)
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    have htne : t ≠ [] := fun he => empty_not_mem_products merge _ _ hu (he ▸ ht)
    simp [dualFunctionalValue, nonempty_word _ htne]
  rw [hs, h hu hv]
  rfl

/-- Polynomial regularization for an arbitrary functional as in Lemma 2 of the
manuscript. The two polynomial extensions agree and the exponent of the correction
series vanishes. -/
theorem dualFunctional_regularization (ℓ : WordSpace →ₗ[ℚ] ℚ)
    (hdepth : ∀ n s, ℓ (basis (encode [(n, s)])) = 0)
    (hshuffle : ∀ u v, RegularizationWord u → RegularizationWord v →
      u ≠ [] → v ≠ [] → ℓ (wordSum (shuffle u v)) = 0)
    (hstuffle : ∀ u v : List Block, u ≠ [] → v ≠ [] →
      ℓ (wordSum ((stuffle u v).map encode)) = 0) :
    ∃ (F : Word → Dual[X]) (G : List Block → Dual[X]),
      (∀ u v, RegularizationWord u → RegularizationWord v →
        ((shuffle u v).map F).sum = F u * F v) ∧
      (∀ u v, ((stuffle u v).map G).sum = G u * G v) ∧
      (∀ w, AdmissibleWord w → F w = C (dualFunctionalValue ℓ w)) ∧
      (∀ u, G u = F (encode u)) ∧ F [] = 1 ∧ F [distinguishedLetter] = X ∧
      (PowerSeries.mk fun n => if 2 ≤ n then
        algebraMap ℚ Dual (((-1 : ℚ) ^ n) / n) *
          dualFunctionalValue ℓ (encode [(n - 1, false)]) else 0) = 0 := by
  let χ := dualFunctionalValue ℓ
  let F := polynomialExtension distinguishedLetter χ
  let G := polynomialExtension distinguishedIndex (χ ∘ encode)
  let : IsAddTorsionFree Dual := .of_module_rat _
  have hunit : χ [] = 1 := by simp [χ, dualFunctionalValue]
  have hχdepth (n : ℕ) (s : Bool) : χ (encode [(n, s)]) = 0 := by
    have hne := (encode_ne_nil false [(n, s)]).mpr (by simp)
    simp [χ, dualFunctionalValue, hne, hdepth]
  refine ⟨F, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    apply polynomialExtension_product_on distinguishedLetter χ none (by simp)
      RegularizationWord regularizationWord_tail hunit _ u v hu hv
    intro a b ha hb
    exact dualFunctionalValue_product ℓ id rfl (fun _ h => h) none a b
      (by simpa [shuffle] using hshuffle a b ha hb)
  · exact polynomialExtension_product distinguishedIndex (χ ∘ encode) (some mergeBlock)
      merge_ne_distinguished hunit (fun u v =>
        dualFunctionalValue_product ℓ encode rfl (fun _ => (encode_ne_nil false _).mpr)
          (some mergeBlock) u v (hstuffle u v))
  · intro w hw
    cases w with
    | nil => simp [F, χ]
    | cons a w =>
      apply polynomialExtension_of_head_ne
      intro he
      exact hw.2 (by simp [he])
  · intro u
    apply Polynomial.ext
    intro j
    simp [F, G, deleted_encode]
  · simp [F, hunit]
  · exact polynomialExtension_parameter _ _ hunit (hχdepth 0 false)
  · apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_zero]
    change (if 2 ≤ n then _ * χ (encode [(n - 1, false)]) else 0) = 0
    simp [hχdepth]

end Zlobin2
