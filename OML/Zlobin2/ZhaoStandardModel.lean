import OML.Zlobin2.Regularization
import OML.Zlobin2.ShufflePolynomial
import OML.Zlobin2.WeightElevenProducts

namespace Zlobin2

open Polynomial

/-- The dual-number linear functional whose series is (1 + delta F). -/
noncomputable def weightElevenCharacter : WordSpace →ₗ[ℚ] Dual :=
  (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ).toLinearMap.comp augmentation +
    (TrivSqZeroExt.inrHom ℚ ℚ).comp weightElevenPairing

noncomputable def weightElevenCharacterWord (w : Word) : Dual :=
  weightElevenCharacter (basis w)

@[simp] theorem weightElevenCharacterWord_nil : weightElevenCharacterWord [] = 1 := by
  apply TrivSqZeroExt.ext
  · simp [weightElevenCharacterWord, weightElevenCharacter, augmentation]
  · simp [weightElevenCharacterWord, weightElevenCharacter, weightElevenCoefficient]

theorem weightElevenCharacterWord_nonempty (w : Word) (hw : w ≠ []) :
    weightElevenCharacterWord w = TrivSqZeroExt.inr (weightElevenCoefficient w : ℚ) := by
  simp [weightElevenCharacterWord, weightElevenCharacter, augmentation, hw]

private theorem weightElevenCharacterWord_sum (ws : List Word) (h : [] ∉ ws) :
    (ws.map weightElevenCharacterWord).sum =
      TrivSqZeroExt.inr (((ws.map weightElevenCoefficient).sum : ℤ) : ℚ) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : w ≠ [] := fun he => h (he ▸ List.mem_cons_self)
    have hws : [] ∉ ws := fun he => h (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons, weightElevenCharacterWord_nonempty w hw, ih hws,
      Int.cast_add]
    apply TrivSqZeroExt.ext <;> simp

/-- The weight-eleven separator vanishes on products of nonempty shuffle words. -/
def WeightElevenShuffleVanishing : Prop :=
  ∀ (u v : Word), u ≠ [] → v ≠ [] → ((shuffle u v).map weightElevenCoefficient).sum = 0

/-- The harmonic projection vanishes on products of nonempty signed block words. -/
def WeightElevenStuffleVanishing : Prop :=
  ∀ (u v : List Block), u ≠ [] → v ≠ [] →
    (((stuffle u v).map encode).map weightElevenCoefficient).sum = 0

/-- The shuffle character identity follows from vanishing on nonempty shuffle products. -/
theorem weightElevenCharacterWord_shuffle
    (hcheck : WeightElevenShuffleVanishing)
    (u v : Word) :
    ((shuffle u v).map weightElevenCharacterWord).sum =
      weightElevenCharacterWord u * weightElevenCharacterWord v := by
  by_cases hu : u = []
  · subst u
    simp [products.eq_1]
  by_cases hv : v = []
  · subst v
    cases u <;> simp [products.eq_1, products_nil_right]
  rw [weightElevenCharacterWord_nonempty u hu, weightElevenCharacterWord_nonempty v hv,
    TrivSqZeroExt.inr_mul_inr,
    weightElevenCharacterWord_sum _ (empty_not_mem_products none _ _ hu),
    hcheck u v hu hv]
  simp

/-- The stuffle character identity follows from vanishing on nonempty stuffle products. -/
theorem weightElevenCharacterWord_stuffle
    (hcheck : WeightElevenStuffleVanishing)
    (u v : List Block) :
    ((stuffle u v).map (weightElevenCharacterWord ∘ encode)).sum =
      weightElevenCharacterWord (encode u) * weightElevenCharacterWord (encode v) := by
  by_cases hu : u = []
  · subst u
    simp [products.eq_1, encodeFrom]
  by_cases hv : v = []
  · subst v
    cases u <;> simp [products.eq_1, products_nil_right, encodeFrom]
  have hm : [] ∉ (stuffle u v).map encode := by
    intro he
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp he
    have hne : w ≠ [] := fun hn => empty_not_mem_products (some mergeBlock) u v hu (hn ▸ hw)
    exact (encode_ne_nil false w).mpr hne hwe
  rw [weightElevenCharacterWord_nonempty _ ((encode_ne_nil false u).mpr hu),
    weightElevenCharacterWord_nonempty _ ((encode_ne_nil false v).mpr hv),
    TrivSqZeroExt.inr_mul_inr, ← List.map_map, weightElevenCharacterWord_sum _ hm,
    hcheck u v hu hv]
  simp

private theorem weightElevenCharacter_wordSum (ws : List Word) :
    weightElevenCharacter (wordSum ws) = (ws.map weightElevenCharacterWord).sum := by
  simp only [wordSum, map_list_sum, List.map_map, Function.comp_def]
  rfl

private theorem weightElevenCharacter_shuffleProduct
    (hcheck : WeightElevenShuffleVanishing)
    (p q : WordSpace) :
    weightElevenCharacter (shuffleProduct p q) = weightElevenCharacter p * weightElevenCharacter q := by
  have hs (w : Word) (c : ℚ) : Finsupp.single w c = c • basis w := by
    simp [Finsupp.smul_single, basis]
  induction p using Finsupp.induction_linear generalizing q with
  | zero => simp
  | add p p' hp hp' => simp [hp, hp', add_mul]
  | single u c =>
    rw [hs, map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_mul_assoc]
    congr 1
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [hq, hq', mul_add]
    | single v d =>
      rw [hs, map_smul, map_smul, map_smul, mul_smul_comm]
      congr 1
      rw [shuffleProduct_basis, weightElevenCharacter_wordSum]
      exact weightElevenCharacterWord_shuffle hcheck u v

open scoped ShuffleAlgebra in
/-- The ordinary shuffle character extends multiplicatively to the whole word algebra. -/
noncomputable def weightElevenShuffleHom
    (hcheck : WeightElevenShuffleVanishing) :
    WordSpace →ₐ[ℚ] Dual :=
  AlgHom.ofLinearMap weightElevenCharacter weightElevenCharacterWord_nil
    (weightElevenCharacter_shuffleProduct hcheck)

theorem weightElevenCharacter_comparison
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing)
    (u v : List Block) : weightElevenCharacter (comparison u v) = 0 := by
  rw [comparison, map_sub, weightElevenCharacter_wordSum, weightElevenCharacter_wordSum,
    List.map_map, weightElevenCharacterWord_stuffle ht, weightElevenCharacterWord_shuffle hs, sub_self]

open scoped ShuffleAlgebra in
/-- The model kills the convergent and mixed comparisons, including their products
with arbitrary elements of the full shuffle algebra. -/
theorem weightElevenCharacter_fullIdeal
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing)
    {p : WordSpace} (hp : p ∈ ShuffleAlgebra.fullIdeal) : weightElevenCharacter p = 0 := by
  have h : ShuffleAlgebra.fullIdeal ≤ RingHom.ker (weightElevenShuffleHom hs).toRingHom := by
    apply Ideal.span_le.mpr
    intro r hr
    change weightElevenCharacter r = 0
    rcases hr with ⟨u, v, _, _, rfl⟩ | ⟨v, _, rfl⟩
    all_goals exact weightElevenCharacter_comparison hs ht _ _
  exact h hp

/-- The unique polynomial extension prescribed by leading positive sign deletion. -/
noncomputable def weightElevenRegularizedWord (w : Word) : Dual[X] :=
  polynomialExtension (.sign false) weightElevenCharacterWord w

private theorem deletedValue_encode_weightEleven (j : ℕ) (u : List Block) :
    deletedValue (.sign false) weightElevenCharacterWord j (encode u) =
      deletedValue (0, false) (weightElevenCharacterWord ∘ encode) j u := by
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

theorem weightElevenRegularizedWord_encode (u : List Block) :
    weightElevenRegularizedWord (encode u) =
      polynomialExtension (0, false) (weightElevenCharacterWord ∘ encode) u := by
  apply Polynomial.ext
  intro j
  simp [weightElevenRegularizedWord, deletedValue_encode_weightEleven]

theorem weightElevenRegularizedWord_shuffle
    (hcheck : WeightElevenShuffleVanishing)
    (u v : Word) :
    ((shuffle u v).map weightElevenRegularizedWord).sum =
      weightElevenRegularizedWord u * weightElevenRegularizedWord v := by
  let : IsAddTorsionFree Dual := .of_module_rat _
  exact polynomialExtension_product (.sign false) weightElevenCharacterWord none (by simp)
    weightElevenCharacterWord_nil (weightElevenCharacterWord_shuffle hcheck) u v

theorem weightElevenRegularizedWord_stuffle
    (hcheck : WeightElevenStuffleVanishing)
    (u v : List Block) :
    ((stuffle u v).map (weightElevenRegularizedWord ∘ encode)).sum =
      weightElevenRegularizedWord (encode u) * weightElevenRegularizedWord (encode v) := by
  let : IsAddTorsionFree Dual := .of_module_rat _
  simp only [Function.comp_def, weightElevenRegularizedWord_encode]
  exact polynomialExtension_product (0, false) (weightElevenCharacterWord ∘ encode) (some mergeBlock)
    (by
      simp only [Option.mem_some_iff]
      rintro f rfl a b he
      have hn := congrArg Prod.fst he
      change a.1 + b.1 + 1 = 0 at hn
      omega)
    weightElevenCharacterWord_nil (weightElevenCharacterWord_stuffle hcheck) u v

theorem weightElevenCharacterWord_depth_one (n : ℕ) (s : Bool) :
    weightElevenCharacterWord (encode [(n, s)]) = 0 := by
  rw [weightElevenCharacterWord_nonempty _ ((encode_ne_nil false _).mpr (by simp))]
  simp only [encodeFrom, Bool.false_xor]
  suffices weightElevenCoefficient (List.replicate n .zero ++ [.sign s]) = 0 by simp [this]
  by_cases hn : n = 10
  · subst n
    cases s
    · exact weightEleven_depthOne.1
    · exact weightEleven_depthOne.2
  · have hl : (List.replicate n Letter.zero ++ [Letter.sign s]).length ≠ 11 := by simp; omega
    rw [weightElevenCoefficient, ite_eq_right hl]

open scoped ShuffleAlgebra in
theorem weightElevenShuffleHom_normalized_unique
    (hs : WeightElevenShuffleVanishing)
    (g : WordSpace →ₐ[ℚ] Dual)
    (h : ∀ x : ShuffleAlgebra.admissibleAlgebra, g x.val = weightElevenCharacter x.val)
    (hp : g (basis [.sign false]) = 0) (hz : g (basis [.zero]) = 0) :
    g = weightElevenShuffleHom hs := by
  apply ShuffleAlgebra.boundaryAlgHom_ext h
  · rw [hp]
    exact (weightElevenCharacterWord_depth_one 0 false).symm
  · rw [hz]
    change 0 = weightElevenCharacterWord [.zero]
    rw [weightElevenCharacterWord_nonempty _ (by simp)]
    simp [weightElevenCoefficient]

/-- Power applied coefficientwise to the normalized shuffle series. -/
noncomputable def zhaoPowerDual (I : Word → Dual) (w : BinaryWord) : Dual :=
  (2 ^ w.count false : ℚ) • ((zhaoSignLifts w).map I).sum

/-- Inclusion applied coefficientwise to the normalized shuffle series. -/
noncomputable def zhaoInclusionDual (I : Word → Dual) (w : BinaryWord) : Dual :=
  I (zhaoBinaryRepresentative w)

private theorem zhaoPowerDual_weightEleven_nonempty (w : BinaryWord) (hw : w ≠ []) :
    zhaoPowerDual weightElevenCharacterWord w =
      TrivSqZeroExt.inr (zhaoPowerCoefficient weightElevenCoefficient w : ℚ) := by
  have h : [] ∉ zhaoSignLifts w := by
    intro he
    exact hw (List.length_eq_zero_iff.mp (zhaoSignLift_length he).symm)
  rw [zhaoPowerDual, weightElevenCharacterWord_sum _ h, zhaoPowerCoefficient]
  apply TrivSqZeroExt.ext <;> simp

private theorem zhaoInclusionDual_weightEleven_nonempty (w : BinaryWord) (hw : w ≠ []) :
    zhaoInclusionDual weightElevenCharacterWord w =
      TrivSqZeroExt.inr (zhaoInclusionCoefficient weightElevenCoefficient w : ℚ) := by
  unfold zhaoInclusionDual zhaoInclusionCoefficient
  apply weightElevenCharacterWord_nonempty
  cases w <;> simp_all [zhaoBinaryRepresentative]

/-- The two projected normalized series have equal coefficients. The level-two
distribution correction is trivial because the value on the negative letter is zero. -/
theorem weightElevenCharacter_distribution (w : BinaryWord) :
    zhaoPowerDual weightElevenCharacterWord w = zhaoInclusionDual weightElevenCharacterWord w := by
  by_cases hw : w = []
  · subst w
    simp [zhaoPowerDual, zhaoInclusionDual, zhaoSignLifts, zhaoBinaryRepresentative]
  · rw [zhaoPowerDual_weightEleven_nonempty w hw, zhaoInclusionDual_weightEleven_nonempty w hw,
      weightEleven_distribution]

open scoped ShuffleAlgebra BigOperators in
/-- The coefficient of the regularized distribution equation at a binary word.
The initial positive letters can come from the exponential in the negative letter's value. -/
noncomputable def zhaoDistributionRelation (w : BinaryWord) : WordSpace :=
  (2 ^ w.count false : ℚ) • wordSum (zhaoSignLifts w) -
    ∑ j ∈ Finset.range (w.length + 1),
      if (w.take j).all id then
        ((j.factorial : ℚ)⁻¹) • (basis [.sign true] ^ j *
          basis (zhaoBinaryRepresentative (w.drop j)))
      else 0

open scoped ShuffleAlgebra BigOperators in
theorem weightElevenCharacter_kills_distribution
    (hs : WeightElevenShuffleVanishing)
    (w : BinaryWord) : weightElevenCharacter (zhaoDistributionRelation w) = 0 := by
  let f := weightElevenShuffleHom hs
  have hf (x : WordSpace) : f x = weightElevenCharacter x := rfl
  have hz : f (basis [.sign true]) = 0 := weightElevenCharacterWord_depth_one 0 true
  have hleft : f ((2 ^ w.count false : ℚ) • wordSum (zhaoSignLifts w)) =
      zhaoPowerDual weightElevenCharacterWord w := by
    rw [map_smul, hf, weightElevenCharacter_wordSum, zhaoPowerDual]
  have hright : f (∑ j ∈ Finset.range (w.length + 1),
      if (w.take j).all id then
        ((j.factorial : ℚ)⁻¹) • (basis [.sign true] ^ j *
          basis (zhaoBinaryRepresentative (w.drop j)))
      else 0) = zhaoInclusionDual weightElevenCharacterWord w := by
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [hf, zhaoInclusionDual, weightElevenCharacterWord]
    · intro j _ hj
      split
      · rw [map_smul, map_mul, map_pow, hz, zero_pow hj, zero_mul, smul_zero]
      · exact map_zero f
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  rw [← hf, zhaoDistributionRelation, map_sub, hleft, hright, weightElevenCharacter_distribution,
    sub_self]

open scoped ShuffleAlgebra in
/-- The ideal generated by the full finite and mixed comparisons, boundary
normalization, and the level-two regularized distribution equations. -/
noncomputable def zhaoNormalizedComparisonIdeal : Ideal WordSpace :=
  ShuffleAlgebra.fullIdeal ⊔ Ideal.span
    (Set.range zhaoDistributionRelation ∪ {basis [.zero], basis [.sign false]})

open scoped ShuffleAlgebra in
theorem weightElevenCharacter_kills_normalizedComparisonIdeal
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing)
    {p : WordSpace} (hp : p ∈ zhaoNormalizedComparisonIdeal) : weightElevenCharacter p = 0 := by
  have h : zhaoNormalizedComparisonIdeal ≤ RingHom.ker (weightElevenShuffleHom hs).toRingHom := by
    apply sup_le
    · intro r hr
      exact weightElevenCharacter_fullIdeal hs ht hr
    · apply Ideal.span_le.mpr
      intro r hr
      change weightElevenCharacter r = 0
      rcases hr with ⟨w, rfl⟩ | he
      · exact weightElevenCharacter_kills_distribution hs w
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · change weightElevenCharacterWord [.zero] = 0
          rw [weightElevenCharacterWord_nonempty _ (by simp)]
          simp [weightElevenCoefficient]
        · exact weightElevenCharacterWord_depth_one 0 false
  exact h hp

open scoped ShuffleAlgebra in
/-- Factor the witness through the quotient by the normalized comparison ideal. -/
noncomputable def weightElevenNormalizedComparisonHom
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing) :
    WordSpace ⧸ zhaoNormalizedComparisonIdeal →ₐ[ℚ] Dual :=
  Ideal.Quotient.liftₐ zhaoNormalizedComparisonIdeal (weightElevenShuffleHom hs)
    (fun _ hp => weightElevenCharacter_kills_normalizedComparisonIdeal hs ht hp)

private theorem negativeLetter_evenCutoff (k : ℕ) :
    outerCutoff (2 * k + 2) [(0, true)] ≤ -(1 / 2 : ℝ) := by
  induction k with
  | zero => norm_num [outerCutoff, indexFactor, signValue]
  | succ k ih =>
    have hodd : indexFactor (0, true) (2 * k + 3) = -1 / (2 * (k : ℝ) + 3) := by
      norm_num [indexFactor, signValue, pow_add, pow_mul]
    have heven : indexFactor (0, true) (2 * k + 4) = 1 / (2 * (k : ℝ) + 4) := by
      norm_num [indexFactor, signValue, pow_add, pow_mul]
    have hpair : indexFactor (0, true) (2 * k + 3) + indexFactor (0, true) (2 * k + 4) ≤ 0 := by
      rw [hodd, heven, neg_div]
      have h := one_div_le_one_div_of_le (by positivity : 0 < 2 * (k : ℝ) + 3)
        (by linarith : 2 * (k : ℝ) + 3 ≤ 2 * (k : ℝ) + 4)
      linarith
    rw [show 2 * (k + 1) + 2 = (2 * k + 2 + 1) + 1 by omega,
      outerCutoff_succ_cons, outerCutoff_succ_cons, outerCutoff_nil, outerCutoff_nil,
      mul_one, mul_one]
    change outerCutoff (2 * k + 2) [(0, true)] + indexFactor (0, true) (2 * k + 3) +
      indexFactor (0, true) (2 * k + 4) ≤ _
    linarith

/-- The unique admissible weight-one letter has nonzero numerical evaluation. -/
theorem negativeLetter_outerCutoffValue_ne_zero : outerCutoffValue [(0, true)] ≠ 0 := by
  have hu : AdmissibleBlocks [(0, true)] := by simp [AdmissibleBlocks]
  have hidx : Filter.Tendsto (fun k : ℕ => 2 * k + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 2; omega) Filter.tendsto_id
  have hlim := (tendsto_outerCutoffValue [(0, true)] (.inr hu)).comp hidx
  have h := le_of_tendsto hlim (Filter.Eventually.of_forall negativeLetter_evenCutoff)
  linarith

theorem negativeLetter_weightOne_relation (q : ℚ) :
    (q : ℝ) * outerCutoffValue [(0, true)] = 0 ↔ q = 0 := by
  rw [mul_eq_zero, or_iff_left negativeLetter_outerCutoffValue_ne_zero, Rat.cast_eq_zero]

theorem weightElevenRegularizedWord_admissible (w : Word) (hw : AdmissibleWord w) :
    weightElevenRegularizedWord w = C (weightElevenCharacterWord w) := by
  cases w with
  | nil => simp [weightElevenRegularizedWord]
  | cons a w =>
    apply polynomialExtension_of_head_ne
    intro he
    exact hw.2 (by simp [he])

theorem weightElevenRegularizedWord_parameter :
    weightElevenRegularizedWord [.sign false] = X := by
  have hz : weightElevenCharacterWord [.sign false] = 0 := weightElevenCharacterWord_depth_one 0 false
  apply Polynomial.ext
  intro j
  cases j with
  | zero => simp [weightElevenRegularizedWord, deletedValue, hz, coeff_X]
  | succ j =>
    cases j <;> simp [weightElevenRegularizedWord, deletedValue, factorialScale, coeff_X]

/-- The exponent in the double-shuffle regularization correction is zero. -/
noncomputable def weightElevenRegularizationExponent : PowerSeries Dual :=
  PowerSeries.mk fun n =>
    if 2 ≤ n then
      algebraMap ℚ Dual (((-1 : ℚ) ^ n) / n) * weightElevenCharacterWord (encode [(n - 1, false)])
    else 0

@[simp] theorem weightElevenRegularizationExponent_eq_zero :
    weightElevenRegularizationExponent = 0 := by
  apply PowerSeries.ext
  intro n
  simp [weightElevenRegularizationExponent, weightElevenCharacterWord_depth_one]

theorem weightElevenRegularization_identity :
    (PowerSeries.mk fun n => (LinearMap.id : Dual[X] →ₗ[Dual] Dual[X])
      (PowerSeries.coeff n parameterExponential)) =
        PowerSeries.subst (PowerSeries.map C weightElevenRegularizationExponent)
          (PowerSeries.exp Dual[X]) * parameterExponential := by
  rw [weightElevenRegularizationExponent_eq_zero, map_zero,
    PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]
  simp
  apply PowerSeries.ext
  intro n
  simp

theorem weightElevenCharacter_difference :
    weightElevenCharacter dualityDifference = TrivSqZeroExt.inr (57316 : ℚ) := by
  have h (u : List Block) (hu : u ≠ []) : augmentation (basis (encode u)) = 0 := by
    simp [augmentation, (encode_ne_nil false _).mpr hu]
  have hz : augmentation dualityDifference = 0 := by
    simp [dualityDifference, dualityLeft, dualityRight, h, dualityLeftBlocks, dualityRightBlocks]
  simp [weightElevenCharacter, hz, weightElevenPairing_difference]

theorem weightElevenCharacter_difference_ne_zero :
    weightElevenCharacter dualityDifference ≠ 0 := by
  rw [weightElevenCharacter_difference]
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  norm_num at hs

theorem dualityDifference_mem_admissibleSpace : dualityDifference ∈ admissibleSpace := by
  have h (u : List Block) (hu : AdmissibleBlocks u) : basis (encode u) ∈ admissibleSpace :=
    Submodule.subset_span ⟨encode u, Or.inr ((admissible_encode_iff u).mpr hu), rfl⟩
  have hl (s : Bool) : AdmissibleBlocks (dualityLeftBlocks s) := by
    simp [AdmissibleBlocks, dualityLeftBlocks]
  have hr (s t : Bool) : AdmissibleBlocks (dualityRightBlocks s t) := by
    simp [AdmissibleBlocks, dualityRightBlocks]
  unfold dualityDifference dualityLeft dualityRight
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (h _ (hl true)) (h _ (hl false)))
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (h _ (hr false false)) (h _ (hr false true))) (h _ (hr true false))) (h _ (hr true true)))

open scoped ShuffleAlgebra in
theorem dualityDifference_outside_normalizedComparisonIdeal
    (hs : WeightElevenShuffleVanishing)
    (ht : WeightElevenStuffleVanishing) :
    dualityDifference ∉ zhaoNormalizedComparisonIdeal := by
  intro h
  exact weightElevenCharacter_difference_ne_zero
    (weightElevenCharacter_kills_normalizedComparisonIdeal hs ht h)

/-- The two regularized characters and their nonzero witness, from the two product vanishing identities. -/
theorem weightEleven_regularized_witness_of_vanishing
    (hshuffle : WeightElevenShuffleVanishing)
    (hstuffle : WeightElevenStuffleVanishing) :
    ∃ (F : Word → Dual[X]) (G : List Block → Dual[X]),
      (∀ u v : Word, ((shuffle u v).map F).sum = F u * F v) ∧
      (∀ u v : List Block, ((stuffle u v).map G).sum = G u * G v) ∧
      (∀ w, AdmissibleWord w → F w = C (weightElevenCharacterWord w)) ∧
      (∀ u, G u = F (encode u)) ∧ F [] = 1 ∧ F [.sign false] = X ∧
      weightElevenRegularizationExponent = 0 ∧ weightElevenCharacter dualityDifference ≠ 0 :=
  ⟨weightElevenRegularizedWord, weightElevenRegularizedWord ∘ encode,
    weightElevenRegularizedWord_shuffle hshuffle, weightElevenRegularizedWord_stuffle hstuffle,
    weightElevenRegularizedWord_admissible, fun _ => rfl, by simp [weightElevenRegularizedWord],
    weightElevenRegularizedWord_parameter, weightElevenRegularizationExponent_eq_zero,
    weightElevenCharacter_difference_ne_zero⟩

theorem weightEleven_regularized_witness_of_checks
    (hshuffle : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (hstuffle : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true) :
    ∃ (F : Word → Dual[X]) (G : List Block → Dual[X]),
      (∀ u v : Word, ((shuffle u v).map F).sum = F u * F v) ∧
      (∀ u v : List Block, ((stuffle u v).map G).sum = G u * G v) ∧
      (∀ w, AdmissibleWord w → F w = C (weightElevenCharacterWord w)) ∧
      (∀ u, G u = F (encode u)) ∧ F [] = 1 ∧ F [.sign false] = X ∧
      weightElevenRegularizationExponent = 0 ∧ weightElevenCharacter dualityDifference ≠ 0 :=
  weightEleven_regularized_witness_of_vanishing (weightEleven_shuffle_of_short_checks hshuffle)
    (weightEleven_stuffle_of_short_checks hstuffle)

end Zlobin2
