import OML.Zlobin2.NumericalShuffleAsymptotic
import OML.Zlobin2.AbelDistribution

namespace Zlobin2

open Filter Polynomial
open scoped ShuffleAlgebra Topology

/-- Sum every integral sign lift of a binary word, with the factor of two
for each zero in the power map. -/
noncomputable def zhaoPowerWord (w : BinaryWord) : WordSpace :=
  (2 ^ w.count false : ℚ) • wordSum (zhaoSignLifts w)

private theorem lifts_wordSum_regularization (ps : List ℕ) :
    wordSum (zhaoSignLifts (encodeBinary ps)) ∈ ShuffleAlgebra.regularizationSpace := by
  unfold wordSum
  apply list_sum_mem
  intro p hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  have hl := (signedChoices_encode_lifts ps false).mem_iff.mpr hw
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
  apply Submodule.subset_span
  refine ⟨encode u, ?_, rfl⟩
  cases u with
  | nil => exact Or.inl rfl
  | cons a u => exact Or.inr (encodeFrom_ends false _ (by simp))

private theorem representative_regularization (ps : List ℕ) :
    basis (zhaoBinaryRepresentative (encodeBinary ps)) ∈ ShuffleAlgebra.regularizationSpace := by
  rw [binaryRepresentative_positive]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  cases ps with
  | nil => exact Or.inl rfl
  | cons p ps => exact Or.inr (encodeFrom_ends false _ (by simp))

private theorem powerWord_interior (ps : List ℕ) {t : ℝ} (ht : ‖t‖ < 1) :
    interiorWordEvaluation t (zhaoPowerWord (encodeBinary ps)) =
      interiorWordEvaluation (t ^ 2) (basis (zhaoBinaryRepresentative (encodeBinary ps))) := by
  rw [zhaoPowerWord, map_smul, encodeBinary_count_zero, binaryRepresentative_positive,
    interiorWordEvaluation_basis, wordPowerSeries_encode]
  have hsum : interiorWordEvaluation t (wordSum (zhaoSignLifts (encodeBinary ps))) =
      ((signedChoices ps).map (outerPowerSeries t)).sum := by
    rw [wordSum, map_list_sum, List.map_map]
    have h := ((signedChoices_encode_lifts ps false).map
      (interiorWordEvaluation t ∘ basis)).sum_eq
    rw [← h, List.map_map]
    simp only [Function.comp_def, interiorWordEvaluation_basis, wordPowerSeries_encode]
  rw [hsum]
  simpa only [Rat.smul_def, Rat.cast_pow, Rat.cast_ofNat] using outerPowerSeries_distribution ps ht

private theorem tendsto_square_from_left :
    Tendsto (fun t : ℝ => t ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    simpa using h.pow 2
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact pow_lt_one₀ ht.1.le ht.2 (by decide)

/-- The two projected shuffle polynomials agree after translating the inclusion
parameter by the endpoint shift. This holds for every composition, including
compositions with arbitrary initial runs of exponent one. -/
theorem numericalZhao_power_polynomial (ps : List ℕ) :
    numericalShufflePolynomial (zhaoPowerWord (encodeBinary ps)) =
      (numericalShufflePolynomial (basis (zhaoBinaryRepresentative (encodeBinary ps)))).comp
        (X + C (-Real.log 2)) := by
  let x : ShuffleAlgebra.regularizationAlgebra :=
    ⟨zhaoPowerWord (encodeBinary ps), ShuffleAlgebra.regularizationSpace.smul_mem _
      (lifts_wordSum_regularization ps)⟩
  let y : ShuffleAlgebra.regularizationAlgebra := ⟨_, representative_regularization ps⟩
  let P := numericalShufflePolynomial x.val
  let Q := numericalShufflePolynomial y.val
  change P = Q.comp (X + C (-Real.log 2))
  apply polynomial_eq_of_harmonicParameter_error
  have hx := numericalShufflePolynomial_asymptotic x
  have hy := (numericalShufflePolynomial_asymptotic y).comp tendsto_square_from_left
  have hs := tendsto_polynomial_harmonic_square_shift Q
  have hl := (hy.add hs).sub hx
  rw [zero_add, sub_zero] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht' : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  have he : interiorWordEvaluation t x.val = interiorWordEvaluation (t ^ 2) y.val :=
    powerWord_interior ps ht'
  simp only [Function.comp_apply, eval_comp, eval_add, eval_X, eval_C]
  rw [← he]
  change interiorWordEvaluation t x.val - Q.eval (harmonicParameter (t ^ 2)) +
      (Q.eval (harmonicParameter (t ^ 2)) - Q.eval (harmonicParameter t - Real.log 2)) -
        (interiorWordEvaluation t x.val - P.eval (harmonicParameter t)) =
    P.eval (harmonicParameter t) - Q.eval (harmonicParameter t + -Real.log 2)
  rw [← sub_eq_add_neg]
  ring

private theorem lifts_shuffle_zero_sum {A : Type*} [AddCommMonoid A] (f : Word → A)
    (w : BinaryWord) :
    ((shuffle [false] w).map fun v => ((zhaoSignLifts v).map f).sum).sum =
      ((zhaoSignLifts w).map fun u => ((shuffle [.zero] u).map f).sum).sum := by
  induction w generalizing f with
  | nil => simp [zhaoSignLifts, shuffle_nil_right]; rfl
  | cons a w ih =>
    cases a
    · simp [shuffle_singleton_cons, zhaoSignLifts, List.map_map, Function.comp_def,
        ← List.sum_map_add, ih]
      rfl
    · simp [shuffle_singleton_cons, zhaoSignLifts, List.map_map, Function.comp_def,
        ← List.sum_map_add, ih, add_left_comm, add_assoc]
      rfl

private theorem shuffle_zero_count (w t : BinaryWord) (ht : t ∈ shuffle [false] w) :
    t.count false = w.count false + 1 := by
  induction w generalizing t with
  | nil =>
    have h : t = [false] := by simpa using ht
    simp [h]
  | cons a w ih =>
    rw [shuffle_singleton_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      cases a <;> simp [ih u hu, Nat.add_comm]

private theorem numericalShufflePolynomial_word_mul (u v : Word) :
    ((shuffle u v).map fun w => numericalShufflePolynomial (basis w)).sum =
      numericalShufflePolynomial (basis u) * numericalShufflePolynomial (basis v) := by
  have h := numericalShufflePolynomial.map_mul (basis u) (basis v)
  change numericalShufflePolynomial (shuffleProduct (basis u) (basis v)) =
    numericalShufflePolynomial (basis u) * numericalShufflePolynomial (basis v) at h
  simpa only [shuffleProduct_basis, wordSum, map_list_sum, List.map_map, Function.comp_def] using h

private theorem shuffle_zero_power (w : BinaryWord) :
    ((shuffle [false] w).map fun v => numericalShufflePolynomial (zhaoPowerWord v)).sum = 0 := by
  let c : ℚ := 2 ^ (w.count false + 1)
  let f := fun u => numericalShufflePolynomial (basis u)
  rw [show ((shuffle [false] w).map fun v => numericalShufflePolynomial (zhaoPowerWord v)) =
      (shuffle [false] w).map (fun v => c • ((zhaoSignLifts v).map f).sum) from by
    apply List.map_congr_left
    intro v hv
    simp only [zhaoPowerWord, map_smul, wordSum, map_list_sum, List.map_map, Function.comp_def,
      c, shuffle_zero_count w v hv, f]]
  change ((shuffle [false] w).map ((c • ·) ∘ (fun v => ((zhaoSignLifts v).map f).sum))).sum = 0
  rw [← List.map_map, ← List.smul_sum, lifts_shuffle_zero_sum]
  simp [f, numericalShufflePolynomial_word_mul, numericalShufflePolynomial_zero]

private theorem shuffle_zero_inclusion (w : BinaryWord) :
    ((shuffle [false] w).map fun v =>
      (numericalShufflePolynomial (basis (zhaoBinaryRepresentative v))).comp
        (X + C (-Real.log 2))).sum = 0 := by
  have hmap := map_products (fun s : Bool => if s then Letter.sign false else Letter.zero)
    none none (by simp) [false] w
  change ((shuffle [false] w).map zhaoBinaryRepresentative) =
    shuffle [.zero] (zhaoBinaryRepresentative w) at hmap
  let E : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (X + C (-Real.log 2))
  have he (P : ℝ[X]) : P.comp (X + C (-Real.log 2)) = E P := rfl
  simp only [he]
  let f := fun u => numericalShufflePolynomial (basis u)
  change ((shuffle [false] w).map (E ∘ (f ∘ zhaoBinaryRepresentative))).sum = 0
  rw [← List.map_map, ← map_list_sum, ← List.map_map, hmap]
  change E (((shuffle [.zero] (zhaoBinaryRepresentative w)).map f).sum) = 0
  rw [show ((shuffle [.zero] (zhaoBinaryRepresentative w)).map f).sum = _ from
    numericalShufflePolynomial_word_mul _ _, numericalShufflePolynomial_zero, zero_mul, map_zero]

private theorem encodeBinary_snoc_true (w : BinaryWord) :
    ∃ ps, encodeBinary ps = w ++ [true] := by
  have h : ∀ v, EndsInSign (zhaoBinaryRepresentative (v ++ [true])) := by
    intro v
    induction v with
    | nil => exact .last _
    | cons a v ih => exact .cons _ ih
  obtain ⟨u, _, hu⟩ := (h w).exists_encodeFrom false
  refine ⟨u.map Prod.fst, ?_⟩
  have he := congrArg (List.map eraseSign) hu
  rw [erase_encodeFrom] at he
  suffices hh : ∀ v : BinaryWord, (zhaoBinaryRepresentative v).map eraseSign = v by
    exact he.trans (hh _)
  intro v
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases a <;> change _ :: (zhaoBinaryRepresentative v).map eraseSign = _ :: v <;> rw [ih] <;> rfl

/-- Insertion of a zero letter extends the polynomial distribution identity
from the regularization domain to integral words with trailing zeros. -/
theorem numericalZhao_power_polynomial_all (w : BinaryWord) :
    numericalShufflePolynomial (zhaoPowerWord w) =
      (numericalShufflePolynomial (basis (zhaoBinaryRepresentative w))).comp
        (X + C (-Real.log 2)) := by
  let F v := numericalShufflePolynomial (zhaoPowerWord v)
  let G v := (numericalShufflePolynomial (basis (zhaoBinaryRepresentative v))).comp
    (X + C (-Real.log 2))
  let D v := F v - G v
  have hzero (v : BinaryWord) : ((shuffle [false] v).map D).sum = 0 := by
    have hsum (xs : List BinaryWord) :
        (xs.map D).sum = (xs.map F).sum - (xs.map G).sum := by
      induction xs with
      | nil => simp
      | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, D]; ring
    rw [hsum, shuffle_zero_power v, shuffle_zero_inclusion v, sub_self]
  have hmain : ∀ n r, leadingCopies false r = n → D r.reverse = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r hr
      cases r with
      | nil =>
        exact sub_eq_zero.mpr (numericalZhao_power_polynomial [])
      | cons a r =>
        cases a
        · have hn : leadingCopies false r + 1 = n := by simpa [leadingCopies] using hr
          obtain ⟨rest, he, hrest⟩ := singleton_products_leading false none (by simp) r
          change shuffle [false] r = _ at he
          have hperm := shuffle_singleton_reverse false r
          rw [he, List.map_append, List.map_replicate] at hperm
          have hsum := (hperm.map D).sum_eq
          rw [hzero, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate] at hsum
          have hrestzero : ((rest.map List.reverse).map D).sum = 0 := by
            apply List.sum_eq_zero
            intro p hp
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            exact ih _ ((hrest u hu).trans_lt (by omega)) u rfl
          rw [hrestzero, add_zero] at hsum
          let : IsAddTorsionFree ℝ[X] := .of_module_rat _
          exact (smul_right_inj (Nat.succ_ne_zero (leadingCopies false r))).mp (by simpa using hsum)
        · rw [List.reverse_cons]
          obtain ⟨ps, hps⟩ := encodeBinary_snoc_true r.reverse
          rw [← hps]
          exact sub_eq_zero.mpr (numericalZhao_power_polynomial ps)
  change F w = G w
  apply sub_eq_zero.mp
  exact (show D w = 0 by simpa only [List.reverse_reverse] using hmain _ w.reverse rfl)

theorem numericalNormalizedShuffle_negative :
    numericalNormalizedShuffle (basis [.sign true]) = -Real.log 2 := by
  let a : ShuffleAlgebra.admissibleAlgebra :=
    ⟨basis [.sign true], Submodule.subset_span
      ⟨_, Or.inr ⟨.last _, by simp⟩, rfl⟩⟩
  rw [numericalNormalizedShuffle_admissible a]
  change outerWordEvaluation (basis (encode [(0, true)])) = _
  rw [outerWordEvaluation_encode]
  have hf : Tendsto (fun t : ℝ => -Real.log (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (-Real.log 2)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    have h := (ht.const_add 1).log (by norm_num : (1 : ℝ) + 1 ≠ 0)
    simpa [show 1 + 1 = (2 : ℝ) by norm_num] using h.neg
  apply tendsto_nhds_unique (tendsto_outerPowerSeries _ (.inr (by simp [AdmissibleBlocks]))) _
  apply hf.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht' : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  have ha := outerPowerSeries_twistFirstSign true [(0, false)] t
  change outerPowerSeries (-1 * t) [(0, false)] = outerPowerSeries t [(0, true)] at ha
  rw [← ha, neg_one_mul, outerPowerSeries_harmonic (-t) (by rwa [norm_neg]), sub_neg_eq_add]

private theorem deletedValue_representative (χ : Word → ℝ) (w : BinaryWord) (j : ℕ)
    (hj : j ≤ w.length) :
    deletedValue positiveLetter χ j (zhaoBinaryRepresentative w) =
      if (w.take j).all id then χ (zhaoBinaryRepresentative (w.drop j)) else 0 := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    cases w with
    | nil => simp at hj
    | cons h w =>
      have hlen : j ≤ w.length := by simpa using hj
      cases h
      · change (if Letter.zero = positiveLetter then _ else 0) = _
        simp
      · change deletedValue positiveLetter χ j (zhaoBinaryRepresentative w) =
          if (w.take j).all id then χ (zhaoBinaryRepresentative (w.drop j)) else 0
        exact ih w hlen

private theorem numericalShufflePolynomial_evaluate_shift (w : BinaryWord) :
    (numericalShufflePolynomial (basis (zhaoBinaryRepresentative w))).eval (-Real.log 2) =
      numericalNormalizedShuffle
        (∑ j ∈ Finset.range (w.length + 1),
          if (w.take j).all id then
            ((j.factorial : ℚ)⁻¹) • (basis [.sign true] ^ j *
              basis (zhaoBinaryRepresentative (w.drop j)))
          else 0) := by
  rw [numericalShufflePolynomial_eq_deletion, polynomialExtension, Polynomial.eval_finsetSum, map_sum]
  have hlen : (zhaoBinaryRepresentative w).length = w.length := by simp [zhaoBinaryRepresentative]
  rw [hlen]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ w.length := by simpa using (Finset.mem_range.mp hj)
  rw [Polynomial.eval_monomial, deletedValue_representative _ _ _ hj']
  split <;> simp [factorialScale, Rat.smul_def, numericalNormalizedShuffle_negative, mul_comm]
  ring

/-- Zhao's regularized distribution law for the normalized numerical character,
including divergent compositions and words with trailing zeros. -/
theorem numericalZhaoDistribution : NumericalZhaoDistribution := by
  intro w
  have h := congrArg (eval (0 : ℝ)) (numericalZhao_power_polynomial_all w)
  change numericalNormalizedShuffle (zhaoPowerWord w) =
    ((numericalShufflePolynomial (basis (zhaoBinaryRepresentative w))).comp
      (X + C (-Real.log 2))).eval 0 at h
  rw [eval_comp, eval_add, eval_X, eval_C, zero_add, numericalShufflePolynomial_evaluate_shift] at h
  rw [zhaoDistributionRelation, map_sub, sub_eq_zero]
  exact h

/-- In the journal model the numerical distribution law is discharged.
The numerical comparison of the two regularized products is the remaining
analytical input for the complex specialization. -/
theorem zhaoStandardComplexSpecialization_of_comparison (h : NumericalZhaoComparison)
    (hs : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (ht : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true) :
    ¬ Function.Injective ((IsScalarTower.toAlgHom ℚ ℝ ℂ).comp
      (standardNumericalSpecialization h numericalZhaoDistribution)) :=
  standardComplexSpecialization_not_injective h numericalZhaoDistribution hs ht

end Zlobin2
