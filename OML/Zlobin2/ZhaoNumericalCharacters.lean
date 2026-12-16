import OML.Zlobin2

namespace Zlobin2

open Polynomial
open scoped ShuffleAlgebra StuffleAlgebra

/-- In the admissible algebra the cutoff evaluation is multiplicative for stuffle. -/
noncomputable def outerAdmissibleStuffleEvaluation : StuffleAlgebra.admissibleAlgebra →ₐ[ℚ] ℝ :=
  AlgHom.ofLinearMap
    ((outerWordEvaluation.comp StuffleAlgebra.encodeLinear).domRestrict StuffleAlgebra.admissible)
    (by
      change outerWordEvaluation (StuffleAlgebra.encodeLinear (StuffleAlgebra.word [])) = 1
      simp only [StuffleAlgebra.encodeLinear_word, outerWordEvaluation_encode, outerCutoffValue_nil])
    (by
      intro x y
      change outerWordEvaluation (StuffleAlgebra.encodeLinear (StuffleAlgebra.product x.val y.val)) =
        outerWordEvaluation (StuffleAlgebra.encodeLinear x.val) *
          outerWordEvaluation (StuffleAlgebra.encodeLinear y.val)
      rw [StuffleAlgebra.encodeLinear_product]
      let a := StuffleAlgebra.encodeLinear x.val
      let b := StuffleAlgebra.encodeLinear y.val
      have ha : a ∈ admissibleSpace := by
        rw [← StuffleAlgebra.encodeLinear_map_admissible]
        exact ⟨x.val, x.property, rfl⟩
      have hb : b ∈ admissibleSpace := by
        rw [← StuffleAlgebra.encodeLinear_map_admissible]
        exact ⟨y.val, y.property, rfl⟩
      have hf : ∀ u v, AdmissibleBlocks u → AdmissibleBlocks v →
          comparison u v ∈ LinearMap.ker outerWordEvaluation :=
        outerWordEvaluation_finiteComparison
      have he := admissible_product_difference_mem (LinearMap.ker outerWordEvaluation) hf a b ha hb
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at he
      change outerWordEvaluation (encodedStuffleProduct a b) = outerWordEvaluation a * outerWordEvaluation b
      have h := outerAdmissibleEvaluation.map_mul ⟨a, ha⟩ ⟨b, hb⟩
      exact he.trans h)

/-- The two-variable shuffle normal form gives the numerical polynomial evaluation by
assigning zero to the terminal-zero variable and the indeterminate to the first variable. -/
noncomputable def numericalShufflePolynomial : WordSpace →ₐ[ℚ] ℝ[X] :=
  (MvPolynomial.aevalTower
    (Polynomial.CAlgHom.comp outerAdmissibleEvaluation)
    (fun i : Fin 2 => if i = 0 then X else 0)).comp
      ShuffleAlgebra.boundaryPolynomialEquiv.symm.toAlgHom

/-- The numerical stuffle polynomial evaluation assigns the indeterminate to the
divergent singleton. -/
noncomputable def numericalStufflePolynomial : StuffleAlgebra.Space →ₐ[ℚ] ℝ[X] :=
  (Polynomial.mapAlgHom outerAdmissibleStuffleEvaluation).comp
    StuffleAlgebra.polynomialEquiv.symm.toAlgHom

@[simp] theorem numericalShufflePolynomial_admissible (x : ShuffleAlgebra.admissibleAlgebra) :
    numericalShufflePolynomial x.val = C (outerAdmissibleEvaluation x) := by
  have hC : ShuffleAlgebra.boundaryPolynomialEquiv (MvPolynomial.C x) = x.val :=
    MvPolynomial.eval₂Hom_C _ _ _
  simp [numericalShufflePolynomial, ← hC]

@[simp] theorem numericalShufflePolynomial_positive :
    numericalShufflePolynomial (basis [.sign false]) = X := by
  have hX : ShuffleAlgebra.boundaryPolynomialEquiv (MvPolynomial.X 0) = basis [.sign false] :=
    MvPolynomial.eval₂Hom_X' _ _ _
  simp [numericalShufflePolynomial, ← hX]

@[simp] theorem numericalShufflePolynomial_zero :
    numericalShufflePolynomial (basis [.zero]) = 0 := by
  have hX : ShuffleAlgebra.boundaryPolynomialEquiv (MvPolynomial.X 1) = basis [.zero] :=
    MvPolynomial.eval₂Hom_X' _ _ _
  simp [numericalShufflePolynomial, ← hX]

@[simp] theorem numericalStufflePolynomial_admissible (x : StuffleAlgebra.admissibleAlgebra) :
    numericalStufflePolynomial x.val = C (outerAdmissibleStuffleEvaluation x) := by
  simp [numericalStufflePolynomial, ← StuffleAlgebra.polynomialEquiv_C x]

@[simp] theorem numericalStufflePolynomial_positive :
    numericalStufflePolynomial (StuffleAlgebra.word [(0, false)]) = X := by
  simp [numericalStufflePolynomial, ← StuffleAlgebra.polynomialEquiv_X]

/-- The shuffle character normalized at both boundary singletons used in the
published distribution relations. -/
noncomputable def numericalNormalizedShuffle : WordSpace →ₐ[ℚ] ℝ :=
  (Polynomial.eval₂AlgHom (AlgHom.id ℚ ℝ) 0 (fun _ => Commute.zero_right _)).comp
    numericalShufflePolynomial

@[simp] theorem numericalNormalizedShuffle_admissible (x : ShuffleAlgebra.admissibleAlgebra) :
    numericalNormalizedShuffle x.val = outerAdmissibleEvaluation x := by
  simp [numericalNormalizedShuffle]

@[simp] theorem numericalNormalizedShuffle_positive :
    numericalNormalizedShuffle (basis [.sign false]) = 0 := by
  simp [numericalNormalizedShuffle]

@[simp] theorem numericalNormalizedShuffle_zero :
    numericalNormalizedShuffle (basis [.zero]) = 0 := by
  simp [numericalNormalizedShuffle]

private theorem numericalShufflePolynomial_product (u v : Word) :
    ((shuffle u v).map (fun w => numericalShufflePolynomial (basis w))).sum =
      numericalShufflePolynomial (basis u) * numericalShufflePolynomial (basis v) := by
  have h := numericalShufflePolynomial.map_mul (basis u) (basis v)
  change numericalShufflePolynomial (shuffleProduct (basis u) (basis v)) =
    numericalShufflePolynomial (basis u) * numericalShufflePolynomial (basis v) at h
  simpa only [shuffleProduct_basis, wordSum, map_list_sum, List.map_map, Function.comp_def] using h

private theorem numericalStufflePolynomial_product (u v : List Block) :
    ((stuffle u v).map (fun w => numericalStufflePolynomial (StuffleAlgebra.word w))).sum =
      numericalStufflePolynomial (StuffleAlgebra.word u) * numericalStufflePolynomial (StuffleAlgebra.word v) := by
  have h := numericalStufflePolynomial.map_mul (StuffleAlgebra.word u) (StuffleAlgebra.word v)
  change numericalStufflePolynomial (StuffleAlgebra.product (StuffleAlgebra.word u) (StuffleAlgebra.word v)) =
    numericalStufflePolynomial (StuffleAlgebra.word u) *
      numericalStufflePolynomial (StuffleAlgebra.word v) at h
  simpa only [StuffleAlgebra.product_word, StuffleAlgebra.wordList, map_list_sum, List.map_map,
    Function.comp_def] using h

private theorem numericalShufflePolynomial_admissible_word (w : Word) (hw : AdmissibleWord w) :
    numericalShufflePolynomial (basis w) = C (numericalNormalizedShuffle (basis w)) := by
  let x : ShuffleAlgebra.admissibleAlgebra := ⟨basis w, Submodule.subset_span ⟨w, Or.inr hw, rfl⟩⟩
  exact (numericalShufflePolynomial_admissible x).trans
    (congrArg C (numericalNormalizedShuffle_admissible x).symm)

private theorem numericalStufflePolynomial_admissible_word (u : List Block) (hu : AdmissibleBlocks u) :
    numericalStufflePolynomial (StuffleAlgebra.word u) =
      C (numericalNormalizedShuffle (basis (encode u))) := by
  let a : StuffleAlgebra.admissibleAlgebra :=
    ⟨StuffleAlgebra.word u, StuffleAlgebra.word_mem_admissible u (Or.inr hu)⟩
  let b : ShuffleAlgebra.admissibleAlgebra :=
    ⟨basis (encode u), Submodule.subset_span ⟨encode u, Or.inr ((admissible_encode_iff u).mpr hu), rfl⟩⟩
  rw [numericalStufflePolynomial_admissible a, numericalNormalizedShuffle_admissible b]
  congr 1
  exact congrArg outerWordEvaluation (StuffleAlgebra.encodeLinear_word u)

/-- The analytical comparison required for the numerical specializations. -/
def NumericalZhaoComparison : Prop :=
  ∀ u, numericalShufflePolynomial (basis (encode u)) = zhaoRho
    (zhaoRegularizationSeries (fun w => numericalNormalizedShuffle (basis w)))
    (numericalStufflePolynomial (StuffleAlgebra.word u))

/-- The analytical distribution equations required for the journal specialization. -/
def NumericalZhaoDistribution : Prop :=
  ∀ w, numericalNormalizedShuffle (zhaoDistributionRelation w) = 0

private theorem lifts_zeros (n : ℕ) (w : BinaryWord) :
    zhaoSignLifts (List.replicate n false ++ w) =
      (zhaoSignLifts w).map (List.replicate n Letter.zero ++ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (zhaoSignLifts (List.replicate n false ++ w)).map (Letter.zero :: ·) = _
    rw [ih, List.map_map]
    rfl

theorem signedChoices_encode_lifts (ps : List ℕ) (s : Bool) :
    ((signedChoices ps).map (encodeFrom s)).Perm (zhaoSignLifts (encodeBinary ps)) := by
  induction ps generalizing s with
  | nil => simp [signedChoices, encodeFrom, encodeBinary, zhaoSignLifts]
  | cons p ps ih =>
    let us := signedChoices ps
    let f := fun u => encodeFrom s ((p, false) :: u)
    let g := fun u => encodeFrom s ((p, true) :: u)
    have hsplit : ((signedChoices (p :: ps)).map (encodeFrom s)).Perm (us.map f ++ us.map g) := by
      simp only [signedChoices, List.map_flatMap, List.map_cons, List.map_nil]
      change (us.flatMap fun u => [f u] ++ [g u]).Perm (us.map f ++ us.map g)
      rw [← List.flatMap_pure_eq_map f, ← List.flatMap_pure_eq_map g]
      exact (List.flatMap_append_perm us (fun u => [f u]) (fun u => [g u])).symm
    refine hsplit.trans ?_
    rw [encodeBinary, lifts_zeros, zhaoSignLifts, List.map_append]
    change (us.map f ++ us.map g).Perm
      ((((zhaoSignLifts (encodeBinary ps)).map (Letter.sign false :: ·)).map
          (List.replicate p Letter.zero ++ ·)) ++
        (((zhaoSignLifts (encodeBinary ps)).map (Letter.sign true :: ·)).map
          (List.replicate p Letter.zero ++ ·)))
    have h₀ := (ih false).map ((List.replicate p Letter.zero ++ ·) ∘ (Letter.sign false :: ·))
    have h₁ := (ih true).map ((List.replicate p Letter.zero ++ ·) ∘ (Letter.sign true :: ·))
    cases s
    · simpa only [f, g, us, encodeFrom, Bool.false_xor, List.map_map, Function.comp_def] using h₀.append h₁
    · have hperm := (h₁.append h₀).trans (List.perm_append_comm)
      simpa only [f, g, us, encodeFrom, Bool.true_xor, Bool.not_false, Bool.not_true, List.map_map,
        Function.comp_def] using hperm

theorem binaryRepresentative_positive (ps : List ℕ) :
    zhaoBinaryRepresentative (encodeBinary ps) = encode (ps.map (·, false)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [encodeBinary, zhaoBinaryRepresentative, List.map_append, List.map_replicate, List.map_cons]
    change List.replicate p Letter.zero ++ Letter.sign false :: zhaoBinaryRepresentative (encodeBinary ps) =
      List.replicate p Letter.zero ++ Letter.sign false :: encode (ps.map (·, false))
    rw [ih]

theorem encodeBinary_count_zero (ps : List ℕ) :
    (encodeBinary ps).count false = ps.sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [encodeBinary, List.count_append, ih]

/-- In the convergent case the numerical regularized distribution equation
reduces to the even-index identity, with the correction contributing only its
constant coefficient. -/
theorem numericalZhaoDistribution_convergent (p : ℕ) (ps : List ℕ) (hp : 0 < p) :
    numericalNormalizedShuffle (zhaoDistributionRelation (encodeBinary (p :: ps))) = 0 := by
  have hsum : (∑ j ∈ Finset.range ((encodeBinary (p :: ps)).length + 1),
      if ((encodeBinary (p :: ps)).take j).all id then
        ((j.factorial : ℚ)⁻¹) • (basis [.sign true] ^ j *
          basis (zhaoBinaryRepresentative ((encodeBinary (p :: ps)).drop j)))
      else 0) = basis (zhaoBinaryRepresentative (encodeBinary (p :: ps))) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      cases p with
      | zero => omega
      | succ p =>
        cases j with
        | zero => contradiction
        | succ j => simp [encodeBinary, List.replicate_succ]
    · simp
  have hval (u : List Block) (hu : AdmissibleBlocks u) :
      numericalNormalizedShuffle (basis (encode u)) = outerCutoffValue u := by
    let a : ShuffleAlgebra.admissibleAlgebra :=
      ⟨basis (encode u), Submodule.subset_span ⟨_, Or.inr ((admissible_encode_iff u).mpr hu), rfl⟩⟩
    rw [numericalNormalizedShuffle_admissible a]
    exact outerWordEvaluation_encode u
  have hlifts :
      numericalNormalizedShuffle (wordSum (zhaoSignLifts (encodeBinary (p :: ps)))) =
        ((signedChoices (p :: ps)).map outerCutoffValue).sum := by
    simp only [wordSum, map_list_sum, List.map_map, Function.comp_def]
    have he := ((signedChoices_encode_lifts (p :: ps) false).map
      (fun w => numericalNormalizedShuffle (basis w))).sum_eq
    rw [← he, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    obtain ⟨v, _, h⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hval _ (by simp [AdmissibleBlocks, hp.ne'])
  rw [zhaoDistributionRelation, hsum, map_sub, map_smul, hlifts, encodeBinary_count_zero,
    binaryRepresentative_positive, hval _ (by simp [AdmissibleBlocks, hp.ne'])]
  apply sub_eq_zero.mpr
  simpa only [Rat.smul_def, Rat.cast_pow, Rat.cast_ofNat] using
    (outerCutoffValue_distribution p ps hp).symm

/-- The canonical polynomial maps give the real preprint character as soon as the
analytical regularization identity is established. -/
noncomputable def numericalPreprintCharacter (h : NumericalZhaoComparison) : ZhaoPreprintCharacter ℝ where
  value := outerAdmissibleEvaluation
  shuffleReg w := numericalShufflePolynomial (basis w)
  stuffleReg u := numericalStufflePolynomial (StuffleAlgebra.word u)
  shuffleMultiplication u v _ _ := numericalShufflePolynomial_product u v
  stuffleMultiplication := numericalStufflePolynomial_product
  shuffleAdmissible w hw :=
    numericalShufflePolynomial_admissible ⟨basis w, Submodule.subset_span ⟨w, Or.inr hw, rfl⟩⟩
  stuffleAdmissible u hu := (numericalStufflePolynomial_admissible_word u hu).trans
    (numericalShufflePolynomial_admissible_word _ ((admissible_encode_iff _).mpr hu)).symm
  shuffleUnit := numericalShufflePolynomial.map_one
  stuffleUnit := numericalStufflePolynomial.map_one
  shuffleParameter := numericalShufflePolynomial_positive
  stuffleParameter := numericalStufflePolynomial_positive
  comparison := h

/-- The regularization and distribution identities are the analytical inputs for
the numerical journal character. All other fields follow from the polynomial maps. -/
noncomputable def numericalStandardCharacter (h : NumericalZhaoComparison)
    (hd : NumericalZhaoDistribution) : ZhaoLevelTwoStandardCharacter ℝ where
  value := outerAdmissibleEvaluation
  shuffleSeries := numericalNormalizedShuffle
  onAdmissible := numericalNormalizedShuffle_admissible
  onZero := numericalNormalizedShuffle_zero
  onPositive := numericalNormalizedShuffle_positive
  shuffleReg w := numericalShufflePolynomial (basis w)
  stuffleReg u := numericalStufflePolynomial (StuffleAlgebra.word u)
  shuffleMultiplication := numericalShufflePolynomial_product
  stuffleMultiplication := numericalStufflePolynomial_product
  shuffleOnAdmissible := numericalShufflePolynomial_admissible_word
  stuffleOnAdmissible := numericalStufflePolynomial_admissible_word
  shuffleUnit := numericalShufflePolynomial.map_one
  stuffleUnit := numericalStufflePolynomial.map_one
  shuffleParameter := numericalShufflePolynomial_positive
  stuffleParameter := numericalStufflePolynomial_positive
  comparison := h
  distribution := hd
  weightOne := fun q hq => by
    have ha : AdmissibleBlocks [(0, true)] := by simp [AdmissibleBlocks]
    let a : ShuffleAlgebra.admissibleAlgebra :=
      ⟨basis [.sign true], Submodule.subset_span ⟨[.sign true],
        Or.inr ((admissible_encode_iff _).mpr ha), rfl⟩⟩
    rw [numericalNormalizedShuffle_admissible a]
    change (q : ℝ) * outerWordEvaluation (basis (encode [(0, true)])) = 0
    rwa [outerWordEvaluation_encode]

/-- The real specialization of the preprint-model quotient. -/
noncomputable def preprintNumericalSpecialization (h : NumericalZhaoComparison) :
    ZhaoPreprintModelQuotient →ₐ[ℚ] ℝ :=
  ZhaoPreprintTarget.lift { R := ℝ, character := numericalPreprintCharacter h }

@[simp] theorem preprintNumericalSpecialization_class (h : NumericalZhaoComparison)
    (x : ShuffleAlgebra.admissibleAlgebra) :
    preprintNumericalSpecialization h (zhaoPreprintClass x) = outerWordEvaluation x.val :=
  rfl

theorem preprintNumericalSpecialization_not_injective (h : NumericalZhaoComparison) :
    ¬ Function.Injective (preprintNumericalSpecialization h) := by
  let r : ShuffleAlgebra.admissibleAlgebra :=
    ⟨distributionDifference, distribution_in_admissibleSpace⟩
  intro hInj
  have hr : preprintNumericalSpecialization h (zhaoPreprintClass r) = 0 :=
    outerWordEvaluation_distribution
  exact zhaoPreprintClass_distribution_ne_zero
    (hInj (by simpa only [map_zero] using hr))

/-- The real specialization of the journal standard-model quotient. -/
noncomputable def standardNumericalSpecialization (h : NumericalZhaoComparison)
    (hd : NumericalZhaoDistribution) : ZhaoStandardModelQuotient →ₐ[ℚ] ℝ :=
  (ZhaoLevelTwoTarget.ofCharacter (numericalStandardCharacter h hd)).lift

@[simp] theorem standardNumericalSpecialization_class (h : NumericalZhaoComparison)
    (hd : NumericalZhaoDistribution) (x : ShuffleAlgebra.admissibleAlgebra) :
    standardNumericalSpecialization h hd (zhaoStandardModelClass x) = outerWordEvaluation x.val :=
  rfl

theorem standardNumericalSpecialization_not_injective (h : NumericalZhaoComparison)
    (hd : NumericalZhaoDistribution)
    (hs : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (ht : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true) :
    ¬ Function.Injective (standardNumericalSpecialization h hd) := by
  let r : ShuffleAlgebra.admissibleAlgebra :=
    ⟨dualityDifference, dualityDifference_mem_admissibleSpace⟩
  intro hInj
  have hr : standardNumericalSpecialization h hd (zhaoStandardModelClass r) = 0 :=
    outerWordEvaluation_dualityDifference_eq_zero
  exact dualityDifference_class_ne_zero_of_checks hs ht
    (hInj (by simpa only [map_zero] using hr))

/-- The complex specialization of the standard-model quotient inherits the
nonzero kernel element of its real specialization. -/
theorem standardComplexSpecialization_not_injective (h : NumericalZhaoComparison)
    (hd : NumericalZhaoDistribution)
    (hs : (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true)
    (ht : (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true) :
    ¬ Function.Injective ((IsScalarTower.toAlgHom ℚ ℝ ℂ).comp
      (standardNumericalSpecialization h hd)) := by
  intro hInj
  exact standardNumericalSpecialization_not_injective h hd hs ht
    (fun _ _ he => hInj (congrArg (IsScalarTower.toAlgHom ℚ ℝ ℂ) he))

end Zlobin2
