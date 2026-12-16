import OML.Zlobin2.SelectedCoordinateBounds

namespace Zlobin2

open MvPolynomial

/-- The source of a row in the restricted relation matrix. -/
inductive RestrictedRow (n : ℕ) where
  | stuffle (u v : AdmissibleIndex) (hw : presentationWeight u + presentationWeight v = n)
  | shuffle (u v : AdmissibleIndex) (hw : presentationWeight u + presentationWeight v = n)
      (hd : u.val.length = 1 ∨ v.val.length = 1)
  | hoffman (v : AdmissibleIndex) (hw : 1 + presentationWeight v = n)

abbrev SignedWordTerm := ℤ × List Block

private def stuffleTerms (u v : List Block) : List SignedWordTerm :=
  (stuffle u v).map (1, ·)

private def shuffleTerms (c : ℤ) (u v : List Block) : List SignedWordTerm :=
  (shuffle (encode u) (encode v)).filterMap fun w =>
    (decodeFrom false 0 w).map (c, ·)

/-- The word side is the list of outputs with multiplicities, each copy counted
once with its prescribed sign. The Hoffman rows subtract the shuffle side. -/
def RestrictedRow.wordTerms {n : ℕ} : RestrictedRow n → List SignedWordTerm
  | .stuffle u v _ => stuffleTerms u.val v.val
  | .shuffle u v _ _ => shuffleTerms 1 u.val v.val
  | .hoffman v _ => stuffleTerms divergentBlock v.val ++ shuffleTerms (-1) divergentBlock v.val

noncomputable def wordTermsValue (terms : List SignedWordTerm) : Presentation :=
  (terms.map fun (c, u) => c • indexSymbol u).sum

private theorem wordTermsValue_stuffle (u v : List Block) :
    wordTermsValue (stuffleTerms u v) = ((stuffle u v).map indexSymbol).sum := by
  simp [wordTermsValue, stuffleTerms, List.map_map, Function.comp_def]

private theorem wordTermsValue_shuffle (c : ℤ) (u v : List Block) :
    wordTermsValue (shuffleTerms c u v) = c • ((shuffle (encode u) (encode v)).map wordSymbol).sum := by
  simp only [wordTermsValue, shuffleTerms]
  generalize shuffle (encode u) (encode v) = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, smul_add]
    cases h : decodeFrom false 0 w <;>
      simp only [h, Option.map_none, Option.map_some, List.map_cons, List.sum_cons,
        wordSymbol, zero_add, smul_zero, ih]

private theorem wordTermsValue_append (a b : List SignedWordTerm) :
    wordTermsValue (a ++ b) = wordTermsValue a + wordTermsValue b := by
  simp only [wordTermsValue, List.map_append, List.sum_append]

/-- The product side is evaluated after replacing the lower-weight variables
by polynomials in the retained variables. -/
noncomputable def RestrictedRow.productSide {σ : Type*} (q : AdmissibleIndex → MvPolynomial σ ℚ)
    {n : ℕ} : RestrictedRow n → MvPolynomial σ ℚ
  | .stuffle u v _ => q u * q v
  | .shuffle u v _ _ => q u * q v
  | .hoffman _ _ => 0

private noncomputable abbrev restrictedMk := Ideal.Quotient.mkₐ ℚ (presentationIdeal false)

private theorem restrictedMk_equation (p : Presentation) (h : PresentationEquation false p) :
    restrictedMk p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)

/-- The two sides of every restricted row agree in the graded calculation once
the lower-weight substitutions have been proved in the restricted quotient. -/
theorem RestrictedRow.sound {σ : Type*} (label : σ → AdmissibleIndex) (n : ℕ)
    (q : AdmissibleIndex → MvPolynomial σ ℚ)
    (hsub : ∀ i, presentationWeight i < n →
      restrictedMk (X i) = restrictedMk (rename label (q i)))
    (row : RestrictedRow n) :
    restrictedMk (wordTermsValue row.wordTerms) =
      restrictedMk (rename label (row.productSide q)) := by
  have sub (i : AdmissibleIndex) (hi : presentationWeight i < n) :
      restrictedMk (indexSymbol i.val) = restrictedMk (rename label (q i)) := by
    classical
    simpa [indexSymbol, i.property] using hsub i hi
  cases row with
  | stuffle u v hw =>
    have hu := presentationWeight_pos u
    have hv := presentationWeight_pos v
    have h := restrictedMk_equation _ (PresentationEquation.stuffle u v)
    simp only [stuffleEquation, map_sub, map_mul, sub_eq_zero] at h
    simp only [RestrictedRow.wordTerms, wordTermsValue_stuffle, RestrictedRow.productSide, map_mul]
    rw [← h, sub u (by omega), sub v (by omega)]
  | shuffle u v hw hd =>
    have hu := presentationWeight_pos u
    have hv := presentationWeight_pos v
    have h := restrictedMk_equation _ (PresentationEquation.shuffle u v (Or.inr hd))
    simp only [shuffleEquation, map_sub, map_mul, sub_eq_zero] at h
    simp only [RestrictedRow.wordTerms, wordTermsValue_shuffle, one_smul,
      RestrictedRow.productSide, map_mul]
    rw [← h, sub u (by omega), sub v (by omega)]
  | hoffman v _ =>
    have h := restrictedMk_equation _ (PresentationEquation.hoffman v)
    simp only [RestrictedRow.wordTerms, RestrictedRow.productSide, wordTermsValue_append,
      wordTermsValue_stuffle, wordTermsValue_shuffle, neg_smul, one_smul, map_zero]
    simpa only [hoffmanEquation, sub_eq_add_neg] using h

private theorem stuffleTerms_weight {u v : List Block} {t : SignedWordTerm}
    (ht : t ∈ stuffleTerms u v) : signedWeight t.2 = signedWeight u + signedWeight v := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact signedWeight_stuffle u v w hw

private theorem shuffleTerms_weight {c : ℤ} {u v : List Block} {t : SignedWordTerm}
    (ht : t ∈ shuffleTerms c u v) : signedWeight t.2 = signedWeight u + signedWeight v := by
  obtain ⟨w, hw, he⟩ := List.mem_filterMap.mp ht
  have hdecode : decodeFrom false 0 w = some t.2 := by
    cases h : decodeFrom false 0 w with
    | none => simp [h] at he
    | some x =>
      simp only [h, Option.map_some, Option.some.injEq] at he
      rw [← he]
  have hencode := encode_of_decode false 0 w t.2 hdecode
  simp only [List.replicate_zero, List.nil_append] at hencode
  simpa only [signedWeight_eq_length, encode, hencode] using
    shuffle_length (encode u) (encode v) w hw

theorem RestrictedRow.wordTerms_weight {n : ℕ} (r : RestrictedRow n) {t : SignedWordTerm}
    (ht : t ∈ r.wordTerms) : signedWeight t.2 = n := by
  cases r with
  | stuffle u v h => exact (stuffleTerms_weight ht).trans h
  | shuffle u v h _ => exact (shuffleTerms_weight ht).trans h
  | hoffman v h =>
    rcases List.mem_append.mp ht with hs | hh
    · exact (stuffleTerms_weight hs).trans h
    · exact (shuffleTerms_weight hh).trans h

abbrev RestrictedWordColumn (n : ℕ) := ↥(admissibleColumns n).toFinset

/-- The integer coefficient of a word is its total signed multiplicity. -/
def wordRowCoefficient (terms : List SignedWordTerm) (u : List Block) : ℤ :=
  (terms.map fun t => if t.2 = u then t.1 else 0).sum

open scoped BigOperators in
private theorem wordTermsValue_eq_sum_of_weight (n : ℕ) (hn : 0 < n) (terms : List SignedWordTerm)
    (ht : ∀ t ∈ terms, signedWeight t.2 = n) :
    wordTermsValue terms = ∑ u : RestrictedWordColumn n,
      wordRowCoefficient terms u.val • indexSymbol u.val := by
  classical
  induction terms with
  | nil => simp [wordTermsValue, wordRowCoefficient]
  | cons t ts ih =>
    have hw := ht t (by simp)
    have ht' : ∀ v ∈ ts, signedWeight v.2 = n := fun v hv => ht v (by simp [hv])
    simp only [wordTermsValue, wordRowCoefficient, List.map_cons, List.sum_cons, add_smul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih ht']
    congr 1
    by_cases h : AdmissibleBlocks t.2
    · have hmem : t.2 ∈ (admissibleColumns n).toFinset := by
        rw [← hw, List.mem_toFinset]
        exact mem_admissibleColumns t.2 h
      let a : RestrictedWordColumn n := ⟨t.2, hmem⟩
      have he (u : RestrictedWordColumn n) : (t.2 = u.val) ↔ a = u :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [he, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, a]
    · have hn' : t.2 ≠ [] := by
        intro he
        rw [he] at hw
        exact hn.ne' hw.symm
      have hz : indexSymbol t.2 = 0 := by simp [indexSymbol, h, hn']
      rw [hz, smul_zero]
      symm
      apply Finset.sum_eq_zero
      intro u _
      have hu := List.mem_filter.mp (List.mem_toFinset.mp u.property)
      have hne : t.2 ≠ u.val := fun he => h (he ▸ (admissibleBlocksBool_eq_true _).mp hu.2)
      simp [hne]

open scoped BigOperators in
theorem RestrictedRow.wordTermsValue_eq_sum {n : ℕ} (r : RestrictedRow n) (hn : 0 < n) :
    wordTermsValue r.wordTerms = ∑ u : RestrictedWordColumn n,
      wordRowCoefficient r.wordTerms u.val • indexSymbol u.val :=
    wordTermsValue_eq_sum_of_weight n hn _ (fun _ => r.wordTerms_weight)

abbrev WeightedMonomial {σ : Type*} (w : σ → ℕ) (n : ℕ) :=
  {d : σ →₀ ℕ // Finsupp.weight w d = n}

open scoped BigOperators in
private theorem homogeneous_eq_sum_coeffs {σ : Type*} (w : σ → ℕ) (n : ℕ)
    [Fintype (WeightedMonomial w n)] {p : MvPolynomial σ ℚ}
    (hp : IsWeightedHomogeneous w p n) :
    p = ∑ d : WeightedMonomial w n, p.coeff d.val • monomial d.val 1 := by
  classical
  ext e
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases he : Finsupp.weight w e = n
  · let a : WeightedMonomial w n := ⟨e, he⟩
    have h (d : WeightedMonomial w n) : (d.val = e) ↔ d = a :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, a]
  · rw [hp.coeff_eq_zero e he]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have h : d.val ≠ e := fun h => he (h ▸ d.property)
    simp [h]

theorem RestrictedRow.productSide_homogeneous {σ : Type*} (label : σ → AdmissibleIndex)
    (n : ℕ) (q : AdmissibleIndex → MvPolynomial σ ℚ)
    (hq : ∀ i, presentationWeight i < n →
      IsWeightedHomogeneous (presentationWeight ∘ label) (q i) (presentationWeight i))
    (r : RestrictedRow n) :
    IsWeightedHomogeneous (presentationWeight ∘ label) (r.productSide q) n := by
  cases r with
  | stuffle u v h | shuffle u v h _ =>
    have hu := presentationWeight_pos u
    have hv := presentationWeight_pos v
    exact h ▸ (hq u (by omega)).mul (hq v (by omega))
  | hoffman _ _ => exact isWeightedHomogeneous_zero _ _ _

open scoped BigOperators in
/-- The two column blocks form a relation with the signed word multiplicities
and the rational coefficients of the substituted product. -/
theorem RestrictedRow.coefficient_relation {σ : Type*} (label : σ → AdmissibleIndex)
    (n : ℕ) (hn : 0 < n) [Fintype (WeightedMonomial (presentationWeight ∘ label) n)]
    (q : AdmissibleIndex → MvPolynomial σ ℚ)
    (hq : ∀ i, presentationWeight i < n →
      IsWeightedHomogeneous (presentationWeight ∘ label) (q i) (presentationWeight i))
    (hsub : ∀ i, presentationWeight i < n →
      restrictedMk (X i) = restrictedMk (rename label (q i)))
    (r : RestrictedRow n) :
    (∑ u : RestrictedWordColumn n,
      wordRowCoefficient r.wordTerms u.val • restrictedMk (indexSymbol u.val)) =
    ∑ d : WeightedMonomial (presentationWeight ∘ label) n,
      (r.productSide q).coeff d.val • restrictedMk (rename label (monomial d.val 1)) := by
  have hl := congrArg restrictedMk (r.wordTermsValue_eq_sum hn)
  have hr := congrArg (restrictedMk.comp (rename label))
    (homogeneous_eq_sum_coeffs _ _ (r.productSide_homogeneous label n q hq))
  simp only [AlgHom.comp_apply, map_sum, map_smul, map_zsmul] at hl hr
  rw [← hl, ← hr]
  exact r.sound label n q hsub

private theorem RestrictedWordColumn.spec {n : ℕ} (u : RestrictedWordColumn n) :
    AdmissibleBlocks u.val ∧ signedWeight u.val = n :=
  (mem_admissibleColumns_iff _ _).mp (List.mem_toFinset.mp u.property)

abbrev RestrictedColumn {σ : Type*} (label : σ → AdmissibleIndex) (n : ℕ) :=
  RestrictedWordColumn n ⊕ WeightedMonomial (presentationWeight ∘ label) n

/-- The two blocks of the matrix give word multiplicities and the negated
coefficients of the substituted products, respectively. -/
noncomputable def restrictedRowsMatrix {σ κ : Type*} (label : σ → AdmissibleIndex) (n : ℕ)
    (q : AdmissibleIndex → MvPolynomial σ ℚ) (rows : κ → RestrictedRow n) :
    Matrix κ (RestrictedColumn label n) ℚ :=
  fun r col => match col with
  | .inl u => wordRowCoefficient (rows r).wordTerms u.val
  | .inr d => -((rows r).productSide q).coeff d.val

private noncomputable def restrictedColumnPolynomial {σ : Type*} (label : σ → AdmissibleIndex)
    (n : ℕ) : RestrictedColumn label n → weightedHomogeneousSubmodule ℚ presentationWeight n
  | .inl u => ⟨indexSymbol u.val, by
      have h := indexSymbol_homogeneous u.val
      rwa [u.spec.2] at h⟩
  | .inr d => ⟨rename label (monomial d.val 1), rename_preserves_weight _ _
      (isWeightedHomogeneous_monomial _ _ _ d.property)⟩

open scoped BigOperators in
/-- Any finite selection of valid restricted rows gives an upper bound by
subtracting its rational rank from the number of columns. -/
theorem restrictedDimension_add_rowRank_le {σ κ : Type*} [Finite κ]
    (label : σ → AdmissibleIndex) (n : ℕ) (hn : 0 < n)
    [Fintype (WeightedMonomial (presentationWeight ∘ label) n)]
    (q : AdmissibleIndex → MvPolynomial σ ℚ) (rows : κ → RestrictedRow n)
    (hq : ∀ i, presentationWeight i < n →
      IsWeightedHomogeneous (presentationWeight ∘ label) (q i) (presentationWeight i))
    (hsub : ∀ i, presentationWeight i < n →
      restrictedMk (X i) = restrictedMk (rename label (q i))) :
    presentationDimension false n + (restrictedRowsMatrix label n q rows).rank ≤
      Fintype.card (RestrictedColumn label n) := by
  classical
  let col := restrictedColumnPolynomial label n
  apply presentationDimension_upper_of_rows false n col (restrictedRowsMatrix label n q rows)
  · apply top_unique
    rw [← degreeColumns_span label n q hq hsub]
    apply Submodule.span_mono
    intro p hp
    rcases hp with ⟨i, hi, he⟩ | ⟨d, hd, he⟩
    · let u : RestrictedWordColumn n := ⟨i.val, List.mem_toFinset.mpr
        ((mem_admissibleColumns_iff _ _).mpr ⟨i.property, hi⟩)⟩
      refine ⟨.inl u, Subtype.ext ?_⟩
      change restrictedMk (indexSymbol i.val) = p.val
      simpa [indexSymbol, i.property] using he.symm
    · exact ⟨.inr ⟨d, hd⟩, Subtype.ext he.symm⟩
  · intro j
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
    rw [Fintype.sum_sum_type]
    change (∑ u : RestrictedWordColumn n,
      (wordRowCoefficient (rows j).wordTerms u.val : ℚ) • restrictedMk (indexSymbol u.val)) +
      (∑ d : WeightedMonomial (presentationWeight ∘ label) n,
        (-((rows j).productSide q).coeff d.val) •
          restrictedMk (rename label (monomial d.val 1))) = 0
    have he := (rows j).coefficient_relation label n hn q hq hsub
    simp only [Int.cast_smul_eq_zsmul, neg_smul, Finset.sum_neg_distrib, he, add_neg_cancel]

end Zlobin2
