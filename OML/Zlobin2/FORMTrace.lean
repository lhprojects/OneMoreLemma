import OML.Zlobin2.BBVMinors

namespace Zlobin2

open Lean

private def letterDigit : Letter → ℕ
  | .zero => 0
  | .sign true => 1
  | .sign false => 2

private theorem letterDigit_lt (a : Letter) : letterDigit a < 3 := by
  cases a with | zero => decide | sign s => cases s <;> decide

private theorem letterDigit_injective : Function.Injective letterDigit := by
  intro a b h
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | sign s => cases s <;> simp [letterDigit] at h
  | sign a =>
    cases b with
    | zero => cases a <;> simp [letterDigit] at h
    | sign b => cases a <;> cases b <;> simp_all [letterDigit]

private theorem wordAddress_snoc (w : Word) (a : Letter) :
    wordAddress (w ++ [a]) = 3 * wordAddress w + letterDigit a := by
  simp only [wordAddress, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases a with | zero => rfl | sign s => cases s <;> rfl

private theorem wordAddress_pos (w : Word) : 0 < wordAddress w := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w a ih =>
    rw [wordAddress_snoc]
    omega

private theorem wordAddress_injective : Function.Injective wordAddress := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v h
    cases v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v a =>
      rw [wordAddress_snoc] at h
      change 1 = _ at h
      have := wordAddress_pos v
      omega
  | append_singleton u a ih =>
    intro v h
    cases v using List.reverseRecOn with
    | nil =>
      rw [wordAddress_snoc] at h
      change _ = 1 at h
      have := wordAddress_pos u
      omega
    | append_singleton v b =>
      rw [wordAddress_snoc, wordAddress_snoc] at h
      have ha := letterDigit_lt a
      have hb := letterDigit_lt b
      have hab : letterDigit a = letterDigit b := by omega
      have huv : wordAddress u = wordAddress v := by omega
      rw [ih huv, letterDigit_injective hab]

private def blockAddress (u : List Block) : ℕ := wordAddress (encode u)

private theorem blockAddress_injective : Function.Injective blockAddress := by
  intro u v h
  have he := wordAddress_injective h
  have hd := congrArg (decodeFrom false 0) he
  simpa only [decode_encodeFrom, Option.some.injEq] using hd

private noncomputable def readAddress (i : ℕ) : Presentation := by
  classical
  exact if h : ∃ u, blockAddress u = i then indexSymbol (Classical.choose h) else 0

private theorem readAddress_blockAddress (u : List Block) :
    readAddress (blockAddress u) = indexSymbol u := by
  classical
  have h : ∃ v, blockAddress v = blockAddress u := ⟨u, rfl⟩
  rw [readAddress, dite_eq_left h, blockAddress_injective (Classical.choose_spec h)]

private def codeTerms (ts : List SignedWordTerm) : CoordinatePolynomial :=
  ts.map fun (c, u) => ((c : ℚ), [blockAddress u])

private theorem codeTerms_value (ts : List SignedWordTerm) :
    MvPolynomial.aeval readAddress (codeTerms ts).value = wordTermsValue ts := by
  induction ts with
  | nil => simp [codeTerms, wordTermsValue]
  | cons t ts ih =>
    obtain ⟨c, u⟩ := t
    change (MvPolynomial.aeval readAddress)
      (CoordinatePolynomial.termValue ((c : ℚ), [blockAddress u]) + (codeTerms ts).value) =
        c • indexSymbol u + wordTermsValue ts
    rw [map_add, ih]
    congr 1
    simp only [CoordinatePolynomial.termValue, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, readAddress_blockAddress]
    rw [← Algebra.smul_def, Int.cast_smul_eq_zsmul]

/-- A row of the traced weight-eight FORM run, represented by its two input
words (or the admissible input in the mixed comparison) and signed word terms. -/
structure FORMTraceRow where
  row : RestrictedRow 8
  terms : List SignedWordTerm

private def decodeFORMTerm (data : Json) : Except String SignedWordTerm := do
  let fields ← data.getArr?
  let some coefficient := fields[0]? | throw "Missing word coefficient"
  let some word := fields[1]? | throw "Missing word indices"
  let indices ← (← word.getArr?).toList.mapM Json.getInt?
  return (← coefficient.getInt?, blocksOfSignedIndices indices)

private def decodeFORMRow (data : Json) : Except String FORMTraceRow := do
  let fields ← data.getArr?
  let some label := fields[0]? | throw "Missing FORM row label"
  let some terms := fields[1]? | throw "Missing FORM row terms"
  return ⟨← decodeMinorRow 8 label, ← (← terms.getArr?).toList.mapM decodeFORMTerm⟩

private def loadFORMTrace : Except String (List FORMTraceRow) := do
  let j ← Json.parse (include_str "ComparisonData/form-rows.json")
  (← j.getArr?).toList.mapM decodeFORMRow

/-- The decoded FORM data. The closed verification theorem checks decoding,
coverage and every row equality together. -/
def formTraceRows : List FORMTraceRow :=
  match loadFORMTrace with
  | .ok rows => rows
  | .error _ => []

abbrev FORMRowKey := ℕ × ℕ × ℕ

private def productKey (tag : ℕ) (u v : List Block) : FORMRowKey :=
  (tag, min (blockAddress u) (blockAddress v), max (blockAddress u) (blockAddress v))

/-- The comparison family and its inputs, with product inputs unordered. -/
def formRowKey : RestrictedRow 8 → FORMRowKey
  | .stuffle u v _ => productKey 0 u.val v.val
  | .shuffle u v _ _ => productKey 1 u.val v.val
  | .hoffman v _ => (2, blockAddress v.val, 0)

private def productsAtSplit (i : ℕ) : List FORMRowKey :=
  (admissibleColumns i).flatMap fun u =>
    (admissibleColumns (8 - i)).flatMap fun v =>
      productKey 0 u v :: (if u.length = 1 ∨ v.length = 1 then [productKey 1 u v] else [])

private def expectedKeys : List FORMRowKey :=
  (List.range 7).flatMap (fun i => productsAtSplit (i + 1)) ++
    (admissibleColumns 7).map (fun v => (2, blockAddress v, 0))

private theorem productKey_mem (u v : AdmissibleIndex)
    (hw : presentationWeight u + presentationWeight v = 8) :
    productKey 0 u.val v.val ∈ expectedKeys ∧
      (u.val.length = 1 ∨ v.val.length = 1 → productKey 1 u.val v.val ∈ expectedKeys) := by
  have hu := presentationWeight_pos u
  have hv := presentationWeight_pos v
  have hi : presentationWeight u - 1 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have he : presentationWeight u - 1 + 1 = presentationWeight u := by omega
  have hv' : 8 - presentationWeight u = presentationWeight v := by omega
  have hl : u.val ∈ admissibleColumns (presentationWeight u) := mem_admissibleColumns _ u.property
  have hr : v.val ∈ admissibleColumns (8 - presentationWeight u) := by
    rw [hv']
    exact mem_admissibleColumns _ v.property
  constructor
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨_, hi, by
      rw [he]
      exact List.mem_flatMap.mpr ⟨_, hl, List.mem_flatMap.mpr ⟨_, hr, by simp⟩⟩⟩
  · intro hd
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨_, hi, by
      rw [he]
      exact List.mem_flatMap.mpr ⟨_, hl, List.mem_flatMap.mpr ⟨_, hr, by simp [hd]⟩⟩⟩

private theorem formRowKey_mem_expected (r : RestrictedRow 8) : formRowKey r ∈ expectedKeys := by
  cases r with
  | stuffle u v hw => exact (productKey_mem u v hw).1
  | shuffle u v hw hd => exact (productKey_mem u v hw).2 hd
  | hoffman v hw =>
    have hv : presentationWeight v = 7 := by omega
    have hm : v.val ∈ admissibleColumns 7 := by
      rw [← hv]
      exact mem_admissibleColumns _ v.property
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v.val, hm, rfl⟩)

private def checkFormTrace : Bool :=
  let keys := formTraceRows.map (formRowKey ∘ FORMTraceRow.row)
  (decide (keys.toFinset = expectedKeys.toFinset) &&
    decide (keys.Nodup) &&
    decide (((keys.countP fun k => k.1 == 0), (keys.countP fun k => k.1 == 1),
      (keys.countP fun k => k.1 == 2)) = (4230, 1931, 972)) &&
    decide (formTraceRows.length = 7133)) &&
    formTraceRows.all (fun r => CoordinatePolynomial.equivalent
      (codeTerms r.terms) (codeTerms r.row.wordTerms))

set_option maxHeartbeats 0 in
private theorem formTraceChecks : checkFormTrace = true := by decide +native

theorem formTrace_count : formTraceRows.length = 7133 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formTraceChecks).1).2
  exact of_decide_eq_true h

theorem formTrace_family_counts :
    let keys := formTraceRows.map (formRowKey ∘ FORMTraceRow.row)
    ((keys.countP fun k => k.1 == 0), (keys.countP fun k => k.1 == 1),
      (keys.countP fun k => k.1 == 2)) = (4230, 1931, 972) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp formTraceChecks).1).1).2
  exact of_decide_eq_true h

/-- Every restricted weight-eight input pair occurs in the decoded FORM trace. -/
theorem formTrace_coverage (r : RestrictedRow 8) :
    ∃ t ∈ formTraceRows, formRowKey t.row = formRowKey r := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formTraceChecks).1).1).1).1
  have hk : (formTraceRows.map (formRowKey ∘ FORMTraceRow.row)).toFinset =
      expectedKeys.toFinset := of_decide_eq_true h
  have hm : formRowKey r ∈ (formTraceRows.map (formRowKey ∘ FORMTraceRow.row)) := by
    rw [← List.mem_toFinset, hk, List.mem_toFinset]
    exact formRowKey_mem_expected r
  exact List.mem_map.mp hm

private def unorderedInputs (u v a b : List Block) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- Two source rows have the same kind and inputs, allowing exchange of the
two inputs to a finite product. -/
def FORMInputsAgree : RestrictedRow 8 → RestrictedRow 8 → Prop
  | .stuffle u v _, .stuffle a b _ => unorderedInputs u.val v.val a.val b.val
  | .shuffle u v _ _, .shuffle a b _ _ => unorderedInputs u.val v.val a.val b.val
  | .hoffman u _, .hoffman v _ => u.val = v.val
  | _, _ => False

private theorem unorderedInputs_of_key (u v a b : List Block)
    (hl : min (blockAddress u) (blockAddress v) = min (blockAddress a) (blockAddress b))
    (hr : max (blockAddress u) (blockAddress v) = max (blockAddress a) (blockAddress b)) :
    unorderedInputs u v a b := by
  rcases le_total (blockAddress u) (blockAddress v) with h | h <;>
    rcases le_total (blockAddress a) (blockAddress b) with h' | h'
  · rw [min_eq_left h, min_eq_left h'] at hl
    rw [max_eq_right h, max_eq_right h'] at hr
    exact Or.inl ⟨blockAddress_injective hl, blockAddress_injective hr⟩
  · rw [min_eq_left h, min_eq_right h'] at hl
    rw [max_eq_right h, max_eq_left h'] at hr
    exact Or.inr ⟨blockAddress_injective hl, blockAddress_injective hr⟩
  · rw [min_eq_right h, min_eq_left h'] at hl
    rw [max_eq_left h, max_eq_right h'] at hr
    exact Or.inr ⟨blockAddress_injective hr, blockAddress_injective hl⟩
  · rw [min_eq_right h, min_eq_right h'] at hl
    rw [max_eq_left h, max_eq_left h'] at hr
    exact Or.inl ⟨blockAddress_injective hr, blockAddress_injective hl⟩

theorem formTrace_input_coverage (r : RestrictedRow 8) :
    ∃ t ∈ formTraceRows, FORMInputsAgree t.row r := by
  obtain ⟨t, ht, h⟩ := formTrace_coverage r
  refine ⟨t, ht, ?_⟩
  generalize he : t.row = q at h ⊢
  cases q <;> cases r <;> simp [formRowKey, productKey, FORMInputsAgree] at h ⊢
  all_goals first | exact unorderedInputs_of_key _ _ _ _ h.1 h.2 | exact blockAddress_injective h

/-- Every traced equation has exactly the signed word side of the corresponding
Lean relation, before any substitution of lower-weight coordinates. -/
theorem formTrace_row_eq (t : FORMTraceRow) (ht : t ∈ formTraceRows) :
    wordTermsValue t.terms = wordTermsValue t.row.wordTerms := by
  have hall := (Bool.and_eq_true_iff.mp formTraceChecks).2
  have h := List.all_eq_true.mp hall t ht
  have he := congrArg (MvPolynomial.aeval readAddress)
    (CoordinatePolynomial.value_eq_of_equivalent _ _ h)
  simpa only [codeTerms_value] using he

private theorem codeTerms_coefficient (ts : List SignedWordTerm) (u : List Block) :
    (codeTerms ts).value.coeff (Finsupp.single (blockAddress u) 1) =
      (wordRowCoefficient ts u : ℚ) := by
  induction ts with
  | nil => simp [codeTerms, wordRowCoefficient]
  | cons t ts ih =>
    obtain ⟨c, v⟩ := t
    change (CoordinatePolynomial.termValue ((c : ℚ), [blockAddress v]) + (codeTerms ts).value).coeff _ =
      (((if v = u then c else 0) + wordRowCoefficient ts u : ℤ) : ℚ)
    rw [AddMonoidAlgebra.coeff_add]
    change (CoordinatePolynomial.termValue ((c : ℚ), [blockAddress v])).coeff _ +
      (codeTerms ts).value.coeff (Finsupp.single (blockAddress u) 1) = _
    rw [ih, Int.cast_add]
    congr 1
    have hsingle : Function.Injective (fun n : ℕ => Finsupp.single n (1 : ℕ)) :=
      Finsupp.single_left_injective (by decide)
    simp only [CoordinatePolynomial.termValue, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hsingle.eq_iff,
      blockAddress_injective.eq_iff]
    by_cases h : v = u
    · simp [h]
    · simp [h]

/-- Every integer word coefficient agrees before any coordinate substitution,
including the cancellation of divergent words in the mixed rows. -/
theorem formTrace_row_coefficient (t : FORMTraceRow) (ht : t ∈ formTraceRows) (u : List Block) :
    wordRowCoefficient t.terms u = wordRowCoefficient t.row.wordTerms u := by
  have hall := (Bool.and_eq_true_iff.mp formTraceChecks).2
  have he := CoordinatePolynomial.value_eq_of_equivalent _ _ (List.all_eq_true.mp hall t ht)
  have hc := congrArg (fun p : MvPolynomial ℕ ℚ => p.coeff (Finsupp.single (blockAddress u) 1)) he
  simp only [codeTerms_coefficient] at hc
  exact_mod_cast hc

end Zlobin2
