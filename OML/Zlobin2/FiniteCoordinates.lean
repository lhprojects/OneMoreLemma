import OML.Zlobin2.WeightEightComparison
import OML.Zlobin2.DifferentialProducts
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace Zlobin2

/-- A sparse rational coordinate polynomial. A monomial stores its list of variable labels. -/
abbrev CoordinatePolynomial := List (ℚ × List ℕ)

namespace CoordinatePolynomial

noncomputable def termValue (term : ℚ × List ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.C term.1 * (term.2.map MvPolynomial.X).prod

noncomputable def value (p : CoordinatePolynomial) : MvPolynomial ℕ ℚ :=
  (p.map termValue).sum

@[simp] theorem value_nil : value [] = 0 := rfl

@[simp] theorem value_cons (t : ℚ × List ℕ) (p : CoordinatePolynomial) :
    value (t :: p) = termValue t + value p := rfl

@[simp] theorem value_append (p q : CoordinatePolynomial) : value (p ++ q) = value p + value q := by
  simp [value]

def singleVariable (n : ℕ) : CoordinatePolynomial := [(1, [n])]

@[simp] theorem value_singleVariable (n : ℕ) : value (singleVariable n) = MvPolynomial.X n := by
  simp [singleVariable, termValue]

/-- Insert a term into the sorted list, combining its coefficient with an equal monomial. -/
def insert (t : ℚ × List ℕ) : CoordinatePolynomial → CoordinatePolynomial
  | [] => if t.1 = 0 then [] else [t]
  | s :: ps =>
    if t.2 = s.2 then
      if t.1 + s.1 = 0 then ps else (t.1 + s.1, s.2) :: ps
    else if compare t.2 s.2 = .lt then
      if t.1 = 0 then s :: ps else t :: s :: ps
    else s :: insert t ps

theorem value_insert (t : ℚ × List ℕ) (p : CoordinatePolynomial) :
    value (insert t p) = termValue t + value p := by
  induction p with
  | nil =>
    by_cases h : t.1 = 0 <;> simp [insert, h, termValue]
  | cons s p ih =>
    obtain ⟨a, m⟩ := t
    obtain ⟨c, n⟩ := s
    by_cases h : m = n
    · subst n
      simp only [insert, ite_true]
      by_cases hz : a + c = 0
      · simp only [hz, ite_true, value_cons]
        rw [← add_assoc]
        have hc : termValue (a, m) + termValue (c, m) = 0 := by
          simp only [termValue, ← add_mul, ← map_add, hz, map_zero, zero_mul]
        simp [hc]
      · simp [hz, termValue, add_mul, add_assoc]
    · by_cases hc : compare m n = .lt
      · by_cases hz : a = 0 <;> simp [insert, h, hc, hz, termValue]
      · simp [insert, h, hc, ih, add_left_comm]

def normalize : CoordinatePolynomial → CoordinatePolynomial :=
  List.foldr insert []

theorem value_normalize (p : CoordinatePolynomial) : value (normalize p) = value p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change value (insert t (normalize p)) = _
    rw [value_insert, ih, value_cons]

def equivalent (p q : CoordinatePolynomial) : Bool := normalize p == normalize q

theorem value_eq_of_equivalent (p q : CoordinatePolynomial) (h : equivalent p q = true) :
    value p = value q := by
  have he : normalize p = normalize q := beq_iff_eq.mp h
  rw [← value_normalize p, ← value_normalize q, he]

def multiplyTerm (t s : ℚ × List ℕ) : ℚ × List ℕ :=
  (t.1 * s.1, (t.2 ++ s.2).mergeSort)

private theorem termValue_multiplyTerm (t s : ℚ × List ℕ) :
    termValue (multiplyTerm t s) = termValue t * termValue s := by
  have h := (List.mergeSort_perm (t.2 ++ s.2) (fun x y : ℕ => x ≤ y)).map
    (MvPolynomial.X (R := ℚ))
  simp only [termValue, multiplyTerm, map_mul, h.prod_eq, List.map_append, List.prod_append]
  ac_rfl

def multiply (p q : CoordinatePolynomial) : CoordinatePolynomial :=
  p.flatMap fun t => q.map (multiplyTerm t)

private theorem value_multiply_one (t : ℚ × List ℕ) (q : CoordinatePolynomial) :
    value (q.map (multiplyTerm t)) = termValue t * value q := by
  induction q with
  | nil => simp
  | cons s q ih => simp [termValue_multiplyTerm, ih, mul_add]

theorem value_multiply (p q : CoordinatePolynomial) : value (multiply p q) = value p * value q := by
  induction p with
  | nil => simp [multiply]
  | cons t p ih =>
    change value (q.map (multiplyTerm t) ++ multiply p q) = _
    rw [value_append, value_multiply_one, ih, value_cons, add_mul]

@[simp] theorem value_flatten (ps : List CoordinatePolynomial) :
    value ps.flatten = (ps.map value).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

def scale (c : ℚ) (p : CoordinatePolynomial) : CoordinatePolynomial :=
  p.map fun (a, m) => (c * a, m)

theorem value_scale (c : ℚ) (p : CoordinatePolynomial) :
    (scale c p).value = MvPolynomial.C c * p.value := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    obtain ⟨a, m⟩ := a
    change termValue (c * a, m) + (scale c p).value = _
    rw [ih, value_cons, mul_add]
    simp [termValue, mul_assoc]

def coeffAt (p : CoordinatePolynomial) (m : List ℕ) : ℚ :=
  (p.map fun (c, a) => if a = m then c else 0).sum

end CoordinatePolynomial

/-- Finite coordinate relations can be checked with rational arithmetic and transported
to the polynomial interpretation. -/
theorem coordinate_product_of_check (p q : CoordinatePolynomial)
    (terms : List CoordinatePolynomial)
    (h : CoordinatePolynomial.equivalent terms.flatten (CoordinatePolynomial.multiply p q)) :
    CoordinatePolynomial.value p * CoordinatePolynomial.value q =
      (terms.map CoordinatePolynomial.value).sum := by
  rw [← CoordinatePolynomial.value_multiply,
    ← CoordinatePolynomial.value_eq_of_equivalent _ _ h, CoordinatePolynomial.value_flatten]

/-- Compiled input to the coordinate comparisons. Word lookups use a ternary code with
leading digit one so that words of different lengths have different addresses. -/
def wordAddress (w : Word) : ℕ :=
  w.foldl (fun n letter => 3 * n + match letter with
    | .zero => 0
    | .sign true => 1
    | .sign false => 2) 1

abbrev CoordinateTable := Array CoordinatePolynomial

def CoordinateTable.atWord (table : CoordinateTable) (w : Word) : CoordinatePolynomial :=
  match decodeFrom false 0 w with
  | none => []
  | some u =>
    if admissibleBlocksBool u then table[wordAddress w]?.getD [] else []

def CoordinateTable.atBlocks (table : CoordinateTable) (u : List Block) : CoordinatePolynomial :=
  table.atWord (encode u)

def checkProduct (table : CoordinateTable) (u v : List Block) : Bool :=
  let target := CoordinatePolynomial.multiply (table.atBlocks u) (table.atBlocks v)
  CoordinatePolynomial.equivalent (((shuffle (encode u) (encode v)).map table.atWord).flatten)
    target &&
  CoordinatePolynomial.equivalent (((stuffle u v).map table.atBlocks).flatten) target

def checkHoffman (table : CoordinateTable) (v : List Block) : Bool :=
  CoordinatePolynomial.equivalent (((stuffle divergentBlock v).map table.atBlocks).flatten)
    (((shuffle (encode divergentBlock) (encode v)).map table.atWord).flatten)

theorem checkProduct_sound (table : CoordinateTable) (u v : List Block)
    (h : checkProduct table u v = true) :
    let x := (table.atBlocks u).value * (table.atBlocks v).value
    x = ((shuffle (encode u) (encode v)).map fun w => (table.atWord w).value).sum ∧
    x = ((stuffle u v).map fun w => (table.atBlocks w).value).sum := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · simpa only [List.map_map, Function.comp_def] using coordinate_product_of_check _ _ _ hs
  · simpa only [List.map_map, Function.comp_def] using coordinate_product_of_check _ _ _ ht

theorem checkHoffman_sound (table : CoordinateTable) (v : List Block)
    (h : checkHoffman table v = true) :
    ((stuffle divergentBlock v).map fun w => (table.atBlocks w).value).sum =
      ((shuffle (encode divergentBlock) (encode v)).map fun w => (table.atWord w).value).sum := by
  simpa only [CoordinatePolynomial.value_flatten, List.map_map, Function.comp_def] using
    CoordinatePolynomial.value_eq_of_equivalent _ _ h

def checkCoordinateWeight (table : CoordinateTable) (n : ℕ) : Bool :=
  (orderedComparisonPairs n).all (fun (u, v) => checkProduct table u v) &&
    (admissibleColumns (n - 1)).all (checkHoffman table)

theorem checkCoordinateWeight_product (table : CoordinateTable) (n : ℕ)
    (h : checkCoordinateWeight table n = true) (u v : List Block)
    (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) (hw : signedWeight u + signedWeight v = n) :
    checkProduct table u v = true := by
  have hp := (Bool.and_eq_true_iff.mp h).1
  exact List.all_eq_true.mp hp (u, v) (hw ▸ mem_orderedComparisonPairs u v hu hv)

theorem checkCoordinateWeight_hoffman (table : CoordinateTable) (n : ℕ)
    (h : checkCoordinateWeight table n = true) (v : List Block)
    (hv : AdmissibleBlocks v) (hw : signedWeight v = n - 1) :
    checkHoffman table v = true := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  exact List.all_eq_true.mp hp v (hw ▸ mem_admissibleColumns v hv)

/-- Substitute the values of the coordinate table into the polynomial presentation. -/
noncomputable def coordinateSubstitution (table : CoordinateTable) :
    Presentation →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval (fun u : AdmissibleIndex => (table.atBlocks u.val).value)

private theorem decode_none_empty (negative : Bool) (k : ℕ) (w : Word)
    (h : decodeFrom negative k w = some []) : w = [] := by
  induction w generalizing negative k with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | zero =>
      have hw : w = [] := ih negative (k + 1) h
      simp [decodeFrom, hw] at h
    | sign s =>
      simp only [decodeFrom, Option.map_eq_some_iff] at h
      obtain ⟨_, _, he⟩ := h
      contradiction

theorem encode_of_decode (negative : Bool) (k : ℕ) (w : Word) (u : List Block)
    (h : decodeFrom negative k w = some u) :
    encodeFrom negative u = List.replicate k .zero ++ w := by
  induction w generalizing negative k u with
  | nil =>
    by_cases hk : k = 0
    · simp [decodeFrom, hk] at h
      subst u
      simp [hk, encodeFrom]
    · simp [decodeFrom, hk] at h
  | cons a w ih =>
    cases a with
    | zero =>
      have he := ih negative (k + 1) u h
      simpa [List.replicate_add, List.append_assoc] using he
    | sign s =>
      obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp h
      subst u
      have hxor : (negative ^^ (negative ^^ s)) = s := by cases negative <;> cases s <;> rfl
      rw [encodeFrom, hxor, ih s 0 v hv]
      rfl

theorem coordinateSubstitution_index (table : CoordinateTable) (u : List Block)
    (hu : u ≠ []) :
    coordinateSubstitution table (indexSymbol u) = (table.atBlocks u).value := by
  by_cases ha : AdmissibleBlocks u
  · have hs : indexSymbol u = MvPolynomial.X (⟨u, ha⟩ : AdmissibleIndex) := by
      classical
      simp [indexSymbol, ha]
    rw [hs, coordinateSubstitution, MvPolynomial.aeval_X]
  · have hg : admissibleBlocksBool u = false := Bool.eq_false_iff.mpr
      (fun h => ha ((admissibleBlocksBool_eq_true u).mp h))
    rw [CoordinateTable.atBlocks, CoordinateTable.atWord, decode_encodeFrom]
    classical
    simp [indexSymbol, ha, hu, hg]

theorem coordinateSubstitution_word (table : CoordinateTable) (w : Word)
    (hw : w ≠ []) :
    coordinateSubstitution table (wordSymbol w) = (table.atWord w).value := by
  cases h : decodeFrom false 0 w with
  | none => simp [wordSymbol, CoordinateTable.atWord, h]
  | some u =>
    have hu : u ≠ [] := fun he => hw (decode_none_empty false 0 w (he ▸ h))
    have he : encode u = w := by simpa using encode_of_decode false 0 w u h
    rw [wordSymbol, h, coordinateSubstitution_index table u hu, CoordinateTable.atBlocks, he]

private theorem coordinateSubstitution_stuffleSum (table : CoordinateTable)
    (u v : List Block) (hu : u ≠ []) :
    coordinateSubstitution table ((stuffle u v).map indexSymbol).sum =
      ((stuffle u v).map fun w => (table.atBlocks w).value).sum := by
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact coordinateSubstitution_index _ _ (fun he =>
    empty_not_mem_products (some mergeBlock) u v hu (he ▸ hw))

private theorem coordinateSubstitution_shuffleSum (table : CoordinateTable)
    (u v : List Block) (hu : u ≠ []) :
    coordinateSubstitution table ((shuffle (encode u) (encode v)).map wordSymbol).sum =
      ((shuffle (encode u) (encode v)).map fun w => (table.atWord w).value).sum := by
  rw [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact coordinateSubstitution_word _ _ (fun he =>
    empty_not_mem_products none _ _ ((encode_ne_nil false u).mpr hu) (he ▸ hw))

/-- The two checked product identities give zero on the polynomial generators. -/
theorem coordinateSubstitution_comparison (table : CoordinateTable) (u v : AdmissibleIndex)
    (h : checkProduct table u.val v.val = true) :
    coordinateSubstitution table (stuffleEquation u v) = 0 ∧
      coordinateSubstitution table (shuffleEquation u v) = 0 := by
  obtain ⟨hs, ht⟩ := checkProduct_sound table u.val v.val h
  constructor
  · rw [stuffleEquation, map_sub, map_mul, coordinateSubstitution_index _ _ u.property.ne_nil,
      coordinateSubstitution_index _ _ v.property.ne_nil,
      coordinateSubstitution_stuffleSum _ _ _ u.property.ne_nil, ht, sub_self]
  · rw [shuffleEquation, map_sub, map_mul, coordinateSubstitution_index _ _ u.property.ne_nil,
      coordinateSubstitution_index _ _ v.property.ne_nil,
      coordinateSubstitution_shuffleSum _ _ _ u.property.ne_nil, hs, sub_self]

theorem coordinateSubstitution_hoffman (table : CoordinateTable) (v : AdmissibleIndex)
    (h : checkHoffman table v.val = true) :
    coordinateSubstitution table (hoffmanEquation v) = 0 := by
  rw [hoffmanEquation, map_sub, coordinateSubstitution_stuffleSum _ _ _ (by simp),
    coordinateSubstitution_shuffleSum _ _ _ (by simp), checkHoffman_sound _ _ h, sub_self]

/-- This ideal includes every relation through the given weight and all its polynomial
multiples. It is the finite set of generator weights needed for the rank computation. -/
noncomputable def boundedPresentationIdeal (n : ℕ) : Ideal Presentation :=
  Ideal.span {p |
    (∃ u v : AdmissibleIndex, signedWeight u.val + signedWeight v.val ≤ n ∧
      (p = stuffleEquation u v ∨ p = shuffleEquation u v)) ∨
    (∃ v : AdmissibleIndex, signedWeight v.val + 1 ≤ n ∧ p = hoffmanEquation v)}

theorem coordinateSubstitution_kills_bounded (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true) :
    boundedPresentationIdeal n ≤ RingHom.ker (coordinateSubstitution table).toRingHom := by
  apply Ideal.span_le.mpr
  intro p hp
  rcases hp with ⟨u, v, hw, rfl | rfl⟩ | ⟨v, hw, rfl⟩
  · exact (coordinateSubstitution_comparison table u v
      (checkCoordinateWeight_product table _ (h _ hw) _ _ u.property v.property rfl)).1
  · exact (coordinateSubstitution_comparison table u v
      (checkCoordinateWeight_product table _ (h _ hw) _ _ u.property v.property rfl)).2
  · exact coordinateSubstitution_hoffman table v
      (checkCoordinateWeight_hoffman table _ (h _ hw) _ v.property (by omega))

/-- The verified coordinates give a map out of the quotient by the bounded
presentation relations. -/
noncomputable def checkedCoordinateHom (table : CoordinateTable) (n : ℕ)
    (h : ∀ i, i ≤ n → checkCoordinateWeight table i = true) :
    Presentation ⧸ boundedPresentationIdeal n →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  Ideal.Quotient.liftₐ (boundedPresentationIdeal n) (coordinateSubstitution table)
    (coordinateSubstitution_kills_bounded table n h)

/-- The coordinate image of the distribution equation for a positive composition. -/
def coordinateDistribution (table : CoordinateTable) (ns : List ℕ) : CoordinatePolynomial :=
  table.atBlocks (ns.map (·, false)) ++
  CoordinatePolynomial.scale (-((2 : ℚ) ^ (blockWeight ns - ns.length)))
    (((signedChoices ns).map table.atBlocks).flatten)

private theorem all_positive_first (ns : List ℕ) (u : List Block)
    (hu : u ∈ signedChoices ns) (hn : ∃ n v, ns = (n + 1) :: v) :
    AdmissibleBlocks u := by
  obtain ⟨n, v, rfl⟩ := hn
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hu
  rcases (by simpa using ht : u = (n + 1, false) :: t ∨ u = (n + 1, true) :: t) with rfl | rfl
  all_goals simp [AdmissibleBlocks]

theorem coordinateSubstitution_distribution (table : CoordinateTable) (ns : List ℕ)
    (hn : ∃ n v, ns = (n + 1) :: v) :
    coordinateSubstitution table (distributionEquation ns) = (coordinateDistribution table ns).value := by
  have hh : ns.map (·, false) ≠ [] := by obtain ⟨n, v, rfl⟩ := hn; simp
  rw [distributionEquation, coordinateDistribution, map_sub, map_smul,
    coordinateSubstitution_index _ _ hh, CoordinatePolynomial.value_append,
    CoordinatePolynomial.value_scale, CoordinatePolynomial.value_flatten, map_list_sum]
  have hterm : List.map (coordinateSubstitution table) (List.map indexSymbol (signedChoices ns)) =
      List.map CoordinatePolynomial.value (List.map table.atBlocks (signedChoices ns)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro u hu
    exact coordinateSubstitution_index _ _ (all_positive_first ns u hu hn).ne_nil
  rw [hterm]
  rw [sub_eq_add_neg, ← neg_smul, MvPolynomial.smul_eq_C_mul]

/-- Use one nonzero coordinate of the reference difference to read off the proposed ratio. -/
def distributionRatio (table : CoordinateTable) (label : ℕ) (ns : List ℕ) : ℚ :=
  (coordinateDistribution table ns).coeffAt [label] /
    (coordinateDistribution table [5, 1]).coeffAt [label]

def checkDistribution (table : CoordinateTable) (label weight : ℕ) (ns : List ℕ) : Bool :=
  if weight = 8 then
    (coordinateDistribution table ns).equivalent
      ((coordinateDistribution table [5, 1]).scale (distributionRatio table label ns))
  else (coordinateDistribution table ns).equivalent []

theorem checkDistribution_sound (table : CoordinateTable) (label weight : ℕ) (ns : List ℕ)
    (hn : ∃ n v, ns = (n + 1) :: v) (h : checkDistribution table label weight ns = true) :
    coordinateSubstitution table (distributionEquation ns) =
      if weight = 8 then
        MvPolynomial.C (distributionRatio table label ns) *
          coordinateSubstitution table (distributionEquation [5, 1])
      else 0 := by
  rw [coordinateSubstitution_distribution _ _ hn,
    coordinateSubstitution_distribution table [5, 1] ⟨4, [1], rfl⟩]
  by_cases hw : weight = 8
  · simp only [hw, ite_true]
    simp only [checkDistribution, hw, ite_true] at h
    rw [← CoordinatePolynomial.value_scale]
    exact CoordinatePolynomial.value_eq_of_equivalent _ _ h
  · rw [ite_eq_right hw]
    simp only [checkDistribution, ite_eq_right hw] at h
    exact CoordinatePolynomial.value_eq_of_equivalent _ _ h

/-- All compositions starting with an exponent at least two, as required for the
convergent distribution differences. -/
def checkDistributionWeight (table : CoordinateTable) (label weight : ℕ) : Bool :=
  (compositions weight).all fun ns => match ns with
    | (n + 1) :: v => checkDistribution table label weight ((n + 1) :: v)
    | _ => true

theorem checkDistributionWeight_member (table : CoordinateTable) (label : ℕ) (ns : List ℕ)
    (hn : ∃ n v, ns = (n + 1) :: v)
    (h : checkDistributionWeight table label (blockWeight ns) = true) :
    checkDistribution table label (blockWeight ns) ns = true := by
  obtain ⟨n, v, rfl⟩ := hn
  exact List.all_eq_true.mp h _ (mem_compositions _)

end Zlobin2
