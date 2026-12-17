import OML.EulerFibonacci.StrictRows
import OML.EulerFibonacci.FixedReduction

/-! # The strict numerical rows in the weight quotient -/

namespace EulerFibonacci

noncomputable section

open DeletionPoint

def positiveLetter : Bool → DeletionPoint
  | false => zero
  | true => one

theorem compositionWord_decode (a : DeletionPoint) (s : List Bool) :
    compositionWord a (decodeParts s) =
      (rowWord s).map (fun b => if b then a else zero) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · change a :: compositionWord a (decodeParts s) = a :: _
      rw [ih]
    · change zero :: a :: compositionWord a (decodeParts s) = zero :: a :: _
      rw [ih]

theorem halfPullback_forget_coefficients (q : BinaryWord) :
    ((pullbackWords halfPullbackLetters (q.map positiveLetter)).map Prod.snd) =
      (weakWords q).map (List.map negativeLetter) := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    have hmap (a : DeletionPoint) := congrArg (List.map (a :: ·)) ih
    simp only [List.map_map, Function.comp_def] at hmap
    cases b
    · have h : weakWords (false :: q) =
          (weakWords q).map (false :: ·) ++ (weakWords q).map (true :: ·) := rfl
      simp only [h, List.map_cons, pullbackWords, positiveLetter, halfPullbackLetters,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_map,
        Function.comp_def, negativeLetter]
      rw [hmap zero, hmap negOne]
    · have h : weakWords (true :: q) = (weakWords q).map (true :: ·) := rfl
      simp only [h, List.map_cons, pullbackWords, positiveLetter, halfPullbackLetters,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def,
        negativeLetter]
      exact hmap negOne

theorem halfPullback_coeff_mod_two (q : BinaryWord) :
    ∀ x ∈ pullbackWords halfPullbackLetters (q.map positiveLetter), (x.1 : ZMod 2) = 1 := by
  induction q with
  | nil =>
    intro x hx
    have := List.mem_singleton.mp hx
    subst x
    simp
  | cons b q ih =>
    intro x hx
    obtain ⟨⟨c, a⟩, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨e, v⟩, hv, rfl⟩ := List.mem_map.mp hx
    have hc : (c : ZMod 2) = 1 := by
      cases b
      · change (c, a) ∈ [(1, zero), (-1, negOne)] at ha
        rcases List.mem_cons.mp ha with h | h
        · cases h; norm_num
        · have := List.mem_singleton.mp h
          cases this
          decide
      · change (c, a) ∈ [(-1, negOne)] at ha
        have := List.mem_singleton.mp ha
        cases this
        decide
    change ((c * e : ℤ) : ZMod 2) = 1
    rw [Int.cast_mul, hc, ih _ hv, one_mul]

theorem reduceEuler_negOnePow_smul {w : ℕ} (d : ℕ) (x : eulerModule w) :
    reduceEuler w (((-1 : OddDenominator) ^ d) • x) = reduceEuler w x := by
  rw [map_smulₛₗ, map_pow, map_neg, map_one]
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [h, one_pow, one_smul]

private theorem reduce_list_smul {w : ℕ} (hw : 0 < w) (l : List (ℤ × List DeletionPoint))
    (h : ∀ x ∈ l, (x.1 : ZMod 2) = 1) :
    reduceEuler w ((l.map fun x => (x.1 : OddDenominator) • fixedAtWeight w hw x.2).sum) =
      (l.map fun x => reducedFixedValue w hw x.2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), map_smulₛₗ, map_intCast,
      h a List.mem_cons_self, one_smul]
    rfl

theorem blockIndex_nonempty {w : ℕ} (hw : 0 < w) (i : BlockIndex w) :
    ((blockIndexEquiv w) i).val ≠ [] := by
  intro he
  have h := ((blockIndexEquiv w) i).property.1
  simp [he] at h
  omega

theorem coe_fixedAtWeight {w : ℕ} (hw : 0 < w) {q : List DeletionPoint}
    (hq : q.length = w) : (fixedAtWeight w hw q : ℝ) = fixedValue q := by
  simp [fixedAtWeight, hq]


/-- The binary encoding of a composition with arbitrary positive parts. -/
def binaryCompositionWord (s : List ℕ+) : BinaryWord :=
  s.flatMap fun (p : ℕ+) => List.replicate ((p : ℕ) - 1) false ++ [true]

theorem binaryCompositionWord_negative (s : List ℕ+) :
    (binaryCompositionWord s).map negativeLetter = compositionWord negOne s := by
  simp [binaryCompositionWord, compositionWord, List.map_flatMap, List.map_append,
    List.map_replicate, negativeLetter]

theorem binaryCompositionWord_decode (s : List Bool) :
    binaryCompositionWord (decodeParts s) = rowWord s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a
    · change true :: binaryCompositionWord (decodeParts s) = true :: _
      rw [ih]
    · change false :: true :: binaryCompositionWord (decodeParts s) = false :: true :: _
      rw [ih]

theorem reduce_strictValue_negative {w : ℕ} (hw : 0 < w) (s : List ℕ+) (hs : s ≠ [])
    (hweight : (s.map (fun p : ℕ+ => (p : ℕ))).sum = w)
    (hm : strictValue (-1) s ∈ eulerModule w) :
    reduceEuler w ⟨strictValue (-1) s, hm⟩ = reducedNegativeWord w hw (binaryCompositionWord s) := by
  unfold reducedNegativeWord reducedFixedValue
  rw [binaryCompositionWord_negative, ← reduceEuler_negOnePow_smul s.length]
  congr 1
  apply Subtype.ext
  change oddDenominatorToReal ((-1 : OddDenominator) ^ s.length) * strictValue (-1) s =
    (fixedAtWeight w hw (compositionWord negOne s) : ℝ)
  rw [map_pow, map_neg, map_one, coe_fixedAtWeight hw ((compositionWord_length negOne s).trans hweight),
    fixedValue_compositionWord_negative s hs]

/-- The strict negative family has the strict row of the coefficient matrix. -/
theorem reducedFamily_negative_eq_row {w : ℕ} (hw : 0 < w) (i : BlockIndex w)
    (h : familySpan w .negative ≤ eulerModule w) :
    reducedFamily w .negative h i = ((rowSources .negative i.val).map (reducedNegativeWord w hw)).sum := by
  simp only [rowSources, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  let s := ((blockIndexEquiv w) i).val
  have he := reduce_strictValue_negative hw s (blockIndex_nonempty hw i)
    ((blockIndexEquiv w) i).property.1 (h (Submodule.subset_span ⟨(blockIndexEquiv w) i, rfl⟩))
  rw [show binaryCompositionWord s = rowWord i.val from binaryCompositionWord_decode i.val] at he
  exact he

/-- The strict half-argument family has the half row of the coefficient matrix. -/
theorem reducedFamily_half_eq_row {w : ℕ} (hw : 0 < w) (i : BlockIndex w)
    (h : familySpan w .half ≤ eulerModule w) :
    reducedFamily w .half h i = ((rowSources .half i.val).map (reducedNegativeWord w hw)).sum := by
  let s := ((blockIndexEquiv w) i).val
  let l := pullbackWords halfPullbackLetters ((rowWord i.val).map positiveLetter)
  let F (a : ℤ × List DeletionPoint) : eulerModule w :=
    (a.1 : OddDenominator) • fixedAtWeight w hw a.2
  have he : compositionWord one s = (rowWord i.val).map positiveLetter := by
    refine (compositionWord_decode one i.val).trans ?_
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  have hx : ∀ a ∈ l, (F a : ℝ) = (a.1 : ℝ) * fixedValue a.2 := by
    intro a ha
    have hl := (mem_pullbackWords_length ha).trans
      ((List.length_map _).trans ((rowWord_length i.val).trans i.property))
    change oddDenominatorToReal (a.1 : OddDenominator) * (fixedAtWeight w hw a.2 : ℝ) = _
    rw [map_intCast, coe_fixedAtWeight hw hl]
  have hsum : (((l.map F).sum : eulerModule w) : ℝ) =
      (l.map fun a => (a.1 : ℝ) * fixedValue a.2).sum := by
    change (eulerModule w).subtype (l.map F).sum = _
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left hx)
  have hre : reducedFamily w .half h i =
      reduceEuler w (((-1 : OddDenominator) ^ s.length) • (l.map F).sum) := by
    unfold reducedFamily
    congr 1
    apply Subtype.ext
    change strictValue (1 / 2) s =
      oddDenominatorToReal ((-1 : OddDenominator) ^ s.length) * (((l.map F).sum : eulerModule w) : ℝ)
    rw [hsum, map_pow, map_neg, map_one, strictValue_half_expansion s (blockIndex_nonempty hw i), he]
  rw [hre, reduceEuler_negOnePow_smul, show l.map F = l.map
    (fun x => (x.1 : OddDenominator) • fixedAtWeight w hw x.2) from rfl,
    reduce_list_smul hw l (halfPullback_coeff_mod_two _)]
  change (l.map (reducedFixedValue w hw ∘ Prod.snd)).sum =
    ((weakWords (rowWord i.val)).map (reducedFixedValue w hw ∘ List.map negativeLetter)).sum
  rw [← List.map_map, halfPullback_forget_coefficients, List.map_map]

end

end EulerFibonacci
