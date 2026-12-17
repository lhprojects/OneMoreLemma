import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import OML.EulerFibonacci.WordAlgebra

/-! # Extraction of the homogeneous span of products of the two blocks -/

namespace EulerFibonacci

noncomputable section

open MovingLetter

local notation "fX" => wordMonomial ([false] : BinaryWord)
local notation "fV" => wordMonomial ([true] : BinaryWord)

/-- The specialized expansion retains multiplicity before reduction. -/
def specializeWordList : MovingWord → List BinaryWord
  | [] => [[]]
  | X :: w | D :: w => (specializeWordList w).map (false :: ·)
  | A :: w => (specializeWordList w).map (true :: ·) ++ (specializeWordList w).map (false :: ·)

private theorem specializeWordAlgebra_wordMonomial (w : MovingWord) :
    specializeWordAlgebra (wordMonomial w) = wordPolynomial (specializeWordList w) := by
  induction w with
  | nil => simp [specializeWordList, wordPolynomial]
  | cons a w ih =>
    change specializeWordAlgebra (wordMonomial ([a] ++ w)) = _
    rw [wordMonomial_append, map_mul, specialize_letter, ih]
    cases a with
    | X => exact (wordPolynomial_prepend [false] _).symm
    | D => exact (wordPolynomial_prepend [false] _).symm
    | A =>
      change (fV + fX) * wordPolynomial _ =
        wordPolynomial ((specializeWordList w).map ([true] ++ ·) ++
          (specializeWordList w).map ([false] ++ ·))
      rw [add_mul, wordPolynomial_append, wordPolynomial_prepend, wordPolynomial_prepend]

theorem specializeWordAlgebra_wordPolynomial (l : List MovingWord) :
    specializeWordAlgebra (wordPolynomial l) = wordPolynomial (l.flatMap specializeWordList) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change specializeWordAlgebra (wordMonomial w + wordPolynomial l) =
      wordPolynomial (specializeWordList w ++ l.flatMap specializeWordList)
    rw [map_add, specializeWordAlgebra_wordMonomial, ih, wordPolynomial_append]

theorem length_of_mem_specializeWordList {u : BinaryWord} {w : MovingWord}
    (h : u ∈ specializeWordList w) : u.length = w.length := by
  induction w generalizing u with
  | nil =>
    have : u = [] := by simpa [specializeWordList] using h
    simp [this]
  | cons a w ih =>
    cases a with
    | X =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      simp only [List.length_cons, ih hv]
    | D =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      simp only [List.length_cons, ih hv]
    | A =>
      rcases List.mem_append.mp h with h | h <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h <;>
        simp only [List.length_cons, ih hv]

def blockProduct (t : List Bool) : WordAlgebra Bool :=
  wordPolynomial (blockWords t)

@[simp] theorem blockProduct_nil : blockProduct [] = 1 := by simp [blockProduct, wordPolynomial, blockWords]

private theorem blockProduct_cons (a : Bool) (t : List Bool) :
    blockProduct (a :: t) = (if a then wordBracket fX fV else fV) * blockProduct t := by
  cases a with
  | false => exact wordPolynomial_prepend [true] _
  | true =>
    have hb : wordBracket fX fV = wordMonomial [false, true] + wordMonomial [true, false] := by
      simp [wordBracket, sub_eq_add_neg, ZModModule.neg_eq_self, ← wordMonomial_append]
    change wordPolynomial ((blockWords t).map ([false, true] ++ ·) ++
      (blockWords t).map ([true, false] ++ ·)) = wordBracket fX fV * blockProduct t
    rw [hb, add_mul, wordPolynomial_append, wordPolynomial_prepend, wordPolynomial_prepend]
    rfl

theorem blockProduct_append (s t : List Bool) :
    blockProduct (s ++ t) = blockProduct s * blockProduct t := by
  induction s with
  | nil => simp
  | cons a s ih => simp [blockProduct_cons, ih, mul_assoc]

private theorem mem_range_blockProduct_of_mem_closure {p : WordAlgebra Bool}
    (hp : p ∈ Submonoid.closure ({fV, wordBracket fX fV} : Set (WordAlgebra Bool))) :
    p ∈ Set.range blockProduct := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases (show p = fV ∨ p = wordBracket fX fV by simpa using hp) with rfl | rfl
    · exact ⟨[false], by simp [blockProduct_cons]⟩
    · exact ⟨[true], by simp [blockProduct_cons]⟩
  | one => exact ⟨[], blockProduct_nil⟩
  | mul p q _ _ hp hq =>
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    exact ⟨s ++ t, blockProduct_append s t⟩

/-- Linear projection onto words of a fixed length. -/
def wordLengthPart {α : Type*} (w : ℕ) : WordAlgebra α →ₗ[ZMod 2] WordAlgebra α :=
  (MonoidAlgebra.basis (FreeMonoid α) (ZMod 2)).constr (ZMod 2) fun m =>
    if (FreeMonoid.toList m).length = w then wordMonomial (FreeMonoid.toList m) else 0

theorem wordLengthPart_monomial {α : Type*} (w : ℕ) (u : List α) :
    wordLengthPart w (wordMonomial u) = if u.length = w then wordMonomial u else 0 := by
  have he : wordMonomial u = MonoidAlgebra.basis (FreeMonoid α) (ZMod 2)
      (FreeMonoid.ofList u) := rfl
  rw [he, wordLengthPart, Module.Basis.constr_basis]
  rfl

theorem wordLengthPart_homogeneous {α : Type*} (w d : ℕ) (l : List (List α))
    (h : ∀ u ∈ l, u.length = d) :
    wordLengthPart w (wordPolynomial l) = if d = w then wordPolynomial l else 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    change wordLengthPart w (wordMonomial u + wordPolynomial l) =
      if d = w then wordMonomial u + wordPolynomial l else 0
    rw [map_add, wordLengthPart_monomial, h u (by simp), ih (fun q hq => h q (by simp [hq]))]
    split <;> simp_all

private theorem specialize_operatorWords_homogeneous (cs : List DeletionPoint) :
    wordLengthPart cs.length (specializeWordAlgebra (wordPolynomial (operatorWords cs))) =
      specializeWordAlgebra (wordPolynomial (operatorWords cs)) := by
  rw [specializeWordAlgebra_wordPolynomial, wordLengthPart_homogeneous cs.length cs.length]
  · simp
  · intro u hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    exact (length_of_mem_specializeWordList hu).trans (length_of_mem_operatorWords hv)

/-- The weight-`w` products of the two Fibonacci blocks. -/
def weightBlockSpan (w : ℕ) : Submodule (ZMod 2) (WordAlgebra Bool) :=
  Submodule.span _ (Set.range fun t : BlockIndex w => blockProduct t.val)

private theorem map_wordLengthPart_blockProduct (w : ℕ) :
    (Submodule.span _ (Set.range blockProduct)).map (wordLengthPart w) ≤ weightBlockSpan w := by
  rw [Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  change wordLengthPart w (wordPolynomial (blockWords t)) ∈ weightBlockSpan w
  rw [wordLengthPart_homogeneous w (blockWeight t) _ (fun _ h => (blockWords_degree h).1)]
  split
  · rename_i h
    exact Submodule.subset_span ⟨⟨t, h⟩, rfl⟩
  · exact zero_mem _

/-- Each specialized operator polynomial is a linear combination of products
of the two Fibonacci blocks of its exact weight. -/
theorem specialize_operatorWords_mem_weightBlockSpan (cs : List DeletionPoint) :
    specializeWordAlgebra (wordPolynomial (operatorWords cs)) ∈ weightBlockSpan cs.length := by
  have hp := specialize_operatorWords_mem_two_blocks cs
  change specializeWordAlgebra (wordPolynomial (operatorWords cs)) ∈
    (Algebra.adjoin (ZMod 2) ({fV, wordBracket fX fV} : Set (WordAlgebra Bool))).toSubmodule at hp
  rw [Algebra.adjoin_eq_span] at hp
  have hspan := Submodule.span_mono
    (fun _ h => mem_range_blockProduct_of_mem_closure h) hp
  have hm := Submodule.mem_map_of_mem (f := wordLengthPart cs.length) hspan
  have h := map_wordLengthPart_blockProduct cs.length hm
  rwa [specialize_operatorWords_homogeneous] at h

theorem specialize_operatorWords_exists_coeff (cs : List DeletionPoint) :
    ∃ a : BlockIndex cs.length → ZMod 2,
      ∑ t, a t • blockProduct t.val = specializeWordAlgebra (wordPolynomial (operatorWords cs)) :=
  (Submodule.mem_span_range_iff_exists_fun _).mp (specialize_operatorWords_mem_weightBlockSpan cs)

end

end EulerFibonacci
