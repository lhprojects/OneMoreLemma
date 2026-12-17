import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import OML.EulerFibonacci.Blocks
import OML.EulerFibonacci.Matrices

/-! # The word-algebra realization of the transposed deletion operators -/

namespace EulerFibonacci

noncomputable section

open MovingLetter DeletionPoint

/-- Finite noncommutative polynomials on the indicated alphabet. -/
abbrev WordAlgebra (α : Type*) := MonoidAlgebra (ZMod 2) (FreeMonoid α)

def wordMonomial {α : Type*} (w : List α) : WordAlgebra α :=
  MonoidAlgebra.of _ _ (FreeMonoid.ofList w)

@[simp] theorem wordMonomial_nil {α : Type*} :
    wordMonomial ([] : List α) = 1 := by
  change MonoidAlgebra.of _ _ 1 = _
  rw [map_one]

theorem wordMonomial_append {α : Type*} (u v : List α) :
    wordMonomial (u ++ v) = wordMonomial u * wordMonomial v := by
  simp only [wordMonomial, FreeMonoid.ofList_append, map_mul]

def wordPolynomial {α : Type*} (l : List (List α)) : WordAlgebra α :=
  (l.map wordMonomial).sum

@[simp] theorem wordPolynomial_nil {α : Type*} :
    wordPolynomial ([] : List (List α)) = 0 := rfl

theorem wordPolynomial_append {α : Type*} (u v : List (List α)) :
    wordPolynomial (u ++ v) = wordPolynomial u + wordPolynomial v := by
  simp [wordPolynomial]

theorem wordPolynomial_prepend {α : Type*} (u : List α) (l : List (List α)) :
    wordPolynomial (l.map (u ++ ·)) = wordMonomial u * wordPolynomial l := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [wordPolynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [wordMonomial_append, ih, mul_add]

theorem wordPolynomial_postpend {α : Type*} (v : List α) (l : List (List α)) :
    wordPolynomial (l.map (· ++ v)) = wordPolynomial l * wordMonomial v := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [wordPolynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [wordMonomial_append, ih, add_mul]

theorem wordPolynomial_coeff {α : Type*} [DecidableEq α] (l : List (List α)) (u : List α) :
    (wordPolynomial l).coeff (FreeMonoid.ofList u) = (l.count u : ZMod 2) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    change (wordMonomial v + wordPolynomial l).coeff _ = _
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    by_cases h : v = u
    · subst v
      simp [wordMonomial, MonoidAlgebra.of, add_comm]
    · have h' : FreeMonoid.ofList v ≠ FreeMonoid.ofList u :=
        fun e => h (FreeMonoid.ofList.injective e)
      simp [wordMonomial, MonoidAlgebra.of, h, h']

/-- Extend an operator on basis words linearly, retaining repeated output words. -/
def extendWords {α : Type*} (f : List α → List (List α)) :
    WordAlgebra α →ₗ[ZMod 2] WordAlgebra α :=
  (MonoidAlgebra.basis (FreeMonoid α) (ZMod 2)).constr (ZMod 2)
    (fun m => wordPolynomial (f (FreeMonoid.toList m)))

@[simp] theorem extendWords_wordMonomial {α : Type*} (f : List α → List (List α)) (w : List α) :
    extendWords f (wordMonomial w) = wordPolynomial (f w) := by
  have he : wordMonomial w = MonoidAlgebra.basis (FreeMonoid α) (ZMod 2)
      (FreeMonoid.ofList w) := rfl
  rw [he, extendWords, Module.Basis.constr_basis]
  rfl

theorem extendWords_wordPolynomial {α : Type*} (f : List α → List (List α)) (l : List (List α)) :
    extendWords f (wordPolynomial l) = wordPolynomial (l.flatMap f) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change extendWords f (wordMonomial w + wordPolynomial l) = wordPolynomial (f w ++ l.flatMap f)
    rw [map_add, extendWords_wordMonomial, ih, wordPolynomial_append]

/-- The internal negative-edge derivation on the moving word algebra. -/
def wordDelta : WordAlgebra MovingLetter →ₗ[ZMod 2] WordAlgebra MovingLetter :=
  extendWords internalInsertions

theorem wordDelta_word_mul (u v : MovingWord) :
    wordDelta (wordMonomial u * wordMonomial v) =
      wordDelta (wordMonomial u) * wordMonomial v + wordMonomial u * wordDelta (wordMonomial v) := by
  rw [← wordMonomial_append]
  simp only [wordDelta, extendWords_wordMonomial, internalInsertions_append, wordPolynomial_append,
    wordPolynomial_prepend, wordPolynomial_postpend]

theorem wordDelta_mul (p q : WordAlgebra MovingLetter) :
    wordDelta (p * q) = wordDelta p * q + p * wordDelta q := by
  induction p using MonoidAlgebra.induction_on generalizing q with
  | of m =>
    induction q using MonoidAlgebra.induction_on with
    | of n => exact wordDelta_word_mul (FreeMonoid.toList m) (FreeMonoid.toList n)
    | add q r hq hr => simp only [mul_add, map_add, hq, hr]; abel
    | smul k q hq => simp only [mul_smul_comm, smul_add, map_smul, hq]
  | add p r hp hr => simp only [add_mul, map_add, hp, hr]; abel
  | smul k p hp => simp only [smul_mul_assoc, smul_add, map_smul, hp]

local notation "mX" => wordMonomial [MovingLetter.X]
local notation "mA" => wordMonomial [MovingLetter.A]
local notation "mD" => wordMonomial [MovingLetter.D]

private theorem wordDelta_X : wordDelta mX = 0 := by
  simp [wordDelta, internalInsertions]

private theorem wordDelta_A : wordDelta mA = wordBracket mA mD := by
  simp [wordDelta, internalInsertions, wordPolynomial, wordBracket, sub_eq_add_neg,
    ZModModule.neg_eq_self, ← wordMonomial_append]

private theorem wordDelta_D : wordDelta mD = wordBracket mD mA := by
  simp [wordDelta, internalInsertions, wordPolynomial, wordBracket, sub_eq_add_neg,
    ZModModule.neg_eq_self, ← wordMonomial_append, add_comm]

private theorem wordPolynomial_squaredInsertions (c : DeletionPoint) (w : MovingWord) :
    wordPolynomial (squaredInsertions c w) =
      match c with
      | zero => (mX + mD) * wordMonomial w
      | one => wordDelta (wordMonomial w)
      | negOne => (mA + mD) * wordMonomial w + wordDelta (wordMonomial w) := by
  cases c <;>
    simp [squaredInsertions, wordDelta, wordPolynomial, add_mul, add_assoc,
      ← wordMonomial_append]

/-- The basis transpose is the indicated combination of multiplication and derivation. -/
theorem extendWords_squaredInsertions (c : DeletionPoint) :
    extendWords (squaredInsertions c) =
      match c with
      | zero => LinearMap.mulLeft (ZMod 2) (mX + mD)
      | one => wordDelta
      | negOne => LinearMap.mulLeft (ZMod 2) (mA + mD) + wordDelta := by
  apply (MonoidAlgebra.basis (FreeMonoid MovingLetter) (ZMod 2)).ext
  intro m
  change extendWords (squaredInsertions c) (wordMonomial (FreeMonoid.toList m)) = _
  rw [extendWords_wordMonomial, wordPolynomial_squaredInsertions]
  cases c <;> rfl

/-- The three operators on word polynomials implement successive transposition. -/
theorem applyOperators_eq_wordPolynomial (cs : List DeletionPoint) :
    applyOperators (mX + mD) (mA + mD) wordDelta cs = wordPolynomial (operatorWords cs) := by
  induction cs with
  | nil => simp [applyOperators, operatorWords, wordPolynomial]
  | cons c cs ih =>
    have h (l : List MovingWord) :
        wordPolynomial (l.flatMap (squaredInsertions c)) =
          match c with
          | zero => (mX + mD) * wordPolynomial l
          | one => wordDelta (wordPolynomial l)
          | negOne => (mA + mD) * wordPolynomial l + wordDelta (wordPolynomial l) := by
      induction l with
      | nil => cases c <;> simp
      | cons w l h =>
        rw [List.flatMap_cons, wordPolynomial_append, wordPolynomial_squaredInsertions, h]
        cases c <;> simp only [wordPolynomial, List.map_cons, List.sum_cons, mul_add, map_add]
        abel
    rw [operatorWords, h]
    cases c <;> simp only [applyOperators, ih]

/-- The coefficient of a word in the operator expression equals its mod-two
complete-deletion multiplicity. -/
theorem applyOperators_coeff (cs : List DeletionPoint) (u : MovingWord) :
    (applyOperators (mX + mD) (mA + mD) wordDelta cs).coeff (FreeMonoid.ofList u) =
      (completeDeletions cs u : ZMod 2) := by
  rw [applyOperators_eq_wordPolynomial, wordPolynomial_coeff, completeDeletions_eq_count_operatorWords]

local notation "fX" => wordMonomial ([false] : BinaryWord)
local notation "fV" => wordMonomial ([true] : BinaryWord)

/-- Specialize `D` to `X`, `A` to `V+X`, and fix `X`. -/
def specializeWordAlgebra : WordAlgebra MovingLetter →ₐ[ZMod 2] WordAlgebra Bool :=
  MonoidAlgebra.lift _ _ _ (FreeMonoid.lift fun a => match a with
    | X | D => fX
    | A => fV + fX)

theorem specialize_letter (a : MovingLetter) :
    specializeWordAlgebra (wordMonomial [a]) = match a with
      | X | D => fX
      | A => fV + fX := by
  simp only [specializeWordAlgebra, wordMonomial, MonoidAlgebra.lift_of,
    FreeMonoid.ofList_singleton, FreeMonoid.lift_eval_of]

/-- Every specialized operator expression belongs to the algebra generated by
the one-letter and commutator blocks. -/
theorem specialize_operatorWords_mem_two_blocks (cs : List DeletionPoint) :
    specializeWordAlgebra (wordPolynomial (operatorWords cs)) ∈
      Algebra.adjoin (ZMod 2) ({fV, wordBracket fX fV} : Set (WordAlgebra Bool)) := by
  rw [← applyOperators_eq_wordPolynomial]
  apply specialize_applyOperators_mem_two_blocks wordDelta mX mA mD
    wordDelta_mul wordDelta_X wordDelta_A wordDelta_D
  · simp [specialize_letter, ZModModule.add_self]
  · simp [specialize_letter, add_assoc, ZModModule.add_self]
  · exact specialize_letter D

end

end EulerFibonacci
