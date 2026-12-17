import OML.EulerFibonacci.ShuffleCoproduct

/-! # The internal edge operator is a coderivation for the primitive coproduct -/

namespace EulerFibonacci

noncomputable section

open MovingLetter DeletionPoint

private theorem pairPolynomial_mul_right {α : Type*} (l : List (List α × List α)) (u v : List α) :
    pairPolynomial l * pairMonomial u v =
      pairPolynomial (l.map fun (p, q) => (p ++ u, q ++ v)) := by
  induction l with
  | nil => simp
  | cons pq l ih =>
    obtain ⟨p, q⟩ := pq
    simp only [pairPolynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_mul, ih, pairMonomial_mul]

private theorem pairPolynomial_mul_left {α : Type*} (l : List (List α × List α)) (u v : List α) :
    pairMonomial u v * pairPolynomial l =
      pairPolynomial (l.map fun (p, q) => (u ++ p, v ++ q)) := by
  induction l with
  | nil => simp
  | cons pq l ih =>
    obtain ⟨p, q⟩ := pq
    simp only [pairPolynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, pairMonomial_mul]

/-- Insert the negative pair in either tensor factor. -/
def pairDelta : PairWordAlgebra MovingLetter →ₗ[ZMod 2] PairWordAlgebra MovingLetter :=
  (MonoidAlgebra.basis (FreeMonoid MovingLetter × FreeMonoid MovingLetter) (ZMod 2)).constr
    (ZMod 2) fun (u, v) =>
      pairPolynomial ((internalInsertions (FreeMonoid.toList u)).map (·, FreeMonoid.toList v)) +
        pairPolynomial ((internalInsertions (FreeMonoid.toList v)).map (FreeMonoid.toList u, ·))

theorem pairDelta_pairMonomial (u v : MovingWord) :
    pairDelta (pairMonomial u v) =
      pairPolynomial ((internalInsertions u).map (·, v)) +
        pairPolynomial ((internalInsertions v).map (u, ·)) := by
  change pairDelta (MonoidAlgebra.basis _ _ (pairWord u v)) = _
  rw [pairDelta, Module.Basis.constr_basis]
  rfl

private theorem pairDelta_pair_mul (u v p q : MovingWord) :
    pairDelta (pairMonomial u v * pairMonomial p q) =
      pairDelta (pairMonomial u v) * pairMonomial p q +
        pairMonomial u v * pairDelta (pairMonomial p q) := by
  simp only [pairMonomial_mul, pairDelta_pairMonomial, internalInsertions_append, List.map_append,
    pairPolynomial_append, add_mul, mul_add, pairPolynomial_mul_left, pairPolynomial_mul_right,
    List.map_map, Function.comp_def]
  abel

theorem pairDelta_mul (p q : PairWordAlgebra MovingLetter) :
    pairDelta (p * q) = pairDelta p * q + p * pairDelta q := by
  induction p using MonoidAlgebra.induction_on generalizing q with
  | of uv =>
    obtain ⟨u, v⟩ := uv
    induction q using MonoidAlgebra.induction_on with
    | of pq =>
      obtain ⟨p, q⟩ := pq
      exact pairDelta_pair_mul (FreeMonoid.toList u) (FreeMonoid.toList v)
        (FreeMonoid.toList p) (FreeMonoid.toList q)
    | add q r hq hr => simp only [mul_add, map_add, hq, hr]; abel
    | smul k q hq => simp only [mul_smul_comm, smul_add, map_smul, hq]
  | add p r hp hr => simp only [add_mul, map_add, hp, hr]; abel
  | smul k p hp => simp only [smul_mul_assoc, smul_add, map_smul, hp]

private theorem pairDelta_wordCoproduct_letter (a : MovingLetter) :
    wordCoproduct (wordDelta (wordMonomial [a])) =
      pairDelta (wordCoproduct (wordMonomial [a])) := by
  rw [wordCoproduct_letter, map_add, pairDelta_pairMonomial, pairDelta_pairMonomial]
  have h (x y : PairWordAlgebra MovingLetter) :
      y + x + (x + y) = 0 := by
    calc
      y + x + (x + y) = (x + x) + (y + y) := by abel
      _ = 0 := by simp [ZModModule.add_self]
  cases a <;>
    simp [wordDelta, internalInsertions, wordPolynomial, wordCoproduct_wordMonomial,
      complementarySubwords, pairPolynomial]
  all_goals
    conv_lhs =>
      calc
        _ = (pairMonomial [A, D] [] + pairMonomial [D, A] [] +
              (pairMonomial [] [A, D] + pairMonomial [] [D, A])) +
              (pairMonomial [A] [D] + pairMonomial [D] [A] +
                (pairMonomial [D] [A] + pairMonomial [A] [D])) := by abel
        _ = (pairMonomial [A, D] [] + pairMonomial [D, A] [] +
              (pairMonomial [] [A, D] + pairMonomial [] [D, A])) := by rw [h, add_zero]

private theorem pairDelta_one : pairDelta 1 = 0 := by
  rw [← pairMonomial_nil, pairDelta_pairMonomial]
  simp [internalInsertions]

/-- The internal insertion derivation commutes with the primitive coproduct
when it acts on both tensor factors after applying the coproduct. -/
theorem wordCoproduct_wordDelta (p : WordAlgebra MovingLetter) :
    wordCoproduct (wordDelta p) = pairDelta (wordCoproduct p) := by
  induction p using MonoidAlgebra.induction_on with
  | of m =>
    change wordCoproduct (wordDelta (wordMonomial (FreeMonoid.toList m))) =
      pairDelta (wordCoproduct (wordMonomial (FreeMonoid.toList m)))
    generalize FreeMonoid.toList m = w
    induction w with
    | nil =>
      have h : wordDelta (wordMonomial []) = 0 := by
        rw [wordDelta, extendWords_wordMonomial]
        rfl
      rw [h, map_zero, wordMonomial_nil, map_one, pairDelta_one]
    | cons a w ih =>
      change wordCoproduct (wordDelta (wordMonomial ([a] ++ w))) =
        pairDelta (wordCoproduct (wordMonomial ([a] ++ w)))
      rw [wordMonomial_append, wordDelta_mul, map_add, map_mul, map_mul, map_mul,
        pairDelta_mul, pairDelta_wordCoproduct_letter, ih]
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul r p hp => simp only [map_smul, hp]

local notation "mX" => wordMonomial [MovingLetter.X]
local notation "mA" => wordMonomial [MovingLetter.A]
local notation "mD" => wordMonomial [MovingLetter.D]

/-- On the pair of word factors the outer insertion can occur in either
factor, and the internal operator acts by the pair derivation. -/
def pairOperator : DeletionPoint → PairWordAlgebra MovingLetter →ₗ[ZMod 2] PairWordAlgebra MovingLetter
  | zero => LinearMap.mulLeft (ZMod 2) (wordCoproduct (mX + mD))
  | one => pairDelta
  | negOne => LinearMap.mulLeft (ZMod 2) (wordCoproduct (mA + mD)) + pairDelta

theorem wordCoproduct_wordOperator (c : DeletionPoint) (p : WordAlgebra MovingLetter) :
    wordCoproduct (extendWords (squaredInsertions c) p) = pairOperator c (wordCoproduct p) := by
  rw [extendWords_squaredInsertions]
  cases c <;>
    simp [pairOperator, map_mul, wordCoproduct_wordDelta]

/-- The transposed pair operator applies a single insertion to either factor. -/
def pairInsertions (c : DeletionPoint) (uv : MovingWord × MovingWord) :
    List (MovingWord × MovingWord) :=
  (squaredInsertions c uv.1).map (·, uv.2) ++ (squaredInsertions c uv.2).map (uv.1, ·)

theorem pairOperator_pairMonomial (c : DeletionPoint) (u v : MovingWord) :
    pairOperator c (pairMonomial u v) = pairPolynomial (pairInsertions c (u, v)) := by
  cases c <;>
    simp [pairOperator, pairInsertions, squaredInsertions, pairDelta_pairMonomial,
      pairPolynomial, map_add, add_mul, pairMonomial_mul] <;> abel

theorem pairOperator_pairPolynomial (c : DeletionPoint) (l : List (MovingWord × MovingWord)) :
    pairOperator c (pairPolynomial l) = pairPolynomial (l.flatMap (pairInsertions c)) := by
  induction l with
  | nil => simp
  | cons uv l ih =>
    obtain ⟨u, v⟩ := uv
    change pairOperator c (pairMonomial u v + pairPolynomial l) =
      pairPolynomial (pairInsertions c (u, v) ++ l.flatMap (pairInsertions c))
    rw [map_add, pairOperator_pairMonomial, ih, pairPolynomial_append]


end

end EulerFibonacci
