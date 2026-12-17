import OML.EulerFibonacci.ShuffleCoderivation

/-! # The single deletion shuffle rule -/

namespace EulerFibonacci

open PolylogDepth.Ratios.Shuffle

private theorem count_map_pairLeft {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (l : List α) (a : α) (b c : β) :
    (l.map (·, c)).count (a, b) = if c == b then l.count a else 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    by_cases h : c = b
    · subst c
      simp [List.count_cons, beq_iff_eq, ih]
      change (if ((u == a) && (b == b)) then 1 else 0 : ℕ) = if u == a then 1 else 0
      rw [show (b == b) = true from beq_iff_eq.mpr rfl, Bool.and_true]
    · simp [ih, h]

private theorem count_map_pairRight {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (l : List β) (a c : α) (b : β) :
    (l.map (c, ·)).count (a, b) = if c == a then l.count b else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    by_cases h : c = a
    · subst c
      simp [List.count_cons, beq_iff_eq, ih]
      change (if ((a == a) && (v == b)) then 1 else 0 : ℕ) = if v == b then 1 else 0
      rw [show (a == a) = true from beq_iff_eq.mpr rfl, Bool.true_and]
    · simp [ih, h]

private def pairDeletions (c : DeletionPoint) (uv : MovingWord × MovingWord) :
    List (MovingWord × MovingWord) :=
  (squaredDeletions c uv.1).map (·, uv.2) ++ (squaredDeletions c uv.2).map (uv.1, ·)

private theorem pairInsertions_count (c : DeletionPoint) (uv pq : MovingWord × MovingWord) :
    (pairInsertions c pq).count uv = (pairDeletions c uv).count pq := by
  obtain ⟨u, v⟩ := uv
  obtain ⟨p, q⟩ := pq
  simp only [pairInsertions, pairDeletions, List.count_append, count_map_pairLeft, count_map_pairRight,
    count_squaredDeletions_eq_count_squaredInsertions]
  simp only [beq_iff_eq, eq_comm (a := u) (b := p), eq_comm (a := v) (b := q)]

private theorem count_flatMap_at_transpose {α β : Type*}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → List β) (g : β → List α) (h : ∀ a b, (f a).count b = (g b).count a)
    (l : List α) (b : β) :
    (l.flatMap f).count b = ((g b).map (fun a => l.count a)).sum := by
  rw [List.count_flatMap]
  simp only [Function.comp_def, h]
  exact sum_list_count_flip _ _

private theorem lhs_coefficient (l : List MovingWord) (u v : MovingWord) :
    (wordCoproduct (wordPolynomial l)).coeff (pairWord u v) =
      ((l.map (fun w => (shuffles u v).count w)).sum : ZMod 2) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change (wordCoproduct (wordMonomial w + wordPolynomial l)).coeff (pairWord u v) = _
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, wordCoproduct_coeff, ih,
      List.map_cons, List.sum_cons, Nat.cast_add]

/-- A deletion is a shuffle derivation modulo two. The natural multiplicities
are reduced after all equal output words have been counted. -/
theorem shuffle_singleDeletion_coeff (c : DeletionPoint) (u v w : MovingWord) :
    (((shuffles u v).flatMap (squaredDeletions c)).count w : ZMod 2) =
      ((((squaredDeletions c u).flatMap (shuffles · v)).count w +
        ((squaredDeletions c v).flatMap (shuffles u ·)).count w : ℕ) : ZMod 2) := by
  have hc := congrArg (fun p : PairWordAlgebra MovingLetter => p.coeff (pairWord u v))
    (wordCoproduct_wordOperator c (wordMonomial w))
  simp only [extendWords_wordMonomial, lhs_coefficient, wordCoproduct_wordMonomial,
    pairOperator_pairPolynomial, pairPolynomial_coeff] at hc
  rw [count_flatMap_at_transpose (pairInsertions c) (pairDeletions c)
    (fun p q => pairInsertions_count c q p)] at hc
  simp only [pairDeletions, List.map_append, List.map_map, List.sum_append, Function.comp_def,
    complementarySubwords_count] at hc
  rw [List.count_flatMap]
  simp only [Function.comp_def, count_squaredDeletions_eq_count_squaredInsertions]
  rw [sum_list_count_flip (squaredInsertions c w) (shuffles u v), List.count_flatMap, List.count_flatMap]
  exact hc

end EulerFibonacci
