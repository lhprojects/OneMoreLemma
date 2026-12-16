import OML.Zlobin2.StuffleAlgebra

namespace Zlobin2.StuffleAlgebra

open scoped StuffleAlgebra

private abbrev b : Block := (0, false)

private def insertSingleton (a : Block) : ℕ → List (List Block)
  | 0 => [[a]]
  | n + 1 => (a :: List.replicate (n + 1) b) :: (insertSingleton a n).map (b :: ·)

private def mergedSingleton (a : Block) : ℕ → List (List Block)
  | 0 => []
  | n + 1 => insertSingleton (mergeBlock a b) n

private theorem stuffle_singleton_replicate (a : Block) (n : ℕ) :
    (stuffle [a] (List.replicate n b)).Perm (insertSingleton a n ++ mergedSingleton a n) := by
  induction n with
  | zero => simp [insertSingleton, mergedSingleton, products_nil_right]
  | succ n ih =>
    change (products (some mergeBlock) [a] (b :: List.replicate n b)).Perm _
    rw [products_cons]
    simp only [products.eq_1, List.map_cons, List.map_nil, List.singleton_append, mergedTerms,
      insertSingleton]
    apply List.Perm.cons
    change (((stuffle [a] (List.replicate n b)).map (b :: ·)) ++
      [mergeBlock a b :: List.replicate n b]).Perm _
    have h := ih.map (b :: ·)
    rw [List.map_append] at h
    refine (h.append_right _).trans ?_
    cases n with
    | zero => simp [mergedSingleton, insertSingleton]
    | succ n =>
      simp only [mergedSingleton, insertSingleton]
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left _

private theorem insertSingleton_same (n : ℕ) :
    insertSingleton b n = List.replicate (n + 1) (List.replicate (n + 1) b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [insertSingleton, ih, List.map_replicate, List.replicate_succ]

private theorem singleton_insert_merge (j n : ℕ) (hj : j ≤ n) :
    word [(j, false)] * word (List.replicate (n - j) b) =
      wordList (insertSingleton (j, false) (n - j)) +
        if j < n then wordList (insertSingleton (j + 1, false) (n - (j + 1))) else 0 := by
  change product (word [(j, false)]) (word (List.replicate (n - j) b)) = _
  rw [product_word, show wordList (stuffle [(j, false)] (List.replicate (n - j) b)) =
    wordList (insertSingleton (j, false) (n - j) ++ mergedSingleton (j, false) (n - j)) from
      ((stuffle_singleton_replicate _ _).map word).sum_eq, wordList_append]
  congr 1
  by_cases h : j < n
  · have hn : n - j = n - (j + 1) + 1 := by omega
    rw [ite_eq_left h, hn]
    simp [mergedSingleton, mergeBlock, mergeSize]
  · rw [ite_eq_right h, show n - j = 0 by omega]
    rfl

/-- Newton's identity for the pure positive run in the stuffle algebra.
The merge with one singleton cancels the next insertion in the alternating sum. -/
theorem pure_stuffle_newton (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j) •
        (word [(j, false)] * word (List.replicate (n - j) b)) =
      ((n + 1 : ℕ) : ℚ) • word (List.replicate (n + 1) b) := by
  let F j := if j ≤ n then ((-1 : ℚ) ^ j) • wordList (insertSingleton (j, false) (n - j)) else 0
  calc
    _ = ∑ j ∈ Finset.range (n + 1), (F j - F (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [singleton_insert_merge j n h]
      dsimp only [F]
      by_cases hj' : j < n
      · rw [ite_eq_left hj', ite_eq_left h, ite_eq_left (Nat.succ_le_of_lt hj'), smul_add, pow_succ,
          mul_neg_one, neg_smul, sub_neg_eq_add]
      · rw [ite_eq_right hj', ite_eq_left h, ite_eq_right (by omega : ¬ j + 1 ≤ n),
          add_zero, sub_zero]
    _ = F 0 - F (n + 1) := by
      simpa only [← Finset.sum_neg_distrib, neg_sub] using
        congrArg Neg.neg (Finset.sum_range_sub F (n + 1))
    _ = _ := by
      have hn : ¬ n + 1 ≤ n := by omega
      simp only [F, Nat.zero_le, ite_true, pow_zero, one_smul, Nat.sub_zero, ite_eq_right hn,
        sub_zero, insertSingleton_same]
      rw [Nat.cast_smul_eq_nsmul]
      simp only [wordList, List.map_replicate, List.sum_replicate]

end Zlobin2.StuffleAlgebra
