import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Edge deletion and its word-basis transpose for the squared pole -/

namespace EulerFibonacci

/-- Labels for the moving poles `0`, `-1`, and `-z²`. -/
inductive MovingLetter
  | X | A | D
  deriving DecidableEq

/-- Deletion point in characteristic zero, before reducing the order. -/
inductive DeletionPoint
  | zero | one | negOne
  deriving DecidableEq

open MovingLetter DeletionPoint

/-- Outer-edge orders from `z`, `1+z`, and `z(1+z)`. -/
def outerOrder : DeletionPoint → MovingLetter → ℕ
  | zero, X | zero, D | negOne, A | negOne, D => 1
  | _, _ => 0

/-- The order two comes from `z²`, and the two orders one from `1-z²`. -/
def innerOrder : DeletionPoint → MovingLetter → MovingLetter → ℕ
  | zero, X, D | zero, D, X => 2
  | one, A, D | one, D, A | negOne, A, D | negOne, D, A => 1
  | _, _, _ => 0

/-- The internal insertion rule uses the ordered pairs `AD` and `DA`. -/
def paired : MovingLetter → MovingLetter → Bool
  | A, D | D, A => true
  | _, _ => false

theorem innerOrder_mod_two (c : DeletionPoint) (a b : MovingLetter) :
    (innerOrder c a b : ZMod 2) = if c ≠ zero ∧ paired a b then 1 else 0 := by
  cases c <;> cases a <;> cases b <;> decide

theorem rightEndpointOrder_mod_two (c : DeletionPoint) (a : MovingLetter) :
    (innerOrder c a X : ZMod 2) = 0 := by
  cases c <;> cases a <;> decide

abbrev MovingWord := List MovingLetter

/-- Every active internal edge deletes each of its adjacent positions once.
This list retains multiplicities when the resulting words agree. -/
def internalDeletions : MovingWord → List MovingWord
  | [] | [_] => []
  | a :: b :: w =>
    (if paired a b then [a :: w, b :: w] else []) ++
      (internalDeletions (b :: w)).map (a :: ·)

/-- Each surviving negative pole may expand into either order of the pair. -/
def internalInsertions : MovingWord → List MovingWord
  | [] => []
  | a :: w =>
    (if a = X then [] else [A :: D :: w, D :: A :: w]) ++
      (internalInsertions w).map (a :: ·)

private theorem count_map_cons (a : MovingLetter) (u : MovingWord) (l : List MovingWord) :
    (l.map (a :: ·)).count u = if u.head? = some a then l.count u.tail else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    cases u with
    | nil => simp [ih]
    | cons b u =>
      by_cases h : b = a
      · subst b
        simp [List.count_cons, ih]
      · simp [ih, h, Ne.symm h]

private theorem count_internalInsertions_short (u v : MovingWord) (h : u.length ≤ 1) :
    (internalInsertions v).count u = 0 := by
  induction v generalizing u with
  | nil => simp [internalInsertions]
  | cons a v ih =>
    cases a <;> cases u with
    | nil => simp [internalInsertions, count_map_cons]
    | cons b u =>
      have hu : u = [] := List.length_eq_zero_iff.mp (by simpa using h)
      subst u
      simp [internalInsertions, count_map_cons, ih]

/-- Transposition is valid over the naturals for the active edge list. -/
theorem count_internalDeletions_eq_count_internalInsertions (u v : MovingWord) :
    (internalDeletions u).count v = (internalInsertions v).count u := by
  induction u generalizing v with
  | nil =>
    simp [internalDeletions, count_internalInsertions_short]
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons d v =>
        simp [internalDeletions, count_internalInsertions_short]
    | cons b u =>
      cases v with
      | nil =>
        cases a <;> cases b <;>
          simp [internalDeletions, internalInsertions, paired, count_map_cons]
      | cons d v =>
        simp only [internalDeletions, internalInsertions, List.count_append, count_map_cons,
          List.head?_cons, List.tail_cons, Option.some.injEq, ih v]
        cases a <;> cases b <;> cases d <;>
          simp [paired, List.count_cons] <;> simp only [eq_comm (a := u) (b := v)]

/-- The mod-two edge rule on every word. The right endpoint contributes zero. -/
def squaredDeletions (c : DeletionPoint) (u : MovingWord) : List MovingWord :=
  (match u with
    | [] => []
    | a :: w => if outerOrder c a = 1 then [w] else []) ++
  (if c = zero then [] else internalDeletions u)

/-- The three transposes, given as word lists for (M_{X+D}), (delta),
and (M_{A+D}+delta). -/
def squaredInsertions : DeletionPoint → MovingWord → List MovingWord
  | zero, v => [X :: v, D :: v]
  | one, v => internalInsertions v
  | negOne, v => [A :: v, D :: v] ++ internalInsertions v

theorem count_squaredDeletions_eq_count_squaredInsertions
    (c : DeletionPoint) (u v : MovingWord) :
    (squaredDeletions c u).count v = (squaredInsertions c v).count u := by
  cases u with
  | nil =>
    cases c <;>
      simp [squaredDeletions, squaredInsertions, count_internalDeletions_eq_count_internalInsertions]
  | cons a u =>
    cases c <;> cases a <;>
      simp [squaredDeletions, squaredInsertions, outerOrder, List.count_cons,
        count_internalDeletions_eq_count_internalInsertions] <;> simp only [eq_comm (a := u) (b := v)]

/-- Complete deletion, counting strings with the first deletion on the left. -/
def completeDeletions : List DeletionPoint → MovingWord → ℕ
  | [], u => if u = [] then 1 else 0
  | c :: cs, u => ((squaredDeletions c u).map (completeDeletions cs)).sum

/-- The transpose acts on the empty word, with the rightmost operator first. -/
def operatorWords : List DeletionPoint → List MovingWord
  | [] => [[]]
  | c :: cs => (operatorWords cs).flatMap (squaredInsertions c)

private theorem count_flatMap_words (u : MovingWord) (l : List MovingWord)
    (f : MovingWord → List MovingWord) :
    (l.flatMap f).count u = (l.map (fun v => (f v).count u)).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]

private theorem sum_count_mul (s : Finset MovingWord) (l : List MovingWord)
    (f : MovingWord → ℕ) (h : l.toFinset ⊆ s) :
    (l.map f).sum = ∑ v ∈ s, l.count v * f v := by
  rw [← Finset.sum_subset h (fun x _ hx => ?_)]
  · simpa [nsmul_eq_mul, List.count_eq_countP, Bool.beq_eq_decide_eq] using (Finset.sum_list_map_count l f)
  · rw [List.count_eq_zero.mpr (fun hm => hx (List.mem_toFinset.mpr hm)), zero_mul]

/-- Successive transposition reverses the order of application and preserves
the multiplicity of the empty word, hence also its residue modulo two. -/
theorem completeDeletions_eq_count_operatorWords (cs : List DeletionPoint) (u : MovingWord) :
    completeDeletions cs u = (operatorWords cs).count u := by
  induction cs generalizing u with
  | nil =>
    cases u <;> simp [completeDeletions, operatorWords]
  | cons c cs ih =>
    let s := (squaredDeletions c u).toFinset ∪ (operatorWords cs).toFinset
    simp only [completeDeletions, operatorWords, count_flatMap_words,
      ← count_squaredDeletions_eq_count_squaredInsertions]
    rw [sum_count_mul s _ _ Finset.subset_union_left,
      sum_count_mul s _ _ Finset.subset_union_right]
    apply Finset.sum_congr rfl
    intro v _
    rw [ih v, Nat.mul_comm]

/-- The internal insertion rule obeys Leibniz on word concatenation, including
the multiplicities and the two orders of the negative pair. -/
theorem internalInsertions_append (u v : MovingWord) :
    internalInsertions (u ++ v) =
      (internalInsertions u).map (· ++ v) ++ (internalInsertions v).map (u ++ ·) := by
  induction u with
  | nil => simp [internalInsertions]
  | cons a u ih =>
    cases a <;>
      simp [internalInsertions, ih, List.map_append, List.map_map, Function.comp_def]

theorem length_of_mem_internalInsertions {u v : MovingWord}
    (h : u ∈ internalInsertions v) : u.length = v.length + 1 := by
  induction v generalizing u with
  | nil => simp [internalInsertions] at h
  | cons a v ih =>
    rw [internalInsertions] at h
    rcases List.mem_append.mp h with h | h
    · cases a <;> simp at h
      all_goals rcases h with rfl | rfl <;> simp
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      simp only [List.length_cons, ih hw]

theorem length_of_mem_squaredInsertions {c : DeletionPoint} {u v : MovingWord}
    (h : u ∈ squaredInsertions c v) : u.length = v.length + 1 := by
  cases c with
  | zero =>
    simp [squaredInsertions] at h
    rcases h with rfl | rfl <;> rfl
  | one => exact length_of_mem_internalInsertions h
  | negOne =>
    rcases List.mem_append.mp h with ht | hi
    · simp at ht
      rcases ht with rfl | rfl <;> rfl
    · exact length_of_mem_internalInsertions hi

/-- After applying a deletion string's transpose to the empty word,
every word in its support has the length of the string. -/
theorem length_of_mem_operatorWords {cs : List DeletionPoint} {u : MovingWord}
    (h : u ∈ operatorWords cs) : u.length = cs.length := by
  induction cs generalizing u with
  | nil =>
    have : u = [] := by simpa [operatorWords] using h
    simp [this]
  | cons c cs ih =>
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp h
    rw [length_of_mem_squaredInsertions hu, ih hv, List.length_cons]


private theorem sum_count_singleton {α : Type*} [BEq α] [LawfulBEq α] (a : α) (l : List α) :
    (l.map fun u => [a].count u).sum = l.count a := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have he : [a].count u = [u].count a := by
      by_cases h : a = u
      · subst u; rfl
      · simp [h, Ne.symm h]
    rw [he]
    exact (List.count_append (a := a) (l₁ := [u]) (l₂ := l)).symm

theorem sum_list_count_flip {α : Type*} [BEq α] [LawfulBEq α] (l r : List α) :
    (r.map (fun a => l.count a)).sum = (l.map (fun a => r.count a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he : (r.map (fun b => (a :: l).count b)) =
        r.map (fun b => [a].count b + l.count b) :=
      List.map_congr_left (fun b _ => List.count_append (a := b) (l₁ := [a]) (l₂ := l))
    rw [he, List.sum_map_add, sum_count_singleton, ih]
    rfl

end EulerFibonacci
