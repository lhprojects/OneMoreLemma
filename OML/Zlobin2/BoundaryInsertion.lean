import OML.Zlobin2.ShuffleAlgebra
import OML.Zlobin2.DifferentialProducts

namespace Zlobin2

/-- Shuffling a singleton inserts it at every position, retaining multiplicity. -/
theorem shuffle_singleton_cons (a b : α) (w : List α) :
    shuffle [a] (b :: w) = (a :: b :: w) :: (shuffle [a] w).map (b :: ·) := by
  simp [products_cons, mergedTerms, products.eq_1]

theorem shuffle_singleton_snoc (a b : α) (w : List α) :
    shuffle [a] (w ++ [b]) = (shuffle [a] w).map (· ++ [b]) ++ [w ++ [b, a]] := by
  induction w with
  | nil => simp [shuffle_singleton_cons, shuffle_nil_right]
  | cons c w ih =>
    simp [shuffle_singleton_cons, ih, List.map_append, List.map_map, Function.comp_def]

/-- Reversing an insertion reverses its inputs and preserves every multiplicity. -/
theorem shuffle_singleton_reverse (a : α) (w : List α) :
    ((shuffle [a] w).map List.reverse).Perm (shuffle [a] w.reverse) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [shuffle_singleton_cons, List.reverse_cons, shuffle_singleton_snoc]
    simp only [List.map_cons, List.reverse_cons, List.map_map, Function.comp_def]
    have h := ih.map (· ++ [b])
    rw [List.map_map] at h
    rw [List.append_assoc w.reverse [b] [a]]
    change ((w.reverse ++ [b, a]) :: (shuffle [a] w).map (fun x => x.reverse ++ [b])).Perm
      ((shuffle [a] w.reverse).map (· ++ [b]) ++ [w.reverse ++ [b, a]])
    exact ((List.Perm.cons _ h).trans (List.perm_append_comm (l₁ := [_])))

theorem leadingCopies_peelLetter [DecidableEq α] (a : α) (w : List α) :
    leadingCopies a w = (peelLetter a w).1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : b = a
    · subst b
      cases he : peelLetter a w
      simpa [leadingCopies, peelLetter, he] using ih
    · simp [leadingCopies, peelLetter, h]

theorem leadingCopies_le_length [DecidableEq α] (a : α) (w : List α) :
    leadingCopies a w ≤ w.length := by
  have h := congrArg List.length (peelLetter_join a w)
  rw [← leadingCopies_peelLetter] at h
  simp at h
  omega

theorem leadingCopies_shuffle_singleton [DecidableEq α] (a b : α) (u v : List α)
    (hv : v ∈ shuffle [a] u) :
    leadingCopies b v ≤ leadingCopies b u + if a = b then 1 else 0 := by
  induction u generalizing v with
  | nil =>
    have he : v = [a] := by simpa using hv
    subst v
    by_cases h : a = b <;> simp [leadingCopies, h]
  | cons c u ih =>
    rw [shuffle_singleton_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · by_cases h : a = b <;> simp [leadingCopies, h, Nat.add_comm]
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp hv
      subst v
      have hh := ih t ht
      by_cases h : c = b
      · simp only [leadingCopies, h, ite_true]
        omega
      · simp [leadingCopies, h]

abbrev positiveLetter : Letter := .sign false

/-- The order used for the triangular change of basis. -/
def boundaryScore (w : Word) : ℕ :=
  leadingCopies positiveLetter w + leadingCopies Letter.zero w.reverse

theorem boundaryScore_runs (w : Word) :
    boundaryScore w = (boundaryRuns w).1 + (boundaryRuns w).2.2 := by
  generalize he : boundaryRuns w = x
  obtain ⟨a, u, b⟩ := x
  have h := boundaryRuns_join w
  have hu := boundaryRuns_middle w
  rw [he] at h hu
  change joinBoundary a u b = w at h
  change u = [] ∨ AdmissibleWord u at hu
  unfold boundaryScore
  rw [leadingCopies_peelLetter, leadingCopies_peelLetter]
  have hleft : (u ++ List.replicate b Letter.zero).head? ≠ some positiveLetter := by
    rcases hu with rfl | huv
    · cases b <;> simp [List.replicate_succ]
    · cases u with
      | nil => cases huv.1
      | cons c u => exact huv.2
  have hright : (u.reverse ++ List.replicate a positiveLetter).head? ≠ some Letter.zero := by
    rcases hu with rfl | huv
    · cases a <;> simp [List.replicate_succ]
    · have hlast (v : Word) (hv : EndsInSign v) :
          (v.reverse ++ List.replicate a positiveLetter).head? ≠ some Letter.zero := by
        induction hv with
        | last s => simp
        | @cons c v hv ih =>
          rw [List.reverse_cons]
          cases hv' : v.reverse with
          | nil =>
            have hv0 : v = [] := by simpa using hv'
            subst v
            cases hv
          | cons d vs => simpa [hv'] using ih
      exact hlast u huv.1
  rw [← h]
  simp only [joinBoundary, List.append_assoc, List.reverse_append, List.reverse_replicate]
  rw [← List.append_assoc (List.replicate b Letter.zero), List.append_assoc,
    peelLetter_replicate _ _ _ hleft, peelLetter_replicate _ _ _ hright]

theorem boundaryScore_join (a : ℕ) (u : Word) (b : ℕ) (hu : u = [] ∨ AdmissibleWord u) :
    boundaryScore (joinBoundary a u b) = a + b := by
  rw [boundaryScore_runs, boundaryRuns_of_join a u b hu]

theorem boundaryScore_singleton (a : Letter) (w t : Word) (ht : t ∈ shuffle [a] w) :
    boundaryScore t ≤ boundaryScore w + 1 := by
  have hl := leadingCopies_shuffle_singleton a positiveLetter w t ht
  have hr := leadingCopies_shuffle_singleton a Letter.zero w.reverse t.reverse
    ((shuffle_singleton_reverse a w).mem_iff.mp (List.mem_map.mpr ⟨t, ht, rfl⟩))
  by_cases ha : a = positiveLetter
  · subst a
    simp at hl hr
    unfold boundaryScore
    omega
  · simp [ha] at hl
    by_cases hz : a = Letter.zero <;> simp [hz] at hr <;> unfold boundaryScore <;> omega

/-- Inserting the positive letter has exactly one maximal-boundary word, with the
multiplicity given by its initial run. -/
theorem shuffle_positive_boundary (w : Word) :
    ∃ rest, shuffle [positiveLetter] w =
      List.replicate (leadingCopies positiveLetter w + 1) (positiveLetter :: w) ++ rest ∧
        ∀ t ∈ rest, boundaryScore t ≤ boundaryScore w := by
  obtain ⟨rest, he, hl⟩ := singleton_products_leading positiveLetter none (by simp) w
  change shuffle [positiveLetter] w = _ at he
  refine ⟨rest, he, fun t ht => ?_⟩
  have hm : t ∈ shuffle [positiveLetter] w := he ▸ List.mem_append_right _ ht
  have hr := leadingCopies_shuffle_singleton positiveLetter Letter.zero w.reverse t.reverse
    ((shuffle_singleton_reverse positiveLetter w).mem_iff.mp (List.mem_map.mpr ⟨t, hm, rfl⟩))
  exact Nat.add_le_add (hl _ ht) (by simpa using hr)

/-- Inserting the zero letter has the analogous maximal word at the right boundary. -/
theorem shuffle_zero_boundary (w : Word) :
    ∃ rest, (shuffle [Letter.zero] w).Perm
      (List.replicate (leadingCopies Letter.zero w.reverse + 1) (w ++ [Letter.zero]) ++ rest) ∧
        ∀ t ∈ rest, boundaryScore t ≤ boundaryScore w := by
  obtain ⟨revRest, he, hr⟩ := singleton_products_leading Letter.zero none (by simp) w.reverse
  change shuffle [Letter.zero] w.reverse = _ at he
  have hh := shuffle_singleton_reverse Letter.zero w
  have hh' := hh.map List.reverse
  rw [List.map_map] at hh'
  simp only [Function.comp_def, List.reverse_reverse, List.map_id'] at hh'
  refine ⟨revRest.map List.reverse, ?_, ?_⟩
  · rw [he, List.map_append, List.map_replicate, List.reverse_cons, List.reverse_reverse] at hh'
    exact hh'
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    have hm : v.reverse ∈ shuffle [Letter.zero] w := hh'.mem_iff.mpr (he ▸
      List.mem_map.mpr ⟨v, List.mem_append_right _ hv, rfl⟩)
    have hl := leadingCopies_shuffle_singleton Letter.zero positiveLetter w v.reverse hm
    simp [boundaryScore, Nat.add_le_add (by simpa using hl : leadingCopies positiveLetter v.reverse ≤
      leadingCopies positiveLetter w) (hr v hv)]

end Zlobin2
