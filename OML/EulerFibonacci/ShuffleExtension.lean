import OML.EulerFibonacci.Deletion
import OML.PolylogDepth.SpecializationShuffleBlock

/-! # Complete deletions and removal of terminal zero runs -/

namespace EulerFibonacci

open MovingLetter DeletionPoint

private theorem internalDeletions_replicate_X (n : ℕ) :
    internalDeletions (List.replicate n X) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ, internalDeletions, paired] at ih ⊢
                exact ih

/-- A pure zero run can only be shortened at the outer edge, at deletion point zero. -/
theorem squaredDeletions_replicate_X (c : DeletionPoint) (n : ℕ) :
    squaredDeletions c (List.replicate (n + 1) X) =
      if c = zero then [List.replicate n X] else [] := by
  have h := internalDeletions_replicate_X (n + 1)
  rw [List.replicate_succ] at h
  cases c <;> simp [squaredDeletions, List.replicate_succ, outerOrder, h]

/-- The complete deletion polynomial of a pure zero run has just its pure zero string. -/
theorem completeDeletions_replicate_X (cs : List DeletionPoint) (n : ℕ) :
    completeDeletions cs (List.replicate n X) =
      if cs = List.replicate n zero then 1 else 0 := by
  induction cs generalizing n with
  | nil => cases n <;> simp [completeDeletions, List.replicate_succ]
  | cons c cs ih =>
    cases n with
    | zero => simp [completeDeletions, squaredDeletions, internalDeletions]
    | succ n =>
      rw [completeDeletions, squaredDeletions_replicate_X]
      cases c <;> simp [List.replicate_succ, ih]

section RunRemoval

open List PolylogDepth.Ratios.Shuffle

variable {α V : Type*} [AddCommGroup V]

/-- Shuffling a singleton into a run of the same letter retains all
of the insertion multiplicities. -/
theorem shuffle_singleton_run (c : α) (n : ℕ) :
    shuffles [c] (List.replicate n c) =
      List.replicate (n + 1) (List.replicate (n + 1) c) := by
  induction n with
  | zero => simp [shuffles]
  | succ n ih =>
    rw [List.replicate_succ (n := n), shuffles, ih, shuffles, List.map_replicate]
    simp [List.replicate_succ]

private theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := by simp [shuffles]

private theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by
  cases u <;> simp [shuffles]

private theorem shuffles_cons_cons (x y : α) (u v : List α) :
    shuffles (x :: u) (y :: v) =
      (shuffles u (y :: v)).map (x :: ·) ++ (shuffles (x :: u) v).map (y :: ·) := by
  rw [shuffles]

/- The right-append recursion below follows PaperLib's
`List.shuffleWords_append_singleton_perm` in
`PaperLib/LinearAlgebra/TensorAlgebra/Shuffle.lean`, expressed for the shared
Depth shuffle list. -/
private lemma map_cons_append_singleton (x a : α) (L : List (List α)) :
    (L.map (· ++ [a])).map (x :: ·) = (L.map (x :: ·)).map (· ++ [a]) := by
  simp [List.map_map, Function.comp_def]

/-- Right-append permutation recursion for `shuffles`: `shuffles (u ++ [a]) (v ++ [b])` is
a permutation of `(shuffles u (v ++ [b])).map (· ++ [a])` concatenated with
`(shuffles (u ++ [a]) v).map (· ++ [b])`. -/
theorem shuffles_append_singleton_perm (u v : List α) (a b : α) :
    (shuffles (u ++ [a]) (v ++ [b])).Perm
      ((shuffles u (v ++ [b])).map (· ++ [a]) ++
        (shuffles (u ++ [a]) v).map (· ++ [b])) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [nil_append, shuffles_cons_cons, shuffles_nil_left, shuffles_nil_right,
        map_cons, map_nil]
      exact perm_append_comm
    | cons y v ihv =>
      simp only [nil_append]
      rw [cons_append, shuffles_cons_cons, shuffles_nil_left, map_singleton,
        shuffles_cons_cons a y [] v, shuffles_nil_left, map_singleton, map_append]
      have ih_map := ihv.map (y :: ·)
      simp only [nil_append, shuffles_nil_left, map_append, map_singleton,
        map_cons_append_singleton] at ih_map
      refine (Perm.append_left _ ih_map).trans ?_
      simp only [cons_append]
      exact Perm.swap _ _ _
  | cons x u ihu =>
    induction v with
    | nil =>
      simp only [nil_append]
      rw [cons_append, shuffles_cons_cons, shuffles_nil_right, map_singleton,
        shuffles_cons_cons x b u [], shuffles_nil_right, map_singleton, map_append]
      have ih_map := (ihu []).map (x :: ·)
      simp only [nil_append, shuffles_nil_right, map_append, map_singleton,
        map_cons_append_singleton] at ih_map
      refine (Perm.append_right _ ih_map).trans ?_
      simp only [map_singleton, cons_append, append_assoc]
      exact Perm.append_left _ (Perm.swap _ _ _)
    | cons y v ihv =>
      simp only [cons_append]
      rw [shuffles_cons_cons]
      have ih₁ := (ihu (y :: v)).map (x :: ·)
      have ih₂ := ihv.map (y :: ·)
      simp only [cons_append, map_append, map_cons_append_singleton] at ih₁ ih₂
      refine (ih₁.append ih₂).trans ?_
      rw [shuffles_cons_cons x y u (v ++ [b]), shuffles_cons_cons x y (u ++ [a]) v,
        map_append, map_append]
      simp only [append_assoc]
      refine Perm.append_left _ ?_
      rw [← append_assoc, ← append_assoc]
      exact perm_append_comm.append_right _


/-- Evaluate a word functional on a shuffle, retaining multiplicity. -/
def shuffleSum (F : List α → V) (u v : List α) : V := ((shuffles u v).map F).sum

theorem shuffleSum_reverse (F : List α → V) (u v : List α) :
    shuffleSum (fun w => F w.reverse) u v = shuffleSum F u.reverse v.reverse := by
  induction u using List.reverseRecOn generalizing v F with
  | nil => simp [shuffleSum, shuffles]
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn generalizing F with
    | nil => simp [shuffleSum, shuffles_nil_right]
    | append_singleton v b ihv =>
      unfold shuffleSum
      rw [((shuffles_append_singleton_perm u v a b).map
        (fun w => F w.reverse)).sum_eq]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
        List.reverse_append, List.reverse_singleton, List.singleton_append, shuffles_cons_cons]
      rw [← shuffleSum, ← shuffleSum, ihu (fun z => F (a :: z)), ihv (fun z => F (b :: z))]
      simp [shuffleSum]

theorem split_initial_run {x : α} {w : List α} (hw : ∃ a ∈ w, a ≠ x) :
    ∃ p a q, (∀ b ∈ p, b = x) ∧ a ≠ x ∧ w = p ++ a :: q := by
  classical
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    by_cases h : a = x
    · obtain ⟨b, hb, hbx⟩ := hw
      obtain ⟨p, c, q, hp, hc, rfl⟩ :=
        ih ⟨b, (List.mem_cons.mp hb).resolve_left (fun e => hbx (e.trans h)), hbx⟩
      exact ⟨a :: p, c, q, fun d hd => (List.mem_cons.mp hd).elim (·.trans h) (hp d), hc, rfl⟩
    · exact ⟨[], a, w, by simp, h, rfl⟩

private theorem eq_of_initial_run_shuffles (x : α) (F G : List α → V)
    (hbase : ∀ a q, a ≠ x → F (a :: q) = G (a :: q))
    (hF : ∀ p q, p ≠ [] → (∀ b ∈ p, b = x) → shuffleSum F p q = 0)
    (hG : ∀ p q, p ≠ [] → (∀ b ∈ p, b = x) → shuffleSum G p q = 0)
    {w : List α} (hw : ∃ a ∈ w, a ≠ x) :
    F w = G w := by
  obtain ⟨p, a, q, hp, ha, rfl⟩ := split_initial_run hw
  clear hw
  induction p using WellFounded.induction (measure (List.length (α := α))).wf generalizing q with
  | h p ih =>
    by_cases he : p = []
    · subst p
      exact hbase a q ha
    have hf := hF p (a :: q) he hp
    have hg := hG p (a :: q) he hp
    have ht : (shuffles p (a :: q)).tail.map F = (shuffles p (a :: q)).tail.map G := by
      apply List.map_congr_left
      intro z hz
      obtain ⟨r, s, hr, hlen, rfl⟩ :=
        PolylogDepth.Specialization.ShuffleBlock.shorter hz
      exact ih r hlen s (fun b hb => hp b (hr.subset hb))
    unfold shuffleSum at hf hg
    rw [shuffles_head, List.map_cons, List.sum_cons, ht] at hf
    rw [shuffles_head, List.map_cons, List.sum_cons] at hg
    exact add_right_cancel (hf.trans hg.symm)

/-- Agreement on words with nonzero terminal letter, and on pure zero words,
extends to all words when both functionals kill shuffles with a nonempty
pure zero run. The elimination uses only shuffles with coefficient one on
the word with the longest terminal run. -/
theorem eq_of_terminal_run_shuffles (x : α) (F G : List α → V)
    (hbase : ∀ p a, a ≠ x → F (p ++ [a]) = G (p ++ [a]))
    (hpure : ∀ w, (∀ a ∈ w, a = x) → F w = G w)
    (hF : ∀ p q, p ≠ [] → (∀ b ∈ p, b = x) → shuffleSum F p q = 0)
    (hG : ∀ p q, p ≠ [] → (∀ b ∈ p, b = x) → shuffleSum G p q = 0)
    (w : List α) : F w = G w := by
  classical
  by_cases hw : ∀ a ∈ w, a = x
  · exact hpure w hw
  have hex : ∃ a ∈ w.reverse, a ≠ x := by simpa using not_forall.mp hw
  have h := eq_of_initial_run_shuffles x (fun p => F p.reverse) (fun p => G p.reverse)
    (fun a q ha => by simpa using hbase q.reverse a ha)
    (fun p q hp hx => by
      rw [shuffleSum_reverse]
      exact hF p.reverse q.reverse (by simpa using hp) (by simpa using hx))
    (fun p q hp hx => by
      rw [shuffleSum_reverse]
      exact hG p.reverse q.reverse (by simpa using hp) (by simpa using hx)) hex
  simpa using h

end RunRemoval

end EulerFibonacci
