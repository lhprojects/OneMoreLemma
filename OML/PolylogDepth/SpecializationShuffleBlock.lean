module

public import OML.PolylogDepth.RatiosShuffle

/-!
# Removing the initial collision in specialization

In [Lemma `spec`](../../PolylogDepth/paper/multiple-polylogarithms-depth-and-weight.tex)
the new final endpoint avoids every residue, so every permutation has an
admissible last letter. The initial endpoint may collide with a proper
prefix. We compare the two shuffle sums as lists, retaining multiplicities
even when several letters acquire the same residue.
-/

@[expose] public section
namespace PolylogDepth.Specialization.ShuffleBlock

open Ratios.Shuffle

variable {α β V : Type*}

/-- Specializing a shuffle term by term gives the entire shuffle of the
residues, with no injectivity assumption. -/
theorem map_shuffles (ρ : α → β) (u v : List α) :
    (shuffles u v).map (List.map ρ) = shuffles (u.map ρ) (v.map ρ) := by
  induction u generalizing v with
  | nil => simp [shuffles]
  | cons a u ih =>
    induction v with
    | nil => simp [shuffles]
    | cons b v jh =>
      rw [shuffles, List.map_cons, List.map_cons, shuffles, List.map_append]
      rw [← List.map_cons, ← ih, ← List.map_cons, ← jh]
      simp only [List.map_map, Function.comp_def, List.map_cons]

/-- After removing the leading concatenation, the first letter of
the right word appears after a strictly shorter prefix of the left word. -/
theorem shorter {u v w : List α} {x : α}
    (hw : w ∈ (shuffles u (x :: v)).tail) :
    ∃ p q, p <+: u ∧ p.length < u.length ∧ w = p ++ x :: q := by
  induction u generalizing w with
  | nil => simp [shuffles] at hw
  | cons a u ih =>
    rw [shuffles_tail, List.mem_append] at hw
    rcases hw with hw | hw
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      obtain ⟨p, q, ⟨r, hr⟩, hp, rfl⟩ := ih hz
      exact ⟨a :: p, q, ⟨r, by simp [hr]⟩, Nat.succ_lt_succ hp, rfl⟩
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      exact ⟨[], z, List.nil_prefix, by simp, rfl⟩

/-- If the left block consists of collisions and the right word starts
with a noncolliding letter, the leading concatenation occurs exactly once
by `shuffles_head`. -/
theorem concat_not_mem_tail (P : α → Prop) {u v : List α} {x : α}
    (hu : ∀ a ∈ u, ¬ P a) (hx : P x) :
    u ++ x :: v ∉ (shuffles u (x :: v)).tail := by
  intro hw
  obtain ⟨p, q, ⟨r, rfl⟩, hlen, heq⟩ := shorter hw
  rw [List.append_assoc] at heq
  have hr := List.append_cancel_left heq
  cases r with
  | nil => simp at hlen
  | cons y r =>
    have hy : y = x := (List.cons.inj hr).1
    exact hu y (by simp) (hy.symm ▸ hx)

private theorem split_first (P : α → Prop) {w : List α} (hw : ∃ x ∈ w, P x) :
    ∃ u x v, (∀ a ∈ u, ¬ P a) ∧ P x ∧ w = u ++ x :: v := by
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    by_cases h : P a
    · exact ⟨[], a, w, by simp, h, rfl⟩
    obtain ⟨x, hx, hp⟩ := hw
    have hx' := (List.mem_cons.mp hx).resolve_left (fun e => h (e ▸ hp))
    obtain ⟨u, y, v, hu, hy, rfl⟩ := ih ⟨x, hx', hp⟩
    exact ⟨a :: u, y, v, by simpa [h] using hu, hy, rfl⟩

variable [AddCommGroup V]

/-- Only shuffle relations at the original multiset of letters are used. -/
def KillsShuffles (F : List α → V) (w : List α) : Prop :=
  ∀ u v : List α, u ≠ [] → v ≠ [] → (u ++ v).Perm w → ((shuffles u v).map F).sum = 0

/-- Agreement on words starting with a letter satisfying P suffices for
all words having such a letter. -/
theorem eq_of_shuffles (P : α → Prop) (F G : List α → V) (w : List α)
    (hproper : ∃ x ∈ w, P x) (hF : KillsShuffles F w) (hG : KillsShuffles G w)
    (hbase : ∀ x v, (x :: v).Perm w → P x → F (x :: v) = G (x :: v)) :
    F w = G w := by
  obtain ⟨u, x, v, hu, hx, hw⟩ := split_first P hproper
  suffices claim : ∀ p q : List α, (∀ a ∈ p, ¬ P a) → (p ++ x :: q).Perm w →
      F (p ++ x :: q) = G (p ++ x :: q) by
    exact hw.symm ▸ claim u v hu (by rw [hw])
  intro p
  induction p using WellFounded.induction (measure (List.length (α := α))).wf with
  | h p ih =>
    intro q hp hperm
    by_cases hempty : p = []
    · subst p
      exact hbase x q hperm hx
    have hf := hF p (x :: q) hempty (by simp) hperm
    have hg := hG p (x :: q) hempty (by simp) hperm
    have ht : (shuffles p (x :: q)).tail.map F = (shuffles p (x :: q)).tail.map G := by
      apply List.map_congr_left
      intro z hz
      have hzw := (perm_of_mem (List.mem_of_mem_tail hz)).trans hperm
      obtain ⟨r, s, hr, hlen, rfl⟩ := shorter hz
      exact ih r hlen s (fun a ha => hp a (hr.subset ha)) hzw
    rw [shuffles_head, List.map_cons, List.sum_cons, ht] at hf
    rw [shuffles_head, List.map_cons, List.sum_cons] at hg
    exact add_right_cancel (hf.trans hg.symm)

/-- The specialized evaluation F and the evaluation G at the residues
agree even on terms requiring regularization at the initial endpoint. -/
theorem specialize (ρ : α → β) (a b : β) (F : List α → V) (G : List β → V) (w : List α)
    (hproper : ∃ x ∈ w, ρ x ≠ a) (hfresh : ∀ x ∈ w, ρ x ≠ b)
    (hF : KillsShuffles F w) (hG : KillsShuffles G (w.map ρ))
    (hbase : ∀ x v, (x :: v).Perm w → ρ x ≠ a →
      (∀ y ∈ (x :: v).getLast?, ρ y ≠ b) → F (x :: v) = G ((x :: v).map ρ)) :
    F w = G (w.map ρ) := by
  apply eq_of_shuffles (fun x => ρ x ≠ a) F (G ∘ List.map ρ) w hproper hF
  · intro u v hu hv hp
    rw [← List.map_map, map_shuffles]
    apply hG _ _ (by simpa using hu) (by simpa using hv)
    simpa only [List.map_append] using hp.map ρ
  · intro x v hp hx
    exact hbase x v hp hx fun y hy => hfresh y (hp.subset (List.mem_of_mem_getLast? hy))

end PolylogDepth.Specialization.ShuffleBlock
