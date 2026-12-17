module

public import OML.PolylogDepth.Fields

/-!
# Shuffle elimination for the prescribed first pole

The shuffle list in Corollary (perms) retains repeated words with their
multiplicities. We track the number of Y-letters preceding the marked
pole and then the length of the X-run just before it. This second
coordinate allows an arbitrary number of identical X-letters.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Shuffle
open scoped Classical

/-- All interleavings, including multiplicity. The first entry always
takes every letter of the left word before the right word. -/
def shuffles {α : Type*} : List α → List α → List (List α)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
    (shuffles u (b :: v)).map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·)
termination_by u v => u.length + v.length

theorem shuffles_head {α : Type*} (u v : List α) :
    shuffles u v = (u ++ v) :: (shuffles u v).tail := by
  induction u with
  | nil => simp [shuffles]
  | cons a u ih =>
    cases v with
    | nil => simp [shuffles]
    | cons b v =>
      rw [shuffles, ih]
      simp only [List.map_cons, List.cons_append, List.tail_cons]

theorem shuffles_tail {α : Type*} (a b : α) (u v : List α) :
    (shuffles (a :: u) (b :: v)).tail =
      (shuffles u (b :: v)).tail.map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·) := by
  rw [shuffles, shuffles_head u (b :: v)]
  simp only [List.map_cons, List.cons_append, List.tail_cons]

theorem perm_of_mem {α : Type*} {u v w : List α} (h : w ∈ shuffles u v) : w.Perm (u ++ v) := by
  induction u generalizing w v with
  | nil =>
    simp only [shuffles, List.mem_singleton] at h
    subst w
    simp
  | cons a u ih =>
    induction v generalizing w with
    | nil =>
      simp only [shuffles, List.mem_singleton] at h
      subst w
      simp
    | cons b v jh =>
      rw [shuffles, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact (ih hx).cons a
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact List.perm_cons_append_cons b (jh hx)

/-- Nonempty words satisfying this condition end in a nonzero letter. -/
def EndsY (u : Word) : Prop := u.getLast? ≠ some none

private theorem EndsY.tail {a : Option Pole} {u : Word} (h : EndsY (a :: u)) : EndsY u := by
  cases u with
  | nil => simp [EndsY]
  | cons b v =>
    unfold EndsY at h
    rwa [List.getLast?_cons_of_ne_nil (by simp)] at h

private theorem EndsY.cons {u : Word} (h : EndsY u) (hu : u ≠ []) (a : Option Pole) :
    EndsY (a :: u) := by
  rwa [EndsY, List.getLast?_cons_of_ne_nil hu]

private theorem EndsY.pos {a : Option Pole} {u : Word} (h : EndsY (a :: u)) :
    0 < depth (a :: u) := by
  induction u generalizing a with
  | nil =>
    cases a with
    | none => exact (h rfl).elim
    | some b => simp [depth]
  | cons b u ih =>
    exact (ih h.tail).trans_le (by rw [depth, depth, List.countP_cons (a := a)]; exact Nat.le_add_right ..)

theorem endsY_of_mem {u v w : Word} (hu : EndsY u) (hv : EndsY v) (h : w ∈ shuffles u v) :
    EndsY w := by
  induction u generalizing w v with
  | nil =>
    simp only [shuffles, List.mem_singleton] at h
    exact h.symm ▸ hv
  | cons a u ih =>
    induction v generalizing w with
    | nil =>
      simp only [shuffles, List.mem_singleton] at h
      exact h.symm ▸ hu
    | cons b v jh =>
      rw [shuffles, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        apply (ih hu.tail hv hx).cons _ a
        have := (perm_of_mem hx).length_eq
        rintro rfl
        simp at this
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        apply (jh hv.tail hx).cons _ b
        have := (perm_of_mem hx).length_eq
        rintro rfl
        simp at this

/-- Number of Y-letters preceding the first occurrence of p. -/
def before (p : Pole) : Word → ℕ
  | [] => 0
  | none :: u => before p u
  | some a :: u => if a = p then 0 else before p u + 1

/-- Number of consecutive X-letters immediately preceding that occurrence. -/
def run (p : Pole) : Word → ℕ
  | [] => 0
  | none :: u => if before p u = 0 then run p u + 1 else run p u
  | some a :: u => if a = p then 0 else run p u

def rank (p : Pole) (w : Word) : ℕ ×ₗ ℕ := toLex (before p w, run p w)

def marked (p : Pole) (h : ℕ) (v : Word) := List.replicate h none ++ some p :: v

theorem marked_ne_nil (p : Pole) (h : ℕ) (v : Word) : marked p h v ≠ [] := by
  simp [marked]

theorem marked_depth (p : Pole) (h : ℕ) (v : Word) : depth (marked p h v) = depth v + 1 := by
  simp [depth, marked, List.countP_replicate]

theorem marked_mem (p : Pole) (h : ℕ) (v : Word) : some p ∈ marked p h v := by
  simp [marked]

/-- Cut immediately after the previous nonzero letter, absorbing
the entire intervening run of X's into the second factor. -/
theorem split_marked {w : Word} {p : Pole} (hp : some p ∈ w) :
    ∃ (u : Word) (h : ℕ) (v : Word), w = u ++ marked p h v ∧ some p ∉ u ∧ EndsY u := by
  induction w with
  | nil => simp at hp
  | cons a w ih =>
    by_cases ha : some p = a
    · subst a
      exact ⟨[], 0, w, rfl, by simp, by simp [EndsY]⟩
    obtain ⟨u, h, v, rfl, hn, he⟩ := ih ((List.mem_cons.mp hp).resolve_left ha)
    by_cases hu : u = []
    · subst u
      cases a with
      | none =>
        refine ⟨[], h+1, v, ?_, by simp, by simp [EndsY]⟩
        simp [marked, List.replicate_succ]
      | some a =>
        exact ⟨[some a], h, v, rfl, by simpa using ha, by simp [EndsY]⟩
    exact ⟨a :: u, h, v, rfl, by simp [ha, hn], he.cons hu a⟩

theorem rank_marked (p : Pole) (h : ℕ) (v : Word) :
    before p (marked p h v) = 0 ∧ run p (marked p h v) = h := by
  induction h with
  | zero => simp [marked, before, run]
  | succ h ih =>
    rw [show marked p (h+1) v = none :: marked p h v by simp [marked, List.replicate_succ]]
    simp [before, run, ih]

theorem rank_split {p : Pole} {u : Word} (hu : EndsY u) (hn : some p ∉ u)
    (h : ℕ) (v : Word) :
    before p (u ++ marked p h v) = depth u ∧ run p (u ++ marked p h v) = h := by
  induction u with
  | nil => exact rank_marked p h v
  | cons a u ih =>
    obtain ⟨ha, hp⟩ := not_or.mp (mt List.mem_cons.mpr hn)
    obtain ⟨hb, hr⟩ := ih hu.tail hp
    cases a with
    | none =>
      have hd : depth u ≠ 0 := by
        simpa [depth] using hu.pos.ne'
      simp only [List.cons_append, before, run, hb, hr, ite_eq_right hd]
      simp [depth]
    | some a =>
      have hne : a ≠ p := fun e => ha (congrArg some e.symm)
      simp [before, run, hb, hr, hne, depth]

private theorem first_left_lt {a : Option Pole} {p : Pole} {u w : Word} {h : ℕ}
    (hu : EndsY (a :: u)) (hn : some p ≠ a)
    (hw : rank p w < toLex (depth u, h)) :
    rank p (a :: w) < toLex (depth (a :: u), h) := by
  simp only [rank, Prod.Lex.toLex_lt_toLex] at hw ⊢
  cases a with
  | none =>
    have hd : depth u ≠ 0 := by simpa [depth] using hu.pos.ne'
    have he : depth (none :: u) = depth u := by simp [depth]
    rw [he, before, run]
    rcases hw with hl | ⟨he, hl⟩
    · exact Or.inl hl
    · exact Or.inr ⟨he, by simpa [he, hd] using hl⟩
  | some a =>
    have hne : a ≠ p := fun e => hn (congrArg some e.symm)
    have he : depth (some a :: u) = depth u + 1 := by simp [depth]
    simpa [before, run, hne, he] using hw

private theorem first_X_lt {p : Pole} {k h : ℕ} {w : Word} (hk : 0 < k)
    (hw : rank p w ≤ toLex (k, h)) : rank p (none :: w) < toLex (k, h+1) := by
  have hw' : before p w < k ∨ before p w = k ∧ run p w ≤ h := by
    rcases hw.eq_or_lt with he | hl
    · have hval := congrArg ofLex he
      simp only [rank, ofLex_toLex, Prod.mk.injEq] at hval
      exact Or.inr ⟨hval.1, hval.2.le⟩
    · exact (Prod.Lex.toLex_lt_toLex.mp hl).imp_right fun hh => ⟨hh.1, hh.2.le⟩
  simp only [rank, Prod.Lex.toLex_lt_toLex, before, run]
  rcases hw' with hl | ⟨he, hl⟩
  · exact Or.inl hl
  · exact Or.inr ⟨he, by simpa [he, hk.ne'] using hl⟩

/-- After removing the leading concatenation, every remaining entry is
strictly smaller in the lexicographic induction, even when letters repeat. -/
theorem tail_lt {p : Pole} {u : Word} (hu : EndsY u) (hn : some p ∉ u)
    (h : ℕ) (v : Word) {w : Word} (hw : w ∈ (shuffles u (marked p h v)).tail) :
    rank p w < toLex (depth u, h) := by
  induction u generalizing w h with
  | nil => simp [shuffles] at hw
  | cons a u ih =>
    obtain ⟨ha, hp⟩ := not_or.mp (mt List.mem_cons.mpr hn)
    induction h generalizing w with
    | zero =>
      change w ∈ (shuffles (a :: u) (some p :: v)).tail at hw
      rw [shuffles_tail, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        exact first_left_lt hu ha (ih hu.tail hp 0 hx)
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
        apply Prod.Lex.toLex_lt_toLex.mpr
        exact Or.inl (by simpa [before] using hu.pos)
    | succ h jh =>
      have he : marked p (h+1) v = none :: marked p h v := by
        simp [marked, List.replicate_succ]
      rw [he, shuffles_tail, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        rw [← he] at hx
        exact first_left_lt hu ha (ih hu.tail hp (h+1) hx)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        apply first_X_lt hu.pos
        rw [shuffles_head, List.mem_cons] at hx
        rcases hx with rfl | hx
        · obtain ⟨hb, hr⟩ := rank_split hu hn h v
          rw [rank, hb, hr]
        · exact (jh hx).le

theorem leading_once {p : Pole} {u : Word} (hu : EndsY u) (hn : some p ∉ u)
    (h : ℕ) (v : Word) :
    (shuffles u (marked p h v)).count (u ++ marked p h v) = 1 := by
  have hnot : u ++ marked p h v ∉ (shuffles u (marked p h v)).tail := by
    intro hm
    have hlt := tail_lt hu hn h v hm
    obtain ⟨hb, hr⟩ := rank_split hu hn h v
    rw [rank, hb, hr] at hlt
    exact lt_irrefl _ hlt
  rw [shuffles_head, List.count_cons_self, List.count_eq_zero_of_not_mem hnot]

end PolylogDepth.Ratios.Shuffle
