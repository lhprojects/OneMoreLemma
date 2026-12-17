module

public import OML.PolylogDepth.AbsolutePrefixes

/-!
# Appendix B, Steps 1 and 4. Initial and terminal runs

In each elimination the product of two proper factors is in the
smaller-weight algebra. The terminal run calculation keeps all copies of
the original word and divides by their exact multiplicity.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Ratios.Shuffle

theorem endsY_of_suffix {u v : Word} (h : EndsY (u ++ v)) : EndsY v := by
  intro he
  apply h
  rw [List.getLast?_append, he]
  rfl

theorem endsY_of_cons {a : Option Pole} {u : Word} (h : EndsY (a :: u)) : EndsY u :=
  endsY_of_suffix (u := [a]) h

theorem endsY_append {u v : Word} (h : EndsY v) (hv : v ≠ []) : EndsY (u ++ v) := by
  rw [EndsY, List.getLast?_append]
  cases he : v.getLast? with
  | none => exact (hv (List.getLast?_eq_none_iff.mp he)).elim
  | some a => exact fun hx => h (he.trans hx)

theorem no_X_iff {w : Word} : none ∉ w ↔ depth w = w.length := by
  rw [depth, List.countP_eq_length]
  constructor
  · intro hn a ha
    cases a with
    | none => exact (hn ha).elim
    | some a => rfl
  · exact fun h hn => Bool.false_ne_true (h none hn)

theorem endsY_of_no_X {w : Word} (h : none ∉ w) : EndsY w := by
  intro he
  obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp he
  simp at h

theorem split_first_X {w : Word} (hx : none ∈ w) :
    ∃ u v, w = u ++ none :: v ∧ none ∉ u := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    cases a with
    | none => exact ⟨[], w, rfl, by simp⟩
    | some b =>
      obtain ⟨u, v, rfl, hn⟩ := ih (by simpa using hx)
      exact ⟨some b :: u, v, rfl, by simp [hn]⟩

/-- Step 4 shortens the initial nonzero run, preserving the final nonzero
letter and the multiset of poles. -/
theorem initial_reduction_submodule {P : Word → ℂ} {S : Submodule ℚ ℂ} {w : Word}
    (hx : none ∈ w) (he : EndsY w)
    (hs : ∀ u v, (u ++ v).Perm w → u ≠ [] → v ≠ [] → ((shuffles u v).map P).sum ∈ S)
    (hb : ∀ t, (none :: t).Perm w → EndsY (none :: t) → P (none :: t) ∈ S) :
    P w ∈ S := by
  suffices hh : ∀ n : ℕ, ∀ u v : Word, u.length = n → none ∉ u →
      (u ++ none :: v).Perm w → EndsY (u ++ none :: v) → P (u ++ none :: v) ∈ S by
    obtain ⟨u, v, h, hn⟩ := split_first_X hx
    exact h.symm ▸ hh u.length u v rfl hn (h ▸ List.Perm.refl w) (h ▸ he)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hn hu hp hy
    by_cases h : u = []
    · subst u
      exact hb v hp hy
    apply extract_first_submodule (hs u (none :: v) hp h (by simp))
    intro t ht
    have hm := List.mem_of_mem_tail ht
    have htp := (perm_of_mem hm).trans hp
    have hty := endsY_of_mem (endsY_of_no_X hu) (endsY_of_suffix hy) hm
    obtain ⟨p, a, q, b, r, s, rfl, hbr, rfl, _⟩ := first_right ht
    obtain ⟨rfl, rfl⟩ := List.cons.inj hbr
    have hlt : p.length < n := by simp at hn; omega
    exact ih p.length hlt p s rfl (fun h => hu (List.mem_append_left _ h)) htp hty

theorem initial_reduction {P : Word → ℂ} {S : Subalgebra L ℂ} {w : Word}
    (hx : none ∈ w) (he : EndsY w)
    (hs : ∀ u v, (u ++ v).Perm w → u ≠ [] → v ≠ [] → ((shuffles u v).map P).sum ∈ S)
    (hb : ∀ t, (none :: t).Perm w → EndsY (none :: t) → P (none :: t) ∈ S) :
    P w ∈ S :=
  initial_reduction_submodule (S := S.toSubmodule.restrictScalars ℚ) hx he hs hb

theorem split_terminal (w : Word) :
    ∃ (u : Word) (h : ℕ), w = u ++ List.replicate h none ∧ EndsY u := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, by simp [EndsY]⟩
  | append_singleton w a ih =>
    cases a with
    | none =>
      obtain ⟨u, h, rfl, he⟩ := ih
      exact ⟨u, h+1, by simp [List.replicate_succ'], he⟩
    | some a => exact ⟨w ++ [some a], 0, by simp, by simp [EndsY]⟩

private theorem shuffle_pure (h : ℕ) :
    shuffles [none] (List.replicate h (none : Option Pole)) =
      List.replicate (h+1) (List.replicate (h+1) none) := by
  induction h with
  | zero => simp [shuffles]
  | succ h ih =>
    conv_lhs => rw [List.replicate_succ, shuffles, shuffles, ih]
    rw [List.replicate_succ (n := h+1)]
    simp [List.replicate_succ]

/-- Every shuffle outside the terminal run retains exactly h trailing X's. -/
theorem terminal_multiplicity (u : Word) (he : EndsY u) (h : ℕ) :
    ∃ l : List Word, shuffles [none] (u ++ List.replicate h none) =
      l ++ List.replicate (h+1) (u ++ List.replicate (h+1) none) ∧
      ∀ x ∈ l, ∃ v : Word, v ≠ [] ∧ EndsY v ∧ x = v ++ List.replicate h none := by
  induction u with
  | nil => exact ⟨[], by simpa using shuffle_pure h, by simp⟩
  | cons a u ih =>
    obtain ⟨l, hl, hh⟩ := ih (endsY_of_cons he)
    refine ⟨(none :: a :: (u ++ List.replicate h none)) :: l.map (a :: ·), ?_, ?_⟩
    · simp only [List.cons_append, shuffles, hl, List.map_append, List.map_replicate,
        List.map_cons, List.map_nil, List.nil_append]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨none :: a :: u, by simp, endsY_append (u := [none]) he (by simp), rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, he, rfl⟩ := hh _ hy
    exact ⟨a :: v, by simp, endsY_append (u := [a]) he hv, rfl⟩

theorem nat_mul_mem_iff {S : Subalgebra L ℂ} {n : ℕ} (h : 0 < n) (z : ℂ) :
    (n : ℂ) * z ∈ S ↔ z ∈ S := by
  constructor
  · intro hm
    have hi : (n : ℂ)⁻¹ ∈ S := S.algebraMap_mem ⟨_, L.inv_mem (L.natCast_mem n)⟩
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr h.ne' : (n : ℂ) ≠ 0) z]
    exact S.mul_mem hi hm
  · exact S.mul_mem (S.natCast_mem _)

/-- Step 1 eliminates a terminal run by shuffling a single X into the
word with the last letter removed. -/
theorem terminal_reduction_submodule {P : Word → ℂ} {S : Submodule ℚ ℂ} {w : Word}
    (hd : 0 < depth w)
    (hs : ∀ u v, (u ++ v).Perm w → u ≠ [] → v ≠ [] → ((shuffles u v).map P).sum ∈ S)
    (hb : ∀ t, t.Perm w → EndsY t → P t ∈ S) : P w ∈ S := by
  suffices hh : ∀ (h : ℕ) (u : Word), EndsY u → (u ++ List.replicate h none).Perm w →
      P (u ++ List.replicate h none) ∈ S by
    obtain ⟨u, h, hwu, he⟩ := split_terminal w
    have hp : (u ++ List.replicate h none).Perm w := hwu.symm ▸ List.Perm.refl _
    rw [hwu]
    exact hh h u he hp
  intro h
  induction h with
  | zero =>
    intro u he hp
    exact hb _ hp (by simpa using he)
  | succ h ih =>
    intro u he hp
    have hu : u ≠ [] := by
      intro hn
      rw [depth, ← hp.countP_eq Option.isSome] at hd
      simp [hn, List.countP_replicate] at hd
    have hp' : ([none] ++ (u ++ List.replicate h none)).Perm w := by
      rw [List.replicate_succ] at hp
      exact (List.perm_cons_append_cons (l₁ := u) (l₂ := List.replicate h none) none (.refl _)).trans hp
    have hsum := hs _ _ hp' (by simp) (by simp [hu])
    obtain ⟨l, hl, hh⟩ := terminal_multiplicity u he h
    have hmem : (l.map P).sum ∈ S := by
      refine list_sum_mem ?_
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have hm : x ∈ shuffles [none] (u ++ List.replicate h none) := by
        rw [hl]; exact List.mem_append_left _ hx
      obtain ⟨v, _, hv, rfl⟩ := hh _ hx
      exact ih v hv ((perm_of_mem hm).trans hp')
    rw [hl, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, nsmul_eq_mul] at hsum
    have hmul := S.sub_mem hsum hmem
    rw [add_sub_cancel_left] at hmul
    have hcancel := S.smul_mem ((h+1 : ℚ)⁻¹) hmul
    have hne : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
    simpa [Rat.smul_def, ← mul_assoc, hne] using hcancel

theorem terminal_reduction {P : Word → ℂ} {S : Subalgebra L ℂ} {w : Word}
    (hd : 0 < depth w)
    (hs : ∀ u v, (u ++ v).Perm w → u ≠ [] → v ≠ [] → ((shuffles u v).map P).sum ∈ S)
    (hb : ∀ t, t.Perm w → EndsY t → P t ∈ S) : P w ∈ S :=
  terminal_reduction_submodule (S := S.toSubmodule.restrictScalars ℚ) hd hs hb

end PolylogDepth.Absolute
