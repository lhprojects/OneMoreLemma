module

public import OML.PolylogDepth.AbsoluteDiagonal
public import OML.PolylogDepth.ActionWords

/-!
# Group-like series of regularized paths

The path series is extended by zero on words containing a puncture
outside the marked set. Thus the group-like identity holds on the full
alphabet used for the series action in Section 3.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Ratios.Shuffle
open scoped Classical

theorem action_shuffles (u v : Word) : Action.shuffles u v = shuffles u v := by
  induction u generalizing v with
  | nil => simp [Action.shuffles, shuffles]
  | cons a u ih =>
    induction v with
    | nil => simp [Action.shuffles, shuffles]
    | cons b v jh => rw [Action.shuffles, shuffles, ih, jh]

theorem coefficient_zero {p : PathData} {w : Word} (h : ¬p.allows w) :
    coefficient p w = 0 := by
  simp [coefficient, h]

theorem empty_coefficient (p : PathData) : coefficient p [] = 1 :=
  (has_coefficient (show p.allows [] from fun _ h => by simp at h)).unique
    (PolylogDepth.coefficient_nil p)

private theorem list_zero {l : List Word} {f : Word → ℂ} (h : ∀ w ∈ l, f w = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h _ List.mem_cons_self, zero_add]
    exact ih fun _ hw => h _ (List.mem_cons_of_mem _ hw)

theorem group_like (p : PathData) : Action.GroupLike (coefficient p) := by
  refine ⟨empty_coefficient p, ?_⟩
  intro u v
  rw [action_shuffles]
  by_cases hp : p.allows (u ++ v)
  · exact (shuffle_coefficient hp).symm
  have hh : ∀ w ∈ shuffles u v, coefficient p w = 0 :=
    fun _ hw => coefficient_zero (fun ha => hp (allows_perm ha (perm_of_mem hw).symm))
  rw [list_zero hh]
  by_cases hu : p.allows u
  · have hv : ¬p.allows v := by
      intro hv
      exact hp (fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a))
    rw [coefficient_zero hv, mul_zero]
  rw [coefficient_zero hu, zero_mul]

theorem right_X_factor {f g : Action.Series} (hg : g [] = 1)
    (hx : ∀ w : Word, depth w ≠ 0 → g w = 0)
    {w : Word} (he : EndsY w) : Action.concat f g w = f w := by
  unfold Action.concat
  rw [Finset.sum_eq_single_of_mem w.length (by simp)]
  · simp [hg]
  intro i hi hne
  have hl := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
  have hh := endsY_of_suffix (u := w.take i) (v := w.drop i) (by rwa [List.take_append_drop])
  have hd : depth (w.drop i) ≠ 0 := by
    intro hz
    have hu := Logarithms.pure_word hz
    rw [List.length_drop] at hu
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show w.length - i ≠ 0 by omega)
    rw [hn, List.replicate_succ'] at hu
    exact hh (List.getLast?_eq_some_iff.mpr ⟨_, hu⟩)
  rw [hx _ hd, mul_zero]

end PolylogDepth.Absolute
