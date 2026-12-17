module

public import OML.PolylogDepth.ActionSeries
public import OML.PolylogDepth.ActionShift

/-!
# Primitive directions and their effect on depth

The shuffle list records multiplicities. Differentiating the group-like
identity at the unit yields primitivity. In one letter the shuffle
coefficient is a positive integer, which excludes all pure X terms in
degree at least two. The two operators in (lie) then have the shifts
in (depth), including on a direct sum of finite path modules.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Action
open scoped Classical

/-- All order-preserving interleavings. Equal outputs remain repeated. -/
def shuffles : Word → Word → List Word
  | [], v => [v]
  | c :: u, [] => [c :: u]
  | c :: u, e :: v =>
    (shuffles u (e :: v)).map (c :: ·) ++ (shuffles (c :: u) v).map (e :: ·)
termination_by u v => u.length + v.length

def GroupLike (f : Series) : Prop :=
  f [] = 1 ∧ ∀ u v, ((shuffles u v).map f).sum = f u * f v

def Primitive (b : Series) : Prop :=
  b [] = 0 ∧ ∀ u v : Word, u ≠ [] → v ≠ [] → ((shuffles u v).map b).sum = 0

private theorem list_velocity {g : ℂ → Series} {b : Series} (h : HasVelocity g b)
    (l : List Word) :
    HasDerivAt (fun t => (l.map (g t)).sum) (l.map b).sum 0 := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons w l ih => simpa only [List.map_cons, List.sum_cons] using (h w).fun_add ih

theorem HasVelocity.primitive {g : ℂ → Series} {b : Series} (h : HasVelocity g b)
    (h0 : g 0 = basis []) (hg : ∀ t, GroupLike (g t)) : Primitive b := by
  constructor
  · have hb := h []
    rw [show (fun t => g t []) = fun _ => 1 from funext fun t => (hg t).1] at hb
    exact hb.unique (hasDerivAt_const _ _)
  · intro u v hu hv
    have hs := list_velocity h (shuffles u v)
    rw [show (fun t => ((shuffles u v).map (g t)).sum) = fun t => g t u * g t v from
      funext fun t => (hg t).2 u v] at hs
    simpa [h0, basis, hu, hv] using hs.unique ((h u).fun_mul (h v))

theorem shuffles_one (c : Option Pole) (p : ℕ) :
    shuffles [c] (List.replicate p c) =
      List.replicate (p+1) (List.replicate (p+1) c) := by
  induction p with
  | zero => simp [shuffles]
  | succ p ih =>
    rw [List.replicate_succ (n := p), shuffles, ih, shuffles, List.map_replicate]
    simp [List.replicate_succ]

/-- After projecting to a single letter, a primitive has no components of
length at least two. The coefficient p+1 is the binomial coefficient for
the split 1+p. -/
theorem Primitive.single_letter {b : Series} (hb : Primitive b) (c : Option Pole)
    (p : ℕ) (hp : 2 ≤ p) : b (List.replicate p c) = 0 := by
  cases p with
  | zero => omega
  | succ p =>
    have hh := hb.2 [c] (List.replicate p c) (by simp) (by
      rw [Ne, List.replicate_eq_nil_iff]; omega)
    rw [shuffles_one, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Nat.succ_ne_zero p)

theorem pure_X {w : Word} (h : depth w = 0) : w = List.replicate w.length none := by
  apply List.eq_replicate_length.mpr
  intro c hc
  have hn := List.countP_eq_zero.mp h c hc
  cases c <;> simp_all

def gain (n : ℕ) := if 2 ≤ n then 1 else 0

def Supported (n r : ℕ) (f : Series) : Prop :=
  ∀ w, f w ≠ 0 → w.length = n ∧ r ≤ depth w

theorem Primitive.support {b : Series} (hb : Primitive b) {n : ℕ}
    (hn : ∀ w, b w ≠ 0 → w.length = n) : Supported n (gain n) b := by
  intro w hw
  refine ⟨hn _ hw, ?_⟩
  unfold gain
  split
  · rename_i h
    by_contra ht
    have he := hb.single_letter none w.length (by rwa [hn _ hw])
    exact hw ((congrArg b (pure_X (by omega : depth w = 0))).trans he)
  · exact Nat.zero_le _

namespace Supported
variable {n m r s : ℕ} {f g : Series}

theorem zero : Supported n r 0 := fun _ h => (h rfl).elim

theorem basis (u : Word) : Supported u.length (depth u) (Action.basis u) := by
  intro w hw
  by_cases he : w = u
  · subst w; exact ⟨rfl, le_rfl⟩
  · exact (hw (by simp [Action.basis, he])).elim

theorem add (hf : Supported n r f) (hg : Supported n r g) : Supported n r (f + g) := by
  intro w h
  by_cases he : f w = 0
  · exact hg w (by simpa [he] using h)
  · exact hf w he

theorem sub (hf : Supported n r f) (hg : Supported n r g) : Supported n r (f - g) := by
  intro w h
  by_cases he : f w = 0
  · exact hg w (by simpa [he] using h)
  · exact hf w he

theorem concat (hf : Supported n r f) (hg : Supported m s g) :
    Supported (n + m) (r + s) (Action.concat f g) := by
  intro w h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hu, hr⟩ := hf _ (left_ne_zero_of_mul hi)
  obtain ⟨hv, hs⟩ := hg _ (right_ne_zero_of_mul hi)
  rw [← List.take_append_drop i w, List.length_append, hu, hv]
  exact ⟨rfl, by simpa only [depth, List.countP_append] using Nat.add_le_add hr hs⟩

theorem reindex (hf : Supported n r f) (hn : n = m) (hr : r = s) : Supported m s f := by
  subst m; subst s; exact hf

variable {b : Paths}

theorem deltaLetter (hb : ∀ a, Supported n r (b a)) (c : Option Pole) :
    Supported (1+n) (depth [c]+r) (Action.deltaLetter b c) := by
  cases c with
  | none => exact zero
  | some a =>
    have hl := basis [some a]
    exact (hl.concat (hb (some a))).sub
      (((hb (some a)).concat hl).reindex (Nat.add_comm ..) (Nat.add_comm ..))

theorem delta (hb : ∀ a, Supported n r (b a)) (u : Word) :
    Supported (u.length+n) (depth u+r) (Action.delta b u) := by
  induction u with
  | nil => exact zero
  | cons c u ih =>
    have hu : depth (c :: u) = depth [c] + depth u :=
      List.countP_append (l₁ := [c]) (l₂ := u) (p := Option.isSome)
    rw [Action.delta, hu, List.length_cons]
    apply add
    · exact ((deltaLetter hb c).concat (basis u)).reindex (by omega) (by omega)
    · exact ((basis [c]).concat ih).reindex (by simp; omega) (by omega)

theorem lie (hb : ∀ a, Supported n r (b a)) (u : Word) :
    Supported (u.length+n) (depth u+r) (lieAction b u) :=
  (((hb none).concat (basis u)).reindex (Nat.add_comm ..) (Nat.add_comm ..)).add (delta hb u)

end Supported

/-- Coordinates from different path modules do not mix. Labelling by any
finite subset of coordinates allows a different length cutoff at each path. -/
def wordOperator {α β : Type} (path : β → α) (word : β → Word) (b : α → Paths) :
    Matrix β β ℂ :=
  Matrix.of fun i j => if path i = path j then lieAction (b (path i)) (word j) (word i) else 0

theorem word_shift {α β : Type} {n : ℕ} {b : α → Paths}
    (path : β → α) (word : β → Word) (hp : ∀ p c, Primitive (b p c))
    (hn : ∀ p c w, b p c w ≠ 0 → w.length = n) :
    Homogeneous (fun i => (word i).length) (wordOperator path word b) n ∧
    Raises (fun i => depth (word i)) (wordOperator path word b) (gain n) := by
  have h (i j : β) (he : wordOperator path word b i j ≠ 0) :
      (word i).length = (word j).length + n ∧ depth (word j) + gain n ≤ depth (word i) := by
    by_cases hpath : path i = path j
    · exact Supported.lie (b := b (path i)) (fun c => (hp _ c).support (hn _ c))
        (word j) (word i) (by simpa [wordOperator, hpath] using he)
    · exact (he (by simp [wordOperator, hpath])).elim
  exact ⟨fun i j he => (h i j he).1.symm, fun i j he => (h i j he).2⟩

/-- Formula (depth) follows from group-likeness and homogeneity of the
canonical path velocities, without a separate depth hypothesis. -/
theorem shift_of_groupLike {α β : Type} {n : ℕ} {b : α → Paths}
    {g : α → ℂ → Paths} {h : α → ℂ → Inverses} (path : β → α) (word : β → Word)
    (hv : ∀ p, PathVelocity (g p) (h p) (b p)) (hg : ∀ p t c, GroupLike (g p t c))
    (hn : ∀ p c w, b p c w ≠ 0 → w.length = n) :
    Homogeneous (fun i => (word i).length) (wordOperator path word b) n ∧
    Raises (fun i => depth (word i)) (wordOperator path word b) (gain n) :=
  word_shift path word (fun p c =>
    ((hv p).velocity c).primitive ((hv p).start c) (fun t => hg p t c)) hn

end PolylogDepth.Action
