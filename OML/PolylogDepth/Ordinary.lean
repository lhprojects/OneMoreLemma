module

public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Primitive cyclic words for the ordinary threshold

This is the counting part of Theorem D (labels `ordsharp` and `ordinaryrank`).
The letters are the odd weights of the free generators, starting at three.
`Cycle` quotients lists by rotation and keeps the two orientations distinct
unless a rotation identifies them. We count the classes themselves, without
assuming a dimension theorem, a period comparison, or a numerical rank.
-/

@[expose] public section

namespace PolylogDepth.Ordinary

open List

/-- All entries are odd integers at least three. -/
def Allowed (w : List ℕ) : Prop := ∀ a ∈ w, 3 ≤ a ∧ a % 2 = 1

/-- A nonempty word with no nontrivial rotational symmetry. -/
def Primitive (w : List ℕ) : Prop :=
  0 < w.length ∧ ∀ j, 0 < j → j < w.length → w.rotate j ≠ w

/-- The actual rotation classes counted by the paper's c_{n,h}. -/
def Cyclic (n h : ℕ) := {u : Cycle ℕ // ∃ w : List ℕ,
    (w : Cycle ℕ) = u ∧ w.length = h ∧ w.sum = n ∧ Allowed w ∧ Primitive w}

instance (n h : ℕ) : Finite (Cyclic n h) := by
  let encode (v : Fin h → Fin (n+1)) : Cycle ℕ :=
    (List.ofFn fun i => (v i).val : List ℕ)
  refine Set.Finite.to_subtype ((Set.finite_range encode).subset ?_)
  rintro _ ⟨w, rfl, hw, hs, _, _⟩
  let v (i : Fin w.length) : Fin (n+1) :=
    ⟨w.get i, Nat.lt_succ_iff.mpr ((le_sum_of_mem (get_mem w i)).trans_eq hs)⟩
  use fun i => v (i.cast hw.symm)
  exact congrArg (fun l : List ℕ => (l : Cycle ℕ))
    ((List.ofFn_congr hw w.get).symm.trans (List.ofFn_get _))

/-- The paper counts each primitive necklace once. -/
noncomputable def c (n h : ℕ) : ℕ := Nat.card (Cyclic n h)

/-- The right side of the ordinary rank formula. Terms above n vanish. -/
noncomputable def ordinaryRank (r n : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc (r+1) n, c n h

/-- The index set for the surviving variables of one weight. -/
abbrev Surviving (r n : ℕ) := (h : ↥(Finset.Icc (r+1) n)) × Cyclic n h.val

theorem card_surviving (r n : ℕ) :
    Nat.card (Surviving r n) = ordinaryRank r n := by
  rw [Nat.card_sigma]
  exact Finset.sum_coe_sort _ (c n)

variable {n h d r : ℕ} {w : List ℕ}

theorem Allowed.tail {x : ℕ} (a : Allowed (x :: w)) : Allowed w :=
  fun i hi => a i (mem_cons_of_mem _ hi)

theorem Allowed.minimum (a : Allowed w) : 3 * w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have := a _ mem_cons_self
    specialize ih a.tail
    rw [length_cons, sum_cons]
    omega

theorem Allowed.parity (a : Allowed w) : w.sum % 2 = w.length % 2 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have := a _ mem_cons_self
    specialize ih a.tail
    rw [length_cons, sum_cons]
    omega

theorem Allowed.at_minimum (a : Allowed w) (hs : w.sum = 3 * w.length) :
    w = replicate w.length 3 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have := a _ mem_cons_self
    have := a.tail.minimum
    rw [length_cons, sum_cons] at hs
    have hx : x = 3 := by omega
    rw [length_cons, replicate_succ, hx]
    exact congrArg (List.cons 3) (ih a.tail (by omega))

/-- In a primitive word of length at least two we can mark a letter
different from three, then rotate it to the front. -/
theorem rotate_to_larger (a : Allowed w) (p : Primitive w) (hw : 2 ≤ w.length) :
    ∃ x v, 5 ≤ x ∧ w ~r (x :: v) ∧ Allowed v := by
  have hn : w ≠ replicate w.length 3 := by
    intro he
    apply p.2 1 (by decide) hw
    calc
      w.rotate 1 = (replicate w.length 3).rotate 1 := congrArg (·.rotate 1) he
      _ = _ := (rotate_replicate ..).trans he.symm
  have h : ∃ x ∈ w, x ≠ 3 := by
    by_contra! h
    exact hn (eq_replicate_length.mpr h)
  obtain ⟨x, hx, hne⟩ := h
  have := a x hx
  obtain ⟨s,t,rfl⟩ := mem_iff_append.mp hx
  have hrot : (s ++ x :: t) ~r (x :: (t ++ s)) := isRotated_append
  exact ⟨x, t ++ s, by omega, hrot,
    fun i hi => a i (hrot.mem_iff.mpr (mem_cons_of_mem _ hi))⟩

theorem Cyclic.bounds (u : Cyclic n h) :
    0 < h ∧ 3*h ≤ n ∧ n % 2 = h % 2 ∧ (2 ≤ h → 3*h+2 ≤ n) := by
  obtain ⟨_, w, rfl, rfl, rfl, a, p⟩ := u
  refine ⟨p.1, a.minimum, a.parity, fun hw => ?_⟩
  obtain ⟨x,v,hx,hr,av⟩ := rotate_to_larger a p hw
  rw [hr.perm.sum_eq, hr.perm.length_eq, length_cons, sum_cons]
  have := av.minimum
  omega

theorem c_positive_iff : 0 < c n h ↔ Nonempty (Cyclic n h) := by
  rw [c, Nat.card_pos_iff, and_iff_left (by infer_instance : Finite (Cyclic n h))]

theorem c_zero_above_weight (hn : n < h) : c n h = 0 := by
  by_contra! hc
  obtain ⟨u⟩ := c_positive_iff.mp (Nat.pos_of_ne_zero hc)
  have := u.bounds
  omega

/-- A single exceptional letter distinguishes its starting position. -/
theorem primitive_spike {m : ℕ} (hm : 5 ≤ m) (t : ℕ) :
    Primitive (m :: replicate t 3) := by
  refine ⟨by simp, ?_⟩
  rintro (_ | j) hj hlt he
  · omega
  have hhead := List.head?_rotate hlt
  rw [he, head?_cons, getElem?_eq_getElem hlt, getElem_cons_succ, getElem_replicate] at hhead
  exact (by omega : m ≠ 3) (Option.some.inj hhead)

/-- A bracket of m with h-1 copies of 3 supplies the word, in the
notation used for the nonzero row in Corollary `ordpairs`. -/
def spike (h m : ℕ) (hh : 1 ≤ h) (hm : 5 ≤ m) (ho : m % 2 = 1) :
    Cyclic (m + 3*(h-1)) h := by
  let w := m :: replicate (h-1) 3
  refine ⟨(w : Cycle ℕ), w, rfl, ?_, ?_, ?_, primitive_spike hm _⟩
  · simp [w, Nat.sub_add_cancel hh]
  · rw [show w = m :: replicate (h-1) 3 from rfl, sum_cons, sum_const_nat, Nat.mul_comm]
  · intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, ho⟩
    rw [(mem_replicate.mp hx).2]
    decide

theorem c_pos_iff_of_two_le (hh : 2 ≤ h) :
    0 < c n h ↔ 3*h+2 ≤ n ∧ n % 2 = h % 2 := by
  rw [c_positive_iff]
  constructor
  · rintro ⟨u⟩
    exact ⟨u.bounds.2.2.2 hh, u.bounds.2.2.1⟩
  · rintro ⟨hmin,hpar⟩
    let m := n - 3*(h-1)
    have hm : 5 ≤ m := by unfold m; omega
    have ho : m % 2 = 1 := by unfold m; omega
    have he : n = m + 3*(h-1) := by unfold m; omega
    exact ⟨he.symm ▸ spike h m (by omega) hm ho⟩

/-- At the first possible weight the exceptional letter is five, and
all other letters must be threes. -/
theorem Cyclic.first_eq (hh : 2 ≤ h) (u : Cyclic (3*h+2) h) :
    u.val = ((5 :: replicate (h-1) 3 : List ℕ) : Cycle ℕ) := by
  obtain ⟨u, w, rfl, hw, hs, a, p⟩ := u
  obtain ⟨x,v,hx,hr,av⟩ := rotate_to_larger a p (by omega)
  rw [hr.perm.sum_eq, sum_cons] at hs
  rw [hr.perm.length_eq, length_cons] at hw
  have := av.minimum
  have he : x = 5 := by omega
  have hv : v = replicate (h-1) 3 :=
    (av.at_minimum (by omega)).trans (by rw [show v.length = h-1 by omega])
  rw [he,hv] at hr
  exact Cycle.coe_eq_coe.mpr hr

theorem c_first (hh : 2 ≤ h) : c (3*h+2) h = 1 := by
  obtain ⟨u⟩ := c_positive_iff.mp ((c_pos_iff_of_two_le hh).mpr
    (show 3*h+2 ≤ 3*h+2 ∧ (3*h+2)%2 = h%2 by omega))
  exact Nat.card_eq_one_iff_exists.mpr ⟨u, fun v =>
    Subtype.ext ((v.first_eq hh).trans (u.first_eq hh).symm)⟩

theorem ordinaryRank_first (hd : 2 ≤ d) : ordinaryRank (d-1) (3*d+2) = 1 := by
  unfold ordinaryRank
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_Icc.mpr (by omega)), c_first hd]
  intro j hj hne
  have := Finset.mem_Icc.mp hj
  apply Nat.eq_zero_of_not_pos
  rw [c_pos_iff_of_two_le (by omega : 2 ≤ j)]
  omega

theorem ordinaryRank_zero (hd : 2 ≤ d) (hn : n < 3*d+2 ∨ n = 3*d+3) :
    ordinaryRank (d-1) n = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_Icc.mp hj
  apply Nat.eq_zero_of_not_pos
  rw [c_pos_iff_of_two_le (by omega : 2 ≤ j)]
  omega

/-- The length d+1 family contributes at every weight at least
3d+5 of parity opposite to d. -/
theorem ordinaryRank_pos_iff (hd : 2 ≤ d) :
    0 < ordinaryRank (d-1) n ↔ 3*d+2 ≤ n ∧ n ≠ 3*d+3 := by
  constructor
  · intro hp
    by_contra hn
    rw [ordinaryRank_zero hd (by omega)] at hp
    omega
  · rintro ⟨hmin,hne⟩
    have hl : ∃ h ∈ Finset.Icc (d-1+1) n, 0 < c n h := by
      by_cases hpar : n % 2 = d % 2
      · exact ⟨d, Finset.mem_Icc.mpr (by omega), (c_pos_iff_of_two_le hd).mpr ⟨hmin,hpar⟩⟩
      · exact ⟨d+1, Finset.mem_Icc.mpr (by omega),
          (c_pos_iff_of_two_le (by omega : 2 ≤ d+1)).mpr (by omega)⟩
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) hl

end PolylogDepth.Ordinary
