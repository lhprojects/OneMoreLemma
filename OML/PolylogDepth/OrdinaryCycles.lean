module

public import OML.PolylogDepth.OrdinaryStrings

/-!
# Rotations and repetitions of ordinary words

Each primitive class of length h has h different rotations. A general
word is an a-fold repetition exactly when rotation by h/a fixes it,
for a dividing h. This also forces a to divide the weight.
-/

@[expose] public section

namespace PolylogDepth.Ordinary

open List

variable {n h k a : ℕ} {w : List ℕ}

/-- The primitive strings, with the position of the first letter retained. -/
abbrev Marked (n h : ℕ) := {u : Strings n h // Primitive u.val}

theorem Primitive.rotate (p : Primitive w) (i : ℕ) : Primitive (w.rotate i) := by
  refine ⟨by simpa using p.1, fun j hj hj' hfix => ?_⟩
  apply p.2 j hj (by simpa using hj')
  apply rotate_injective i
  dsimp only
  rw [rotate_rotate, Nat.add_comm, ← rotate_rotate]
  exact hfix

private theorem Primitive.distinct (p : Primitive w) {i j : ℕ} (hij : i < j)
    (hj : j < w.length) (he : w.rotate i = w.rotate j) : False := by
  apply p.2 (j-i) (by omega) (by omega)
  apply rotate_injective i
  dsimp only
  rw [rotate_rotate, Nat.sub_add_cancel hij.le]
  exact he.symm

private noncomputable def rep (u : Cyclic n h) : List ℕ := Classical.choose u.property

private theorem rep_spec (u : Cyclic n h) : (rep u : Cycle ℕ) = u.val ∧
    (rep u).length = h ∧ (rep u).sum = n ∧ Allowed (rep u) ∧ Primitive (rep u) :=
  Classical.choose_spec u.property

private noncomputable def mark (v : Fin h × Cyclic n h) : Marked n h := by
  have q := (rep_spec v.2).2
  exact ⟨⟨(rep v.2).rotate v.1.val, (length_rotate ..).trans q.1,
    (rotate_perm ..).sum_eq.trans q.2.1, fun x hx => q.2.2.1 _ (mem_rotate.mp hx)⟩, q.2.2.2.rotate _⟩

private theorem mark_class (i : Fin h) (u : Cyclic n h) :
    ((rep u).rotate i.val : Cycle ℕ) = u.val :=
  (Cycle.coe_eq_coe.mpr (IsRotated.forall ..)).trans (rep_spec u).1

private theorem mark_bijective (n h : ℕ) : Function.Bijective (mark (n := n) (h := h)) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ he
    have e : (rep u).rotate i.val = (rep v).rotate j.val :=
      congrArg (fun l : Marked n h => l.val.val) he
    have huv : u = v := Subtype.ext (by rw [← mark_class i u, ← mark_class j v, e])
    subst v
    obtain ⟨_,hl,_,_,hp⟩ := rep_spec u
    have hij : i = j := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (hp.distinct hlt (by omega) e).elim
      · exact Fin.ext heq
      · exact (hp.distinct hgt (by omega) e.symm).elim
    rw [hij]
  · rintro ⟨⟨w,hl,hs,hw⟩,hp⟩
    let u : Cyclic n h := ⟨(w : Cycle ℕ),w,rfl,hl,hs,hw,hp⟩
    obtain ⟨i,hi⟩ := Cycle.coe_eq_coe.mp (show (rep u : Cycle ℕ) = (w : Cycle ℕ)
      from (rep_spec u).1)
    have hpos : 0 < (rep u).length := (rep_spec u).2.2.2.2.1
    have hi' : i % (rep u).length < h :=
      (Nat.mod_lt i hpos).trans_eq (rep_spec u).2.1
    exact ⟨(⟨_,hi'⟩, u), Subtype.ext (Subtype.ext ((rotate_mod ..).trans hi))⟩

theorem card_marked (n h : ℕ) : Nat.card (Marked n h) = h * c n h := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (mark_bijective n h)), Nat.card_prod, Nat.card_fin]
  rfl

/-- Concatenation of a copies. -/
def copies (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | a+1 => w ++ copies w a

@[simp] theorem length_copies (w : List ℕ) (a : ℕ) : (copies w a).length = a*w.length := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [copies, length_append, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem sum_copies (w : List ℕ) (a : ℕ) : (copies w a).sum = a*w.sum := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [copies, sum_append, ih, Nat.succ_mul, Nat.add_comm]

theorem Allowed.copies (hw : Allowed w) (a : ℕ) : Allowed (Ordinary.copies w a) := by
  induction a with
  | zero => simp [Ordinary.copies, Allowed]
  | succ a ih =>
    intro i hi
    rw [Ordinary.copies, mem_append] at hi
    exact hi.elim (hw i) (ih i)

private theorem copies_commute {v : List ℕ} (hc : w ++ v = v ++ w) (a : ℕ) :
    w ++ copies v a = copies v a ++ w := by
  induction a with
  | zero => simp [copies]
  | succ a ih => rw [copies, ← append_assoc, hc, append_assoc, ih, append_assoc]

theorem rotate_copies (w : List ℕ) (a : ℕ) : (copies w a).rotate w.length = copies w a := by
  cases a with
  | zero => simp [copies]
  | succ a => rw [copies, rotate_append_length_eq, ← copies_commute (w := w) rfl]

theorem take_copies (w : List ℕ) (ha : 0 < a) : (copies w a).take w.length = w := by
  cases a with
  | zero => omega
  | succ a => rw [copies, take_left]

theorem copies_of_rotation (hk : k ≤ w.length) (he : a*k = w.length) (hr : w.rotate k = w) :
    copies (w.take k) a = w := by
  have hc : w ++ w.take k = w.take k ++ w := by
    calc
      _ = (w.take k ++ w.drop k) ++ w.take k := by rw [take_append_drop]
      _ = w.take k ++ w.rotate k := by rw [rotate_eq_drop_append_take hk, append_assoc]
      _ = _ := by rw [hr]
  have hl : (copies (w.take k) a).length = w.length := by
    rw [length_copies, length_take_of_le hk, he]
  have ht := congrArg (List.take w.length) (copies_commute hc a)
  rw [take_left, ← hl, take_left] at ht
  exact ht.symm

/-- The nonempty period condition is used only for the rotation by h/a. -/
abbrev Fixed (n h a : ℕ) := {w : Strings n h // w.val.rotate (h/a) = w.val}

private def repeatWord (hn : a ∣ n) (hh : a ∣ h) (v : Strings (n/a) (h/a)) : Fixed n h a := by
  refine ⟨⟨copies v.val a, ?_, ?_, v.prop.2.2.copies _⟩, ?_⟩
  · rw [length_copies,v.prop.1,Nat.mul_div_cancel' hh]
  · rw [sum_copies,v.prop.2.1,Nat.mul_div_cancel' hn]
  · change (copies v.val a).rotate (h/a) = copies v.val a
    exact (congrArg (copies v.val a).rotate v.prop.1.symm).trans (rotate_copies ..)

private theorem repeatWord_bijective (ha : 0 < a) (hn : a ∣ n) (hh : a ∣ h) :
    Function.Bijective (repeatWord hn hh) := by
  constructor
  · rintro ⟨v,hv,_⟩ ⟨w,hw,_⟩ e
    have he : copies v a = copies w a := congrArg (fun l : Fixed n h a => l.val.val) e
    refine Subtype.ext ?_
    change v = w
    calc
      v = (copies v a).take v.length := (take_copies _ ha).symm
      _ = (copies w a).take w.length := by rw [he,hv,hw]
      _ = w := take_copies _ ha
  · rintro ⟨⟨w,hl,hs,hw⟩,hr⟩
    have hk : h/a ≤ w.length := (Nat.div_le_self _ _).trans_eq hl.symm
    have he := copies_of_rotation hk ((Nat.mul_div_cancel' hh).trans hl.symm) hr
    have hsum : (w.take (h/a)).sum = n/a := by
      have ht := congrArg List.sum he
      rw [sum_copies,hs] at ht
      rw [← ht,Nat.mul_div_cancel_left _ ha]
    exact ⟨⟨w.take (h/a), length_take_of_le hk, hsum, fun i hi => hw i (mem_of_mem_take hi)⟩,
      Subtype.ext (Subtype.ext he)⟩

theorem card_fixed (ha : 0 < a) (hn : a ∣ n) (hh : a ∣ h) :
    Nat.card (Fixed n h a) = Nat.card (Strings (n/a) (h/a)) :=
  (Nat.card_congr (Equiv.ofBijective _ (repeatWord_bijective ha hn hh))).symm

end PolylogDepth.Ordinary
