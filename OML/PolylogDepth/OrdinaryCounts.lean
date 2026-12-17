module

public import OML.PolylogDepth.OrdinaryCycles
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inversion for the ordinary rank

This proves the explicit divisor sum in Section 10. For a word of
length h with shortest rotational period p, the possible repetition
counts are exactly the divisors of h/p. The sum of their Möbius
coefficients therefore selects the primitive words.
-/

@[expose] public section

namespace PolylogDepth.Ordinary

open List ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

variable {w : List ℕ} {n h : ℕ}

private theorem minimal_period (hw : 0 < w.length) :
    ∃ p : ℕ, 0 < p ∧ ∀ j, w.rotate j = w ↔ p ∣ j := by
  have hex : ∃ p, 0 < p ∧ w.rotate p = w := ⟨_, hw, rotate_length _⟩
  let p := Nat.find hex
  have hp : 0 < p ∧ w.rotate p = w := Nat.find_spec hex
  have hmul (a : ℕ) : w.rotate (p*a) = w := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ, ← rotate_rotate, ih, hp.2]
  refine ⟨p,hp.1,fun j => ⟨fun hj => ?_, ?_⟩⟩
  · have hm : w.rotate (j%p) = w := by
      calc
        _ = (w.rotate (p*(j/p))).rotate (j%p) := by rw [hmul]
        _ = w := by rw [rotate_rotate, Nat.div_add_mod, hj]
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra hn
    exact Nat.find_min hex (Nat.mod_lt j hp.1) ⟨Nat.pos_of_ne_zero hn,hm⟩
  · rintro ⟨a,rfl⟩
    exact hmul _

private theorem repetition_divisors (hh : 0 < h) (hl : w.length = h) (hs : w.sum = n) :
    ∃ q : ℕ, ((n.gcd h).divisors.filter fun a => w.rotate (h/a) = w) =
      q.divisors ∧ (Primitive w ↔ q = 1) := by
  have hw : 0 < w.length := by omega
  obtain ⟨p,hp,hper⟩ := minimal_period hw
  have hd : p ∣ h := (hper h).mp (by rw [← hl, rotate_length])
  let q := h/p
  have hq : q*p = h := Nat.div_mul_cancel hd
  have hpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hh hd) hp
  have hpl : p ≤ w.length := (Nat.le_of_dvd hh hd).trans_eq hl.symm
  have hc := copies_of_rotation hpl (hq.trans hl.symm) ((hper p).mpr (dvd_refl _))
  have hqn : q ∣ n := ⟨(w.take p).sum, by rw [← sum_copies, hc, hs]⟩
  have hqh : q ∣ h := ⟨p,hq.symm⟩
  refine ⟨q,?_,?_⟩
  · ext a
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff, hper]
    constructor
    · rintro ⟨⟨⟨_,hah⟩,_⟩,hpa⟩
      exact ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr
        (by rw [Nat.mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hah).mp hpa), hpos.ne'⟩
    · rintro ⟨haq,_⟩
      have hah := haq.trans hqh
      exact ⟨⟨⟨haq.trans hqn,hah⟩,(Nat.gcd_pos_of_pos_right _ hh).ne'⟩,
        (Nat.dvd_div_iff_mul_dvd hah).mpr (by
          rw [Nat.mul_comm]
          exact (Nat.dvd_div_iff_mul_dvd hd).mp haq)⟩
  · constructor
    · intro hw'
      have hpeq : p = h := by
        by_contra hn
        exact hw'.2 p hp (by omega) ((hper p).mpr (dvd_refl _))
      exact (congrArg (h / ·) hpeq).trans (Nat.div_self hh)
    · intro he
      rw [he,one_mul] at hq
      refine ⟨hw,fun j hj hj' hr => ?_⟩
      have := Nat.le_of_dvd hj ((hper j).mp hr)
      omega

/-- The rotation test uses only length and sum. In particular it applies
to binary words with prescribed letter counts as well as odd weights. -/
theorem primitive_indicator (hh : 0 < h) (hl : w.length = h) (hs : w.sum = n) :
    (∑ a ∈ (n.gcd h).divisors, if w.rotate (h/a) = w then μ a else 0) =
      if Primitive w then (1 : ℤ) else 0 := by
  obtain ⟨q,hq,hp⟩ := repetition_divisors hh hl hs
  rw [← Finset.sum_filter, hq, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
    one_apply, hp]
  split <;> simp_all

private theorem sum_of_constant {X : Type*} [Fintype X] (p : X → Prop)
    [DecidablePred p] (m : ℤ) :
    (∑ x : X, if p x then m else 0) = m * Nat.card {x : X // p x} := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The divisor formula for c(n,h), with the factor h cleared.
The integer identity also proves divisibility of the signed sum by h. -/
theorem moebius_count (n : ℕ) (hh : 0 < h) :
    (h : ℤ) * c n h = ∑ a ∈ (n.gcd h).divisors, μ a * orderedCount (n/a) (h/a) := by
  let _ := Fintype.ofFinite (Strings n h)
  calc
    _ = (Nat.card (Marked n h) : ℤ) := by rw [card_marked, Int.natCast_mul]
    _ = ∑ s : Strings n h, if Primitive s.val then (1 : ℤ) else 0 := by
      rw [sum_of_constant, one_mul]
    _ = ∑ a ∈ (n.gcd h).divisors, ∑ s : Strings n h,
        if s.val.rotate (h/a) = s.val then μ a else 0 := by
      simp_rw [fun s : Strings n h => (primitive_indicator hh s.prop.1 s.prop.2.1).symm]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨han,hah⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp ha).1
      have hpos := Nat.pos_of_mem_divisors ha
      rw [sum_of_constant]
      change μ a * (Nat.card (Fixed n h a) : ℤ) = _
      rw [card_fixed hpos han hah, card_strings _ (Nat.div_pos (Nat.le_of_dvd hh hah) hpos)]

end PolylogDepth.Ordinary
