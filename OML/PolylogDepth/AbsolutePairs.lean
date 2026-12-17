module

public import OML.PolylogDepth.AbsoluteRuns
public import OML.PolylogDepth.RadialApplications

/-!
# Appendix B. Paired indices and arguments

The order is the paper's outermost-first order. At a pole b the next
argument z leads to the pole b / z. Starting from b = 1 therefore gives
exactly the reciprocals of the successive prefix products.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Ratios.Shuffle

structure Pair where
  s : ℕ
  z : Pole
  pos : 0 < s

def pairWeight (w : List Pair) : ℕ := (w.map Pair.s).sum

def modulus (c : Pair) : ℝ := ‖letterPole (some c.z)‖

theorem modulus_pos (c : Pair) : 0 < modulus c := norm_pos_iff.mpr (Radial.pole_ne _)

def invert (w : List Pair) : List Pair := w.map fun c => { c with z := c.z⁻¹ }

@[simp] theorem invert_length (w : List Pair) : (invert w).length = w.length :=
  List.length_map _

@[simp] theorem invert_weight (w : List Pair) : pairWeight (invert w) = pairWeight w := by
  simp [pairWeight, invert, Function.comp_def]

theorem invert_volume (w : List Pair) : volume modulus (invert w) = (volume modulus w)⁻¹ := by
  simp [volume, invert, Function.comp_def, modulus, letterPole,
    Units.val_inv_eq_inv_val, List.prod_inv]

def spell : Pole → List Pair → Word
  | _, [] => []
  | b, c :: w => List.replicate (c.s - 1) none ++ some (b / c.z) :: spell (b / c.z) w

@[simp] theorem spell_depth (b : Pole) (w : List Pair) : depth (spell b w) = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih =>
    unfold depth at *
    simp [spell, List.countP_replicate, ih]

@[simp] theorem spell_length (b : Pole) (w : List Pair) :
    (spell b w).length = pairWeight w := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih =>
    have := c.pos
    simp only [spell, List.length_append, List.length_replicate, List.length_cons, ih,
      pairWeight, List.map_cons, List.sum_cons]
    omega

theorem spell_endsY (b : Pole) (w : List Pair) : EndsY (spell b w) := by
  induction w generalizing b with
  | nil => simp [spell, EndsY]
  | cons c w ih =>
    rw [spell]
    apply endsY_append _ (by simp)
    by_cases h : spell (b / c.z) w = []
    · simp [h, EndsY]
    exact endsY_append (u := [some (b / c.z)]) (ih _) h

/-- All words ending in Y are obtained from paired letters. -/
theorem spell_surjective (b : Pole) {u : Word} (hu : EndsY u) : ∃ w, spell b w = u := by
  induction u generalizing b with
  | nil => exact ⟨[], rfl⟩
  | cons a u ih =>
    cases a with
    | some a =>
      obtain ⟨w, hw⟩ := ih a (endsY_of_cons hu)
      exact ⟨⟨1, b / a, Nat.one_pos⟩ :: w, by simp [spell, hw]⟩
    | none =>
      obtain ⟨w, hw⟩ := ih b (endsY_of_cons hu)
      cases w with
      | nil =>
        subst u
        exact (hu rfl).elim
      | cons c w =>
        refine ⟨⟨c.s + 1, c.z, Nat.succ_pos _⟩ :: w, ?_⟩
        have h : c.s + 1 - 1 = c.s - 1 + 1 := by have := c.pos; omega
        rw [← hw, spell, spell]
        simp only [h, List.replicate_succ, List.cons_append]

def radialPoles (w : Word) : Prop :=
  ∀ a : Pole, some a ∈ w → ‖Radial.ratio 1 a‖ ≤ 1

/-- The prefix bound entails that each individual pole has modulus at least one. -/
theorem spell_radial {b : Pole} {w : List Pair}
    (h : ∀ t, t <+: w → volume modulus t ≤ ‖letterPole (some b)‖) :
    radialPoles (spell b w) := by
  induction w generalizing b with
  | nil => simp [spell, radialPoles]
  | cons c w ih =>
    have hh : ∀ t, t <+: w → volume modulus t ≤ ‖letterPole (some (b / c.z))‖ := by
      intro t ht
      rw [letterPole, Units.val_div_eq_div_val, IntermediateField.coe_div, norm_div]
      apply (le_div_iff₀ (modulus_pos c)).mpr
      rw [mul_comm]
      exact h (c :: t) (List.cons_prefix_cons.mpr ⟨rfl, ht⟩)
    intro a ha
    simp only [spell, List.mem_append, List.mem_replicate, List.mem_cons,
      Option.some.injEq, reduceCtorEq, and_false, false_or] at ha
    rcases ha with rfl | ha
    · have h1 := hh [] (by simp)
      rw [Radial.ratio, one_div, norm_inv]
      exact inv_le_one_of_one_le₀ h1
    exact ih hh a ha

/-- Read off the Fin-indexed form of the paper's code. -/
theorem spell_code (b : Pole) (w : List Pair) :
    ∃ (s : Fin w.length → ℕ) (a : Fin w.length → Pole),
      (∀ i, 0 < s i) ∧ code s a = spell b w := by
  induction w generalizing b with
  | nil =>
    exact ⟨Fin.elim0, Fin.elim0, by simp, by simp [code, spell]⟩
  | cons c w ih =>
    obtain ⟨s, a, hs, he⟩ := ih (b / c.z)
    let s' : Fin (w.length+1) → ℕ := Fin.cons c.s s
    let a' : Fin (w.length+1) → Pole := Fin.cons (b / c.z) a
    refine ⟨s', a', ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact c.pos
      | succ i => simpa [s'] using hs i
    · rw [spell, ← he]
      simp only [code, List.ofFn_succ, s', a', Fin.cons_zero, Fin.cons_succ, List.flatMap_cons,
        List.append_assoc, List.cons_append, List.nil_append]

theorem radial_decode {u : Word} (he : EndsY (none :: u)) :
    ∃ (d : ℕ) (s : Fin (d+1) → ℕ) (a : Fin (d+1) → Pole),
      (∀ i, 0 < s i) ∧ 2 ≤ s 0 ∧ code s a = none :: u := by
  obtain ⟨w, hw⟩ := spell_surjective 1 he
  cases w with
  | nil => simp [spell] at hw
  | cons c w =>
    obtain ⟨s, a, hs, ha⟩ := spell_code 1 (c :: w)
    change Fin (w.length+1) → ℕ at s
    change Fin (w.length+1) → Pole at a
    refine ⟨w.length, s, a, hs, ?_, ha.trans hw⟩
    by_contra! h
    have hh : s 0 = 1 := by have := hs 0; omega
    have hm := ha.trans hw
    simp [code, List.ofFn_succ, hh] at hm

theorem radial_code_bound {d : ℕ} {s : Fin d → ℕ} {a : Fin d → Pole}
    (hr : radialPoles (code s a)) : ∀ i, ‖Radial.ratio 1 (a i)‖ ≤ 1 := by
  intro i
  apply hr
  apply List.mem_flatMap.mpr
  exact ⟨(s i, a i), List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩

end PolylogDepth.Absolute
