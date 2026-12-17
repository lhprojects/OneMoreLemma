module

public import OML.PolylogDepth.AbsoluteSeries

/-!
# Appendix B, Steps 1 and 4. Reduction of path coefficients

This file separates the analytic identities for paths from their use in
the induction. The translated composite uses the reversed suffix for the
inverse factor. The coefficient on the chosen branch is unsigned here.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Ratios.Shuffle
open scoped Classical

def scale (b : Pole) (w : Word) : Word := w.map (Option.map (· / b))

@[simp] theorem scale_length (b : Pole) (w : Word) :
    (scale b w).length = w.length := List.length_map _

@[simp] theorem scale_depth (b : Pole) (w : Word) : depth (scale b w) = depth w := by
  rw [scale, depth, depth, List.countP_map]
  apply List.countP_congr
  intro x _
  cases x <;> simp

@[simp] theorem scale_one (w : Word) : scale 1 w = w := by
  simp [scale]

theorem scale_endsY (b : Pole) {w : Word} (h : EndsY w) : EndsY (scale b w) := by
  rw [EndsY, scale, List.getLast?_map]
  cases he : w.getLast? with
  | none => simp
  | some a =>
    cases a with
    | none => exact (h he).elim
    | some a => simp

def translate (a : Pole) (x : Option Pole) : Option Pole :=
  let t : k := (x.map Units.val).getD 0 - (a : k)
  if h : t = 0 then none else some (Units.mk0 t h)

@[simp] theorem translate_self (a : Pole) : translate a (some a) = none := by
  simp [translate]

theorem translated_depth {w : Word} {a : Pole} (ha : some a ∈ w) :
    depth (w.map (translate a)) < w.length := by
  have hx : none ∈ w.map (translate a) := List.mem_map.mpr ⟨_, ha, translate_self a⟩
  have h := lt_of_le_of_ne (depth_le_length (w.map (translate a)))
    (fun h => no_X_iff.mpr h hx)
  simpa using h

/-- Composition with an inverse path, in the paper's order. -/
def composite (C : PathData → Word → ℂ) (p₁ p₀ : PathData) (w : Word) : ℂ :=
  ∑ i ∈ Finset.range (w.length+1), C p₁ (w.take i) *
    ((-1 : ℂ)^(w.drop i).length * C p₀ (w.drop i).reverse)

structure Coefficients (C : PathData → Word → ℂ) : Prop where
  has : ∀ p : PathData, ∀ w, p.allows w → HasCoefficient p w (C p w)
  shuffle : ∀ p : PathData, ∀ u v, p.allows (u ++ v) →
    C p u * C p v = ((shuffles u v).map (C p)).sum

/-- The path changes invoked in Step 1. Here B is the chosen unsigned
coefficient to the endpoint one. -/
structure PathChanges (C : PathData → Word → ℂ) (B : Word → ℂ) : Prop where
  atZero : ∀ p : PathData, ∀ w, p.allows w → p.b = 0 → C p w ∈ A (depth w) (w.length-1)
  normalize : ∀ p : PathData, ∀ w, p.allows w → EndsY w → ∀ hb : p.b ≠ 0,
    C p w - B (scale (Units.mk0 p.b hb) w) ∈ A (depth w) (w.length-1)
  factor : ∀ p : PathData, ∀ w, p.allows w → none ∉ w → ∀ a : Pole, some a ∈ w →
    ∃ p₁ p₀ : PathData, p₁.allows (w.map (translate a)) ∧ p₀.allows (w.map (translate a)) ∧
      C p w = composite C p₁ p₀ (w.map (translate a))

variable {C : PathData → Word → ℂ} {B : Word → ℂ}

theorem mem_composite (hc : Coefficients C) {p₁ p₀ : PathData} {w : Word}
    (h₁ : p₁.allows w) (h₀ : p₀.allows w) {d n : ℕ} (hd : depth w ≤ d) (hn : w.length ≤ n) :
    composite C p₁ p₀ w ∈ A d n := by
  apply sum_mem
  intro i _
  have hx : p₁.allows (w.take i) := fun a ha => h₁ a (List.mem_of_mem_take ha)
  have hy : p₀.allows (w.drop i).reverse :=
    fun a ha => h₀ a (List.mem_of_mem_drop (List.mem_reverse.mp ha))
  apply (A d n).mul_mem
  · exact mem_A hx (hc.has _ _ hx) ((List.take_sublist i w).countP_le.trans hd)
      ((List.take_sublist i w).length_le.trans hn)
  · apply (sign_mem_iff _ _).mpr
    apply mem_A hy (hc.has _ _ hy)
    · rw [depth, List.countP_reverse]
      exact (List.drop_sublist i w).countP_le.trans hd
    · rw [List.length_reverse]
      exact (List.drop_sublist i w).length_le.trans hn

theorem all_nonzero (hc : Coefficients C) (hchange : PathChanges C B)
    {p : PathData} {w : Word} (hp : p.allows w) (hw : none ∉ w) (hn : 0 < w.length) :
    C p w ∈ A (depth w - 1) w.length := by
  obtain ⟨a, ha⟩ : ∃ a : Pole, some a ∈ w := by
    cases w with
    | nil => simp at hn
    | cons a t =>
      cases a with
      | none => simp at hw
      | some a => exact ⟨a, List.mem_cons_self⟩
  obtain ⟨p₁, p₀, h₁, h₀, he⟩ := hchange.factor p w hp hw a ha
  rw [he, no_X_iff.mp hw]
  exact mem_composite hc h₁ h₀ (Nat.le_sub_one_of_lt (translated_depth ha)) (by simp)

theorem allows_perm {p : PathData} {u w : Word} (hp : p.allows w) (hu : u.Perm w) :
    p.allows u := fun a ha => hp a (hu.subset ha)

theorem shuffle_smaller (hc : Coefficients C) {p : PathData} {w : Word} (hp : p.allows w)
    (u v : Word) (h : (u ++ v).Perm w) (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffles u v).map (C p)).sum ∈ A (depth w) (w.length-1) := by
  have huv := allows_perm hp h
  have ha : p.allows u := fun a ha => huv a (List.mem_append_left _ ha)
  have hb : p.allows v := fun a hb => huv a (List.mem_append_right _ hb)
  have he : depth u + depth v = depth w := by
    rw [depth, depth, depth, ← List.countP_append]
    exact h.countP_eq _
  have hn := h.length_eq
  rw [List.length_append] at hn
  have := List.length_pos_iff.mpr hu
  have := List.length_pos_iff.mpr hv
  rw [← hc.shuffle p u v huv]
  exact (A _ _).mul_mem (mem_A ha (hc.has _ _ ha) (by omega) (by omega))
    (mem_A hb (hc.has _ _ hb) (by omega) (by omega))

theorem normalize_one (hchange : PathChanges C B) {p : PathData} {w : Word}
    (hp : p.allows w) (hb : p.b = 1) (he : EndsY w) :
    C p w - B w ∈ A (depth w) (w.length-1) := by
  have hn : p.b ≠ 0 := by simp [hb]
  have hu : Units.mk0 p.b hn = 1 := Units.ext hb
  simpa only [hu, scale_one] using hchange.normalize p w hp he hn

theorem mem_of_sub {E : Subalgebra L ℂ} {x y : ℂ} (h : x - y ∈ E) (hy : y ∈ E) : x ∈ E :=
  by simpa using E.add_mem h hy

theorem sub_mem_of_le {d n : ℕ} {E : Subalgebra L ℂ} (hle : D d n ≤ E) :
    A d (n-1) ≤ E := le_trans le_sup_left hle

/-- Step 1 before the angular identities. All uses of congruence are
additive, including the treatment of the inverse path. -/
theorem reduce_paths (hc : Coefficients C) (hchange : PathChanges C B)
    {d n : ℕ} (hd : 0 < d) (hn : 1 < n) (hle : D d n ≤ S d n)
    (hb : ∀ w : Word, depth w = d → w.length = n → EndsY w → d < n → B w ∈ S d n) :
    coeffs d n ⊆ S d n := by
  rintro x ⟨p, w, hp, rfl, rfl, hx⟩
  rw [hx.unique (hc.has _ _ hp)]
  by_cases hw : none ∉ w
  · have hl : A (depth w - 1) w.length ≤ D (depth w) w.length := le_sup_right
    exact hle (hl (all_nonzero hc hchange hp hw (by omega)))
  have hdn := lt_of_le_of_ne (depth_le_length w) (mt no_X_iff.mpr hw)
  have hm := sub_mem_of_le hle
  by_cases hz : p.b = 0
  · exact hm (hchange.atZero p w hp hz)
  apply terminal_reduction hd (fun u v h hu hv => hm (shuffle_smaller hc hp u v h hu hv))
  intro t ht he
  have hdt : depth t = depth w := ht.countP_eq _
  have hnorm := hchange.normalize p t (allows_perm hp ht) he hz
  rw [hdt, ht.length_eq] at hnorm
  exact mem_of_sub (hm hnorm) (hb _ (by rw [scale_depth, hdt])
    (by rw [scale_length, ht.length_eq]) (scale_endsY _ he) hdn)

theorem radial_path {w : Word} (he : EndsY w) (hr : radialPoles w) :
    ∃ p : PathData, p.b = 1 ∧ p.allows w := by
  obtain ⟨l, rfl⟩ := spell_surjective 1 he
  obtain ⟨s, a, _, hh⟩ := spell_code 1 l
  rw [← hh] at hr ⊢
  have ha := radial_code_bound hr
  exact ⟨Radial.unitPath a ha, rfl, Radial.unitPath_allows a ha s⟩

/-- Step 4. A single path is used for all interleavings. Only after a
word starts with X do we compare it to its absolutely convergent value. -/
theorem radial_branch (hc : Coefficients C) (hchange : PathChanges C B)
    {w : Word} (hd : depth w < w.length) (he : EndsY w) (hr : radialPoles w)
    (hle : D (depth w) w.length ≤ S (depth w) w.length) :
    B w ∈ S (depth w) w.length := by
  have hx : none ∈ w := by
    by_contra hn
    exact hd.ne (no_X_iff.mp hn)
  obtain ⟨p, hp, ha⟩ := radial_path he hr
  have hm := sub_mem_of_le hle
  have hb := (S _ _).neg_mem (hm (normalize_one hchange ha hp he))
  rw [neg_sub] at hb
  apply mem_of_sub hb
  apply initial_reduction hx he (fun u v h hu hv => hm (shuffle_smaller hc ha u v h hu hv))
  intro t ht hy
  have hd' : depth (none :: t) = depth w := ht.countP_eq _
  have hr' : radialPoles (none :: t) := fun a hx => hr a (ht.subset hx)
  obtain ⟨q, z, hq, hb, hz, hs⟩ := radial_absolute hy hr'
  have hu := normalize_one hchange (allows_perm ha ht) hp hy
  have hv := normalize_one hchange hb hq hy
  rw [hz.unique (hc.has _ _ hb)] at hs
  rw [hd', ht.length_eq] at hu hv hs
  apply mem_of_sub _ hs
  simpa only [sub_sub_sub_cancel_right] using (S _ _).sub_mem (hm hu) (hm hv)

end PolylogDepth.Absolute
