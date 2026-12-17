module

public import OML.PolylogDepth.RatiosShuffle
public import Mathlib.Data.List.Permutation

/-!
# Appendix B, Step 3. Descent on prefix products

For a fixed list of paired letters we work on the finite set of permutations.
The maximum includes the empty prefix. The second coordinate counts the
prefixes attaining it. Multiplicities are retained in the shuffle relation.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Ratios.Shuffle
open scoped Classical

variable {α : Type}

def volume (m : α → ℝ) (w : List α) : ℝ := (w.map m).prod

@[simp] theorem volume_nil (m : α → ℝ) : volume m [] = 1 := rfl

@[simp] theorem volume_append (m : α → ℝ) (u v : List α) :
    volume m (u ++ v) = volume m u * volume m v := by simp [volume]

theorem volume_perm (m : α → ℝ) {u v : List α} (hp : u.Perm v) :
    volume m u = volume m v := (hp.map m).prod_eq

theorem volume_pos {m : α → ℝ} (hm : ∀ a, 0 < m a) (w : List α) : 0 < volume m w := by
  induction w with
  | nil => simp
  | cons a w ih => exact mul_pos (hm a) ih

theorem prefix_nonempty (w : List α) : w.inits.toFinset.Nonempty :=
  ⟨[], by simp [List.mem_inits]⟩

def peak (m : α → ℝ) (w : List α) : ℝ :=
  w.inits.toFinset.sup' (prefix_nonempty w) (volume m)

def peaks (m : α → ℝ) (w : List α) : Finset (List α) :=
  w.inits.toFinset.filter (fun t => volume m t = peak m w)

theorem mem_peaks {m : α → ℝ} {w t : List α} :
    t ∈ peaks m w ↔ t <+: w ∧ volume m t = peak m w := by
  simp [peaks, List.mem_inits]

theorem volume_le_peak (m : α → ℝ) {t w : List α} (h : t <+: w) :
    volume m t ≤ peak m w :=
  Finset.le_sup' _ (List.mem_toFinset.mpr ((List.mem_inits _ _).mpr h))

theorem peaks_nonempty (m : α → ℝ) (w : List α) : (peaks m w).Nonempty := by
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup' (prefix_nonempty w) (volume m)
  exact ⟨t, mem_peaks.mpr ⟨(List.mem_inits _ _).mp (List.mem_toFinset.mp ht), he.symm⟩⟩

/-- Cut immediately after the last occurrence of the maximum. -/
theorem split_at_last_peak {m : α → ℝ} {w : List α} (hw : volume m w ≤ 1)
    (hM : 1 < peak m w) :
    ∃ u v, w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ volume m u = peak m w ∧
      ∀ t, t <+: v → t ≠ [] → volume m t < 1 := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ List.length (peaks_nonempty m w)
  obtain ⟨⟨v, rfl⟩, he⟩ := mem_peaks.mp hu
  refine ⟨u, v, rfl, ?_, ?_, he, ?_⟩
  · intro hn
    rw [← he, hn, volume_nil] at hM
    exact (lt_irrefl _ hM)
  · rintro rfl
    rw [← he] at hM
    exact hM.not_ge (by simpa using hw)
  intro t ht hn
  have hp := (List.prefix_append_right_inj u).mpr ht
  have hlt : volume m (u ++ t) < peak m (u ++ v) := by
    refine lt_of_le_of_ne (volume_le_peak m hp) ?_
    intro h
    have hc := hmax _ (mem_peaks.mpr ⟨hp, h⟩)
    rw [List.length_append] at hc
    exact hn (List.length_eq_zero_iff.mp (by omega))
  rw [volume_append m u t, he] at hlt
  exact (mul_lt_mul_iff_right₀ (lt_trans zero_lt_one hM)).mp (by simpa using hlt)

/-- The prefix consists of two prefixes with order forgotten between factors. -/
theorem prefix_of_shuffle {u v w t : List α} (hw : w ∈ shuffles u v) (ht : t <+: w) :
    ∃ p q, p <+: u ∧ q <+: v ∧ t.Perm (p ++ q) := by
  induction u generalizing w v t with
  | nil =>
    simp only [shuffles, List.mem_singleton] at hw
    exact ⟨[], t, by simp, hw ▸ ht, .refl _⟩
  | cons a u ih =>
    induction v generalizing w t with
    | nil =>
      simp only [shuffles, List.mem_singleton] at hw
      exact ⟨t, [], hw ▸ ht, by simp, by simp⟩
    | cons b v jh =>
      cases t with
      | nil => exact ⟨[], [], by simp, by simp, .refl _⟩
      | cons c t =>
        rw [shuffles, List.mem_append] at hw
        rcases hw with hw | hw
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
          obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp ht
          obtain ⟨p, q, hp, hq, he⟩ := ih hs htail
          exact ⟨c :: p, q, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, hq, he.cons c⟩
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
          obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp ht
          obtain ⟨p, q, hp, hq, he⟩ := jh hs htail
          exact ⟨p, c :: q, hp, List.cons_prefix_cons.mpr ⟨rfl, hq⟩, List.perm_cons_append_cons c he⟩

/-- Apart from the first entry, a right letter occurs before the last left letter. -/
theorem first_right {u v w : List α} (hw : w ∈ (shuffles u v).tail) :
    ∃ p a q b r t, u = p ++ a :: q ∧ v = b :: r ∧ w = p ++ b :: t ∧
      t ∈ shuffles (a :: q) r := by
  induction u generalizing w with
  | nil => simp [shuffles] at hw
  | cons a u ih =>
    cases v with
    | nil => simp [shuffles] at hw
    | cons b v =>
      rw [shuffles_tail, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        obtain ⟨p, c, q, d, r, t, he, hv, rfl, ht⟩ := ih hs
        exact ⟨a :: p, c, q, d, r, t, by rw [he]; rfl, hv, rfl, ht⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        exact ⟨[], a, u, b, v, s, rfl, rfl, rfl, hs⟩

/-- As soon as a right letter occurs the running product is strictly
below the original maximum. -/
private theorem after_right {m : α → ℝ} (hm : ∀ a, 0 < m a) {p q r t x : List α}
    {b : α} (ht : t ∈ shuffles q r) (hx : x <+: p ++ b :: t) (hn : ¬ x <+: p)
    (hv : ∀ y, y <+: b :: r → y ≠ [] → volume m y < 1) :
    volume m x < peak m ((p ++ q) ++ b :: r) := by
  obtain ⟨s, rfl⟩ := (List.prefix_or_prefix_of_prefix hx (List.prefix_append p _)).resolve_left hn
  have hs := (List.prefix_append_right_inj p).mp hx
  cases s with
  | nil => simp at hn
  | cons c s =>
    obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hs
    obtain ⟨i, j, hi, hj, he⟩ := prefix_of_shuffle ht htail
    have hl := hv (c :: j) (List.cons_prefix_cons.mpr ⟨rfl, hj⟩) (by simp)
    have hu := volume_le_peak m (((List.prefix_append_right_inj p).mpr hi).trans
      (List.prefix_append (p ++ q) (c :: r)))
    have hp : (p ++ c :: s).Perm ((p ++ i) ++ c :: j) := by
      rw [List.append_assoc]
      exact (List.perm_cons_append_cons c he).append_left p
    rw [volume_perm m hp, volume_append m (p ++ i)]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (volume_pos hm _) hl) hu

def peakRank (m : α → ℝ) (w : List α) : ℝ ×ₗ ℕ :=
  toLex (peak m w, (peaks m w).card)

theorem tail_smaller {m : α → ℝ} (hm : ∀ a, 0 < m a) {u v w : List α}
    (hu : volume m u = peak m (u ++ v))
    (hv : ∀ y, y <+: v → y ≠ [] → volume m y < 1)
    (hw : w ∈ (shuffles u v).tail) : peakRank m w < peakRank m (u ++ v) := by
  obtain ⟨p, a, q, b, r, t, rfl, rfl, rfl, ht⟩ := first_right hw
  have hpx {x : List α} (hx : x <+: p ++ b :: t)
      (hle : peak m ((p ++ a :: q) ++ b :: r) ≤ volume m x) : x <+: p :=
    by_contra fun hn => hle.not_gt (after_right hm ht hx hn hv)
  have hp := (List.prefix_append p (a :: q)).trans
    (List.prefix_append (p ++ a :: q) (b :: r))
  simp only [peakRank, Prod.Lex.toLex_lt_toLex]
  by_cases hlt : peak m (p ++ b :: t) < peak m ((p ++ a :: q) ++ b :: r)
  · exact Or.inl hlt
  have hle := le_of_not_gt hlt
  have hh {x : List α} (hx : x ∈ peaks m (p ++ b :: t)) : x <+: p := by
    obtain ⟨hx, he⟩ := mem_peaks.mp hx
    exact hpx hx (he.symm ▸ hle)
  obtain ⟨x, hx⟩ := peaks_nonempty m (p ++ b :: t)
  have he := ((mem_peaks.mp hx).2.symm.trans_le (volume_le_peak m ((hh hx).trans hp))).antisymm hle
  refine Or.inr ⟨he, ?_⟩
  apply Finset.card_lt_card
  constructor
  · intro y hy
    exact mem_peaks.mpr ⟨(hh hy).trans hp, (mem_peaks.mp hy).2.trans he⟩
  · intro h
    have hlen := (hh (h (mem_peaks.mpr ⟨List.prefix_append _ _, hu⟩))).length_le
    simp at hlen

theorem extract_first_submodule {S : Submodule ℚ ℂ} {P : List α → ℂ} {u v : List α}
    (hs : ((shuffles u v).map P).sum ∈ S)
    (ht : ∀ t ∈ (shuffles u v).tail, P t ∈ S) : P (u ++ v) ∈ S := by
  have hh : ((shuffles u v).tail.map P).sum ∈ S := by
    refine list_sum_mem ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact ht x hx
  rw [shuffles_head, List.map_cons, List.sum_cons] at hs
  simpa using S.sub_mem hs hh

theorem extract_first {S : Subalgebra L ℂ} {P : List α → ℂ} {u v : List α}
    (hs : ((shuffles u v).map P).sum ∈ S)
    (ht : ∀ t ∈ (shuffles u v).tail, P t ∈ S) : P (u ++ v) ∈ S :=
  extract_first_submodule (S := S.toSubmodule.restrictScalars ℚ) hs ht

/-- Given the paired shuffle congruences, descent terminates because
all values considered are permutations of the original list. -/
theorem prefix_reduction_submodule {m : α → ℝ} (hm : ∀ a, 0 < m a)
    {w : List α} (hw : volume m w ≤ 1) {P : List α → ℂ} {S : Submodule ℚ ℂ}
    (hs : ∀ u v, (u ++ v).Perm w → u ≠ [] → v ≠ [] → ((shuffles u v).map P).sum ∈ S)
    (hb : ∀ y, y.Perm w → (∀ t, t <+: y → volume m t ≤ 1) → P y ∈ S) : P w ∈ S := by
  by_contra hn
  let bad := w.permutations.toFinset.filter (fun y => P y ∉ S)
  have hbad {y : List α} : y ∈ bad ↔ y.Perm w ∧ P y ∉ S := by
    simp [bad, List.mem_permutations]
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image bad (peakRank m)
    ⟨w, hbad.mpr ⟨.refl _, hn⟩⟩
  obtain ⟨hp, hy⟩ := hbad.mp hy
  have hM : 1 < peak m y := by
    by_contra! h
    exact hy (hb y hp (fun _ ht => (volume_le_peak m ht).trans h))
  obtain ⟨u, v, rfl, hu, hv, he, hl⟩ := split_at_last_peak ((volume_perm m hp).trans_le hw) hM
  apply hy
  apply extract_first_submodule (hs u v hp hu hv)
  intro x hx
  by_contra h
  have hxp := (perm_of_mem (List.mem_of_mem_tail hx)).trans hp
  exact (tail_smaller hm he hl hx).not_ge (hmin x (hbad.mpr ⟨hxp, h⟩))

theorem prefix_reduction {m : α → ℝ} (hm : ∀ a, 0 < m a)
    {w : List α} (hw : volume m w ≤ 1) {P : List α → ℂ} {S : Subalgebra L ℂ}
    (hs : ∀ u v, (u ++ v).Perm w → u ≠ [] → v ≠ [] → ((shuffles u v).map P).sum ∈ S)
    (hb : ∀ y, y.Perm w → (∀ t, t <+: y → volume m t ≤ 1) → P y ∈ S) : P w ∈ S :=
  prefix_reduction_submodule (S := S.toSubmodule.restrictScalars ℚ) hm hw hs hb

end PolylogDepth.Absolute
