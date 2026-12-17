module

public import OML.PolylogDepth.DenseArithmetic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Dense rational poles with independent valuation vectors

This is Construction `dense` and the valuation argument in the proof of
Theorem A. Orient unordered pairs by increasing value, omitting {0, 1}.
In each finite linear relation the primes from the last stage detect
all coefficients of pairs incident to the new pole.
-/

@[expose] public section

namespace PolylogDepth.Dense

/-- Each allowed unordered pair occurs exactly once. -/
def edges (V : Set ℚ) : Set (ℚ × ℚ) :=
  {e | e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 < e.2 ∧ e ≠ (0, 1)}

/-- The valuation vector of the normalized difference at endpoint b = 1. -/
def vector (e : ℚ × ℚ) (p : Lambda) : ℚ := padicValRat p.val |e.1 - e.2|

private theorem vector_swap (a b : ℚ) (p : Lambda) :
    vector (a, b) p = vector (b, a) p := by simp [vector, abs_sub_comm a b]

private theorem vector_zero_iff (a b : ℚ) (p : Lambda) (hne : a ≠ b)
    (ha : (a.den : ZMod p.val) ≠ 0) (hb : (b.den : ZMod p.val) ≠ 0) :
    vector (a, b) p = 0 ↔ (a : ZMod p.val) ≠ (b : ZMod p.val) := by
  have hd : ¬p.val ∣ (a - b).den := by
    intro h
    apply p.property.2.1.not_dvd_mul
      (mt (ZMod.natCast_eq_zero_iff ..).mpr ha) (mt (ZMod.natCast_eq_zero_iff ..).mpr hb)
    exact h.trans (Rat.sub_den_dvd _ _)
  have he : padicValRat p.val |a - b| = padicValRat p.val (a - b) := by
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, padicValRat.neg]
  change ((padicValRat p.val |a - b| : ℤ) : ℚ) = 0 ↔ _
  rw [Int.cast_eq_zero, he, padicValRat_def, padicValNat.eq_zero_of_not_dvd hd,
    Nat.cast_zero, sub_zero, Int.natCast_eq_zero, padicValInt.eq_zero_iff,
    or_iff_right p.property.2.1.ne_one, or_iff_right (Rat.num_ne_zero.mpr (sub_ne_zero.mpr hne)),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_ne_zero, ← Rat.cast_sub_of_ne_zero ha hb,
    Rat.cast_def, div_ne_zero_iff, and_iff_left (mt (ZMod.natCast_eq_zero_iff ..).mp hd)]

/-- Primes above this bound are units on old nonzero differences. -/
private def bound (V : Finset ℚ) :=
  V.sup fun a => max a.den (V.sup fun b => (a - b).num.natAbs)

private theorem fresh_den {V : Finset ℚ} {p : Lambda} (hp : bound V < p.val)
    {a : ℚ} (ha : a ∈ V) : (a.den : ZMod p.val) ≠ 0 := by
  have hl : a.den < p.val :=
    (le_max_left _ _).trans_lt ((Finset.le_sup ha).trans_lt hp)
  exact mt (ZMod.natCast_eq_zero_iff ..).mp (Nat.not_dvd_of_pos_of_lt a.den_pos hl)

private theorem fresh_old {V : Finset ℚ} {p : Lambda} (hp : bound V < p.val)
    {a b : ℚ} (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b) :
    (a : ZMod p.val) ≠ (b : ZMod p.val) := by
  have hl : (a - b).num.natAbs < p.val :=
    (Finset.le_sup (f := fun b => (a - b).num.natAbs) hb).trans_lt
      ((le_max_right _ _).trans_lt ((Finset.le_sup ha).trans_lt hp))
  have hd : ¬(p.val : ℤ) ∣ (a - b).num := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr
      (Rat.num_ne_zero.mpr (sub_ne_zero.mpr hne))) hl
  have hd' : ((a - b).den : ZMod p.val) ≠ 0 := by
    intro h
    exact p.property.2.1.not_dvd_mul
      (mt (ZMod.natCast_eq_zero_iff ..).mpr (fresh_den hp ha))
      (mt (ZMod.natCast_eq_zero_iff ..).mpr (fresh_den hp hb))
      (((ZMod.natCast_eq_zero_iff ..).mp h).trans (Rat.sub_den_dvd _ _))
  rw [← sub_ne_zero, ← Rat.cast_sub_of_ne_zero (fresh_den hp ha) (fresh_den hp hb),
    Rat.cast_def, div_ne_zero_iff, and_iff_left hd']
  exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hd

/-- A new pole with one distinguishing prime for each new difference.
Its reduction agrees with the prescribed old point, so at that prime it
is distinct from every other old point. -/
theorem next_pole (V : Finset ℚ) (h0 : 0 ∈ V)
    {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    ∃ q : ℚ, x < q ∧ (q : ℝ) < y ∧ q ∉ V ∧
      ∀ v ∈ V, ∃ p : Lambda,
        (∀ a ∈ V, ∀ b ∈ V, a ≠ b → vector (a, b) p = 0) ∧
        ∀ w ∈ V, vector (q, w) p = 0 ↔ v ≠ w := by
  obtain ⟨p, hinj, hp⟩ := choose_primes V (bound V)
  obtain ⟨q, hqx, hqy, hq⟩ := crt_in_interval p hinj
    (fun i => (i.val : ZMod (p i).val)) (zero_lt_one.trans hx) hxy
  have hnew : q ∉ V := by
    intro h
    let i : V := ⟨0, h0⟩
    have hq0 : q ≠ 0 := by exact_mod_cast (zero_lt_one.trans (hx.trans hqx)).ne'
    exact fresh_old (hp i) h h0 hq0 (hq i).2
  refine ⟨q, hqx, hqy, hnew, ?_⟩
  intro v hv
  let i : V := ⟨v, hv⟩
  refine ⟨p i, ?_, ?_⟩
  · intro a ha b hb hne
    exact (vector_zero_iff a b _ hne (fresh_den (hp i) ha) (fresh_den (hp i) hb)).mpr
      (fresh_old (hp i) ha hb hne)
  intro w hw
  have hqw : q ≠ w := fun he => hnew (he.symm ▸ hw)
  rw [vector_zero_iff q w (p i) hqw (hq i).1 (fresh_den (hp i) hw), (hq i).2]
  exact ⟨fun h he => h (congrArg (fun z : ℚ => (z : ZMod (p i).val)) he),
    fun h => fresh_old (hp i) hv hw h⟩

private theorem edges_mono {V W : Set ℚ} (h : V ⊆ W) : edges V ⊆ edges W :=
  fun _ he => ⟨h he.1, h he.2.1, he.2.2⟩

private theorem new_edge {V : Set ℚ} {q : ℚ} {e : ℚ × ℚ}
    (he : e ∈ edges (insert q V)) (hn : e ∉ edges V) :
    ∃ v ∈ V, e = (q, v) ∨ e = (v, q) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, hab, hne⟩ := he
  rcases Set.mem_insert_iff.mp ha with ha | ha <;>
    rcases Set.mem_insert_iff.mp hb with hb | hb
  · exact (hab.ne (ha.trans hb.symm)).elim
  · exact ⟨b, hb, Or.inl (Prod.ext ha rfl)⟩
  · exact ⟨a, ha, Or.inr (Prod.ext rfl hb)⟩
  · exact (hn ⟨ha, hb, hab, hne⟩).elim

private theorem pivot {V : Set ℚ} {q : ℚ}
    (h : ∀ v ∈ V, ∃ p : Lambda,
      (∀ a ∈ V, ∀ b ∈ V, a ≠ b → vector (a, b) p = 0) ∧
        ∀ w ∈ V, vector (q, w) p = 0 ↔ v ≠ w)
    {e : ℚ × ℚ} (he : e ∈ edges (insert q V)) (hne : e ∉ edges V) :
    ∃ p : Lambda, vector e p ≠ 0 ∧
      ∀ e' ∈ edges (insert q V), e' ≠ e → vector e' p = 0 := by
  obtain ⟨v, hv, hev⟩ := new_edge he hne
  obtain ⟨p, hold, hnew⟩ := h v hv
  refine ⟨p, ?_, ?_⟩
  · have hqv : vector (q, v) p ≠ 0 := fun h0 => (hnew v hv).mp h0 rfl
    rcases hev with rfl | rfl
    · exact hqv
    · rwa [vector_swap]
  intro e' he' hdiff
  by_cases ho : e' ∈ edges V
  · exact hold e'.1 ho.1 e'.2 ho.2.1 ho.2.2.1.ne
  obtain ⟨w, hw, hew⟩ := new_edge he' ho
  have hvw : v ≠ w := by
    intro hEq
    subst w
    have hlt : e.1 < e.2 := he.2.2.1
    have hlt' : e'.1 < e'.2 := he'.2.2.1
    rcases hev with rfl | rfl <;> rcases hew with rfl | rfl
    · exact hdiff rfl
    · exact lt_asymm hlt hlt'
    · exact lt_asymm hlt hlt'
    · exact hdiff rfl
  rcases hew with rfl | rfl
  · exact (hnew w hw).mpr hvw
  · rw [vector_swap]
    exact (hnew w hw).mpr hvw

/-- Descend past the last pole of a finite relation. The test at the
prime attached to v sees just the edge joining v to the last pole. -/
private theorem independent_insert {V : Set ℚ} {q : ℚ}
    (hind : LinearIndepOn ℚ vector (edges V))
    (h : ∀ v ∈ V, ∃ p : Lambda,
      (∀ a ∈ V, ∀ b ∈ V, a ≠ b → vector (a, b) p = 0) ∧
        ∀ w ∈ V, vector (q, w) p = 0 ↔ v ≠ w) :
    LinearIndepOn ℚ vector (edges (insert q V)) := by
  classical
  refine linearIndepOn_iff'.mpr fun t g ht hg => ?_
  have hzero (e : ℚ × ℚ) (he : e ∈ t) (hn : e ∉ edges V) : g e = 0 := by
    obtain ⟨p, hp, hrest⟩ := pivot h (ht he) hn
    have hcoord := congrFun hg p
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem e he] at hcoord
    · exact (mul_eq_zero.mp (show g e * vector e p = 0 from hcoord)).resolve_right hp
    · intro e' he' hh
      simp only [Pi.smul_apply, hrest e' (ht he') hh, smul_zero]
  let s := t.filter (· ∈ edges V)
  have hs : (s : Set _) ⊆ edges V := fun _ h' => (Finset.mem_filter.mp h').2
  have hsum : ∑ e ∈ s, g e • vector e = 0 := by
    refine (Finset.sum_filter_of_ne ?_).trans hg
    intro e he hne
    exact by_contra fun hn => hne (by rw [hzero e he hn, zero_smul])
  intro e he
  by_cases ho : e ∈ edges V
  · exact linearIndepOn_iff'.mp hind s g hs hsum e (Finset.mem_filter.mpr ⟨he, ho⟩)
  · exact hzero e he ho

private structure Stage where
  points : Finset ℚ
  zero : 0 ∈ points
  independent : LinearIndepOn ℚ vector (edges points)

private def start : Stage where
  points := {0, 1}
  zero := by simp
  independent := by
    have h : edges (↑({0, 1} : Finset ℚ)) = ∅ := by
      ext ⟨a, b⟩
      simp only [edges, Set.mem_ofPred, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, rfl | rfl, hab, hne⟩ <;> norm_num at *
    rw [h]
    exact linearIndepOn_empty ℚ vector

private theorem extend (s : Stage) {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    ∃ t : Stage, s.points ⊆ t.points ∧ ∃ q ∈ t.points, x < q ∧ (q : ℝ) < y := by
  obtain ⟨q, hqx, hqy, _, hsep⟩ := next_pole s.points s.zero hx hxy
  have hi : LinearIndepOn ℚ vector (edges (↑(insert q s.points) : Set ℚ)) := by
    rw [Finset.coe_insert]
    exact independent_insert s.independent hsep
  exact ⟨⟨insert q s.points, Finset.mem_insert_of_mem s.zero, hi⟩, Finset.subset_insert ..,
    q, Finset.mem_insert_self .., hqx, hqy⟩

/-- A single set of rational poles works in all depths and weights.
The last condition is formula `val` for one list with b = 1. -/
theorem exists_dense_poles : ∃ P : Set ℚ, (∀ a ∈ P, 1 < a) ∧
    (∀ x y : ℝ, 1 < x → x < y → ∃ p ∈ P, x < (p : ℝ) ∧ (p : ℝ) < y) ∧
    LinearIndepOn ℚ vector (edges (insert 0 (insert 1 P))) := by
  let I := {e : ℚ × ℚ // 1 < (e.1 : ℝ) ∧ (e.1 : ℝ) < e.2}
  have : Nonempty I := ⟨⟨(2, 3), by norm_num⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  let step (n : ℕ) (s : Stage) := extend s (f n).property.1 (f n).property.2
  let A : ℕ → Stage := Nat.rec start (fun n s => (step n s).choose)
  let V (n : ℕ) : Set ℚ := (A n).points
  have hV : Monotone V :=
    monotone_nat_of_le_succ fun n => (step n (A n)).choose_spec.1
  let U := ⋃ n, V n
  let P := {a ∈ U | 1 < a}
  refine ⟨P, fun _ h => h.2, ?_, ?_⟩
  · intro x y hx hxy
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hxy
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
    obtain ⟨n, hn⟩ := hf ⟨(a, b), hx.trans ha, hb⟩
    have hmeet : ∃ q ∈ (A (n+1)).points, ((f n).val.1 : ℝ) < q ∧ (q : ℝ) < (f n).val.2 :=
      (step n (A n)).choose_spec.2
    rw [hn] at hmeet
    obtain ⟨q, hq, hl, hu⟩ := hmeet
    have hl' : x < q := ha.trans hl
    have hq1 : 1 < q := by exact_mod_cast hx.trans hl'
    exact ⟨q, ⟨Set.mem_iUnion.mpr ⟨n + 1, hq⟩, hq1⟩, hl', hu.trans hb'⟩
  have hdir : Directed (· ⊆ ·) (fun n => edges (V n)) :=
    fun m n => ⟨max m n, edges_mono (hV (le_max_left ..)), edges_mono (hV (le_max_right ..))⟩
  have hsub : insert 0 (insert 1 P) ⊆ U := by
    apply Set.insert_subset
    · exact Set.mem_iUnion.mpr ⟨0, start.zero⟩
    apply Set.insert_subset
    · exact Set.mem_iUnion.mpr ⟨0, show 1 ∈ start.points by simp [start]⟩
    exact fun _ h => h.1
  apply (linearIndepOn_iUnion_of_directed hdir (fun n => (A n).independent)).mono
  intro e he
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hsub he.1)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub he.2.1)
  exact Set.mem_iUnion.mpr ⟨max m n, hV (le_max_left ..) hm, hV (le_max_right ..) hn, he.2.2⟩

end PolylogDepth.Dense
