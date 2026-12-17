import OML.EulerFibonacci.CutoffPullback
import OML.EulerFibonacci.FixedWordMembership

/-! # Evenness of fixed-word coefficients on the zero-one alphabet -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology DeletionPoint

def squareLetters : DeletionPoint → List (ℕ × DeletionPoint)
  | zero => [(2, zero)]
  | one => [(1, one), (1, negOne)]
  | negOne => []

private def squarePoles (p : ℝ) : List (ℝ × ℝ) :=
  if p = 0 then [(2, 0)] else if p = 1 then [(1, 1), (1, -1)] else []

private theorem squarePoles_fixedPole (p : DeletionPoint) :
    squarePoles (fixedPole p) = (squareLetters p).map (fun x => ((x.1 : ℝ), fixedPole x.2)) := by
  cases p <;> norm_num [squarePoles, squareLetters, fixedPole]

private theorem squareWords_fixedPole (w : List DeletionPoint) :
    pullbackWords squarePoles (w.map fixedPole) =
      (pullbackWords squareLetters w).map
        (fun x => ((x.1 : ℝ), x.2.map fixedPole)) :=
  pullbackWords_map fixedPole fixedPole (Nat.castRingHom ℝ).toMonoidHom
    squareLetters squarePoles squarePoles_fixedPole w

private theorem fixedPole_not_mem {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (p : DeletionPoint) : fixedPole p ∉ uIcc a b := by
  rw [uIcc_of_le hab]
  cases p <;> simp only [fixedPole, mem_Icc] <;> rintro ⟨hl, hr⟩ <;> linarith

private theorem squareKernel {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (p : DeletionPoint) (hp : p ≠ negOne) :
    (2 * t) * (t ^ 2 - fixedPole p)⁻¹ =
      ((squarePoles (fixedPole p)).map (fun x => x.1 * (t - x.2)⁻¹)).sum := by
  have hp₁ : t + 1 ≠ 0 := by linarith
  have hm₁ : t - 1 ≠ 0 := by linarith
  have hs : t ^ 2 - 1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 1 + t by linarith)]
  cases p
  · simp [squarePoles, fixedPole]
    field_simp
  · simp [squarePoles, fixedPole, ← sub_neg_eq_add]
    field_simp [hp₁, hm₁, hs]
    ring
  · exact (hp rfl).elim

/-- At positive cutoffs the square substitution replaces the forms at zero
and one by twice the zero form and the sum of the forms at one and minus one. -/
theorem cutoffIntegral_square_fixedWord {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (w : List DeletionPoint) (hw : ∀ p ∈ w, p ≠ negOne) :
    cutoffIntegral (a ^ 2) (w.map fixedPole) (b ^ 2) =
      ((pullbackWords squareLetters w).map fun x =>
        (x.1 : ℝ) * cutoffIntegral a (x.2.map fixedPole) b).sum := by
  let φ (t : ℝ) := t ^ 2
  have ht (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t ∧ t < 1 := by
    rw [uIcc_of_le hab] at ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hsq : MonotoneOn φ (uIcc a b) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (ht x hx).1.le hxy _
  have hab₂ : a ^ 2 ≤ b ^ 2 := hsq left_mem_uIcc right_mem_uIcc hab
  have hb₂ : b ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1 + b by linarith)]
  have he := cutoffIntegral_pullback (φ := φ) (φ' := fun t => 2 * t)
    (fun t _ => by
      change HasDerivAt ((id : ℝ → ℝ) ^ 2) (2 * t) t
      simpa using (hasDerivAt_id t).pow 2)
    (continuous_const.mul continuous_id).continuousOn hsq squarePoles (w.map fixedPole)
    (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact fixedPole_not_mem (sq_pos_of_pos ha) hab₂ hb₂ q)
    (by
      intro p hp x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      rw [squarePoles_fixedPole q] at hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      exact fixedPole_not_mem ha hab hb r.2)
    (by
      intro p hp t h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact squareKernel (ht t h).1 (ht t h).2 q (hw q hq))
  rw [squareWords_fixedPole w, List.map_map] at he
  exact he

private theorem squareWords_last {w : List DeletionPoint} (h : w.getLast? = some one)
    {x : ℕ × List DeletionPoint} (hx : x ∈ pullbackWords squareLetters w) :
    x.2.getLast? = some one ∨ x.2.getLast? = some negOne := by
  induction w generalizing x with
  | nil => simp at h
  | cons p w ih =>
    obtain ⟨⟨c, q⟩, hq, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨d, v⟩, hv, rfl⟩ := List.mem_map.mp hx
    by_cases hw : w = []
    · subst w
      have hp : p = one := by simpa using h
      subst p
      have hq' : q = one ∨ q = negOne := by
        simp only [squareLetters, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hq
        exact hq.imp And.right And.right
      have hv' : v = [] := congrArg Prod.snd (List.mem_singleton.mp hv)
      simp only [hv', List.getLast?_singleton, Option.some.injEq]
      exact hq'
    · have hlast : w.getLast? = some one := by rwa [List.getLast?_cons_of_ne_nil hw] at h
      have hvne : v ≠ [] := by
        intro he
        have hlen := mem_pullbackWords_length hv
        exact hw (List.length_eq_zero_iff.mp (by simpa [he] using hlen.symm))
      simpa only [List.getLast?_cons_of_ne_nil hvne] using ih hlast hv

private theorem tendsto_sq_cutoff :
    Tendsto (fun h : ℝ => h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun h : ℝ => h ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact sq_pos_of_pos (show 0 < h from hh)

private theorem tendsto_sq_upper_cutoff :
    Tendsto (fun h : ℝ => 1 - (1 - h) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun h : ℝ => 1 - (1 - h) ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
    change 0 < 1 - (1 - h) ^ 2
    nlinarith [mul_pos hh.1 (show 0 < 2 - h by linarith [hh.2])]

private theorem fixedValue_square_zero_cons (w : List DeletionPoint)
    (hw : ∀ p ∈ w, p ≠ negOne) (hlast : w.getLast? = some one) :
    fixedValue (zero :: w) =
      2 * ((pullbackWords squareLetters w).map fun x =>
        (x.1 : ℝ) * fixedValue (zero :: x.2)).sum := by
  have hwne : w ≠ [] := by intro h; simp [h] at hlast
  have hsource : (zero :: w).getLast? ≠ some zero := by
    simp [List.getLast?_cons_of_ne_nil hwne, hlast]
  have hleft := tendsto_cutoffIntegral_fixedWord tendsto_sq_cutoff tendsto_sq_upper_cutoff
    (zero :: w) hsource (by simp)
  have he : Tendsto (fun h : ℝ => cutoffIntegral (h ^ 2) ((zero :: w).map fixedPole) ((1 - h) ^ 2))
      (𝓝[>] 0) (𝓝 (fixedValue (zero :: w))) := by simpa using hleft
  have hright := tendsto_list_sum_map (pullbackWords squareLetters w)
    (f := fun x h => (x.1 : ℝ) * cutoffIntegral h ((zero :: x.2).map fixedPole) (1 - h))
    (g := fun x => (x.1 : ℝ) * fixedValue (zero :: x.2)) (by
      intro x hx
      have hlen := mem_pullbackWords_length hx
      have hv : x.2 ≠ [] := by
        intro hz
        exact hwne (List.length_eq_zero_iff.mp (by simpa [hz] using hlen.symm))
      have hl : (zero :: x.2).getLast? ≠ some zero := by
        rcases squareWords_last hlast hx with h | h <;> simp [List.getLast?_cons_of_ne_nil hv, h]
      exact (tendsto_cutoffIntegral_fixedWord tendsto_id tendsto_id _ hl (by simp)).const_mul _)
  apply tendsto_nhds_unique he
  apply (hright.const_mul 2).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with h hh
  rw [cutoffIntegral_square_fixedWord hh.1 (by linarith [hh.2]) (by linarith [hh.1])]
  · simp only [pullbackWords, squareLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    rw [List.sum_map_mul_left]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · decide
    · exact hw p hp

/-- The real square distribution formula for admissible zero-one
words, including the empty word. -/
theorem fixedValue_eq_square_distribution (w : List DeletionPoint)
    (hw : w = [] ∨ admissibleFixedWord w) (hLetters : ∀ p ∈ w, p ≠ negOne) :
    fixedValue w =
      ((pullbackWords squareLetters w).map fun x => (x.1 : ℝ) * fixedValue x.2).sum := by
  rcases hw with rfl | hw
  · simp [pullbackWords]
  obtain ⟨p, q, rfl⟩ := List.exists_cons_of_ne_nil hw.1
  have hp : p = zero := by
    cases p
    · rfl
    · exact (hw.2.1 rfl).elim
    · exact (hLetters negOne List.mem_cons_self rfl).elim
  subst p
  have hq : q ≠ [] := by
    intro he
    subst q
    exact hw.2.2 rfl
  have hl : q.getLast? = some one := by
    rw [List.getLast?_eq_some_getLast hq]
    cases he : q.getLast hq
    · exact (hw.2.2 (by rw [List.getLast?_cons_of_ne_nil hq, List.getLast?_eq_some_getLast hq, he])).elim
    · rfl
    · exact (hLetters negOne (List.mem_cons_of_mem _ (he ▸ List.getLast_mem hq)) rfl).elim
  rw [fixedValue_square_zero_cons q (fun a ha => hLetters a (List.mem_cons_of_mem _ ha)) hl]
  simp only [pullbackWords, squareLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  rw [List.sum_map_mul_left]

open scoped Pointwise

/-- For a nonempty regularized word in zero and one, the value lies in
twice the Euler module in the word's weight. -/
theorem fixedValue_mem_twice_eulerModule {w : List DeletionPoint} (hw : w ≠ [])
    (hLetters : ∀ p ∈ w, p ≠ negOne) :
    fixedValue w ∈ (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length := by
  refine fixedValue_mem_of_admissible_membership (P := fun p => p ≠ negOne)
    (S := fun n => (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule n)
    ?_ hw hLetters
  intro u hu hU
  obtain ⟨p, v, rfl⟩ := List.exists_cons_of_ne_nil hu.1
  have hp : p = zero := by
    cases p
    · rfl
    · exact (hu.2.1 rfl).elim
    · exact (hU negOne List.mem_cons_self rfl).elim
  subst p
  have hv : v ≠ [] := by
    intro he
    subst v
    exact hu.2.2 rfl
  have hl : v.getLast? = some one := by
    rw [List.getLast?_eq_some_getLast hv]
    cases he : v.getLast hv
    · exact (hu.2.2 (by rw [List.getLast?_cons_of_ne_nil hv, List.getLast?_eq_some_getLast hv, he])).elim
    · rfl
    · exact (hU negOne (List.mem_cons_of_mem _ (he ▸ List.getLast_mem hv)) rfl).elim
  rw [fixedValue_square_zero_cons v (fun q hq => hU q (List.mem_cons_of_mem _ hq)) hl,
    Submodule.ideal_span_singleton_smul]
  let l := pullbackWords squareLetters v
  have hmem : (l.map fun x => (x.1 : ℝ) * fixedValue (zero :: x.2)).sum ∈ eulerModule (zero :: v).length := by
    have hterm (x : ℕ × List DeletionPoint) (hx : x ∈ l) :
        (x.1 : ℝ) * fixedValue (zero :: x.2) ∈ eulerModule (zero :: v).length := by
      have hlen := mem_pullbackWords_length hx
      have hm := fixedValue_mem_eulerModule (w := zero :: x.2) (by simp)
      rw [List.length_cons, hlen] at hm
      have hs := Submodule.smul_mem _ (x.1 : OddDenominator) hm
      change oddDenominatorToReal (x.1 : OddDenominator) * fixedValue (zero :: x.2) ∈ _ at hs
      rw [map_natCast] at hs
      exact hs
    clear_value l
    induction l with
    | nil => apply zero_mem
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_mem (hterm x List.mem_cons_self)
        (ih fun y hy => hterm y (List.mem_cons_of_mem _ hy))
  have hs := Submodule.smul_mem_pointwise_smul _ (2 : OddDenominator) _ hmem
  change oddDenominatorToReal (2 : OddDenominator) * _ ∈ _ at hs
  rw [map_ofNat] at hs
  exact hs

/-- In the first alphabet, a nonempty admissible word omitting minus one
has a constant logarithmic expansion at zero with an even coefficient. -/
theorem firstMovingValue_without_negative_logExpansion {w : MovingWord} (hw : w ≠ [])
    (hn : MovingLetter.A ∉ w) (hadm : firstMovingAdmissible w) :
    ∃ c ∈ (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length,
      HasLogExpansion (𝓝[>] (0 : ℝ)) Real.log (firstMovingValue w) (Polynomial.C c) := by
  let v := w.map firstFixedLetter
  refine ⟨fixedValue v, ?_, ?_⟩
  · have hm := fixedValue_mem_twice_eulerModule (w := v) (by simpa [v] using hw)
      (by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        cases q
        · decide
        · exact (hn hq).elim
        · decide)
    simpa [v] using hm
  · apply (HasLogExpansion.const (fixedValue v)).congr
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (firstMovingValue_without_negative w hn hadm hz).symm

end

end EulerFibonacci
