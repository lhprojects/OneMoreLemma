import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OML.EulerFibonacci.MovingKernels
import OML.EulerFibonacci.FixedIntegral
import OML.PolylogDepth.SpecializationAdjacent

/-! # Finite cutoffs for the two real moving alphabets -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology MovingLetter
open intervalIntegral

/-- An iterated integral on a finite interval, with the outermost pole first. -/
def cutoffIntegral (a : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 1
  | p :: w, b => ∫ t in a..b, (t - p)⁻¹ * cutoffIntegral a w t

theorem continuousOn_cutoffIntegral {a b : ℝ} (w : List ℝ)
    (h : ∀ p ∈ w, p ∉ uIcc a b) :
    ContinuousOn (cutoffIntegral a w) (uIcc a b) := by
  induction w with
  | nil => exact continuousOn_const
  | cons p w ih =>
    have hw := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hkernel : ContinuousOn (fun t : ℝ => (t - p)⁻¹ * cutoffIntegral a w t) (uIcc a b) :=
      ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ => p)).continuousOn.inv₀
        (fun t ht hzero => by
          have he : t = p := sub_eq_zero.mp hzero
          exact h p List.mem_cons_self (he ▸ ht))).mul hw
    exact continuousOn_primitive_interval' hkernel.intervalIntegrable left_mem_uIcc

/-- Scaling the variable and all the poles by the same nonzero factor. -/
theorem cutoffIntegral_scale (c : ℝ) (hc : c ≠ 0) (a b : ℝ) (w : List ℝ) :
    cutoffIntegral (c * a) (w.map (c * ·)) (c * b) = cutoffIntegral a w b := by
  induction w generalizing b with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, cutoffIntegral]
    rw [← smul_integral_comp_mul_left _ c, smul_eq_mul, ← integral_const_mul]
    apply integral_congr
    intro t _
    dsimp only
    rw [ih, ← mul_sub, mul_inv_rev]
    calc
      c * (((t - p)⁻¹ * c⁻¹) * cutoffIntegral a w t) =
          (c * c⁻¹) * ((t - p)⁻¹ * cutoffIntegral a w t) := by ring
      _ = _ := by simp [hc]

/-- At fixed cutoff, the paper scales the endpoints to (h) and (1-h). -/
theorem cutoffIntegral_scale_to_unit (coordinate : MovingLetter → ℝ → ℝ)
    (u : MovingWord) {z : ℝ} (hz : z ≠ 0) (h : ℝ) :
    cutoffIntegral (z * h) (u.map (fun p => coordinate p z)) (z * (1 - h)) =
      cutoffIntegral h (u.map (fun p => coordinate p z / z)) (1 - h) := by
  have he := cutoffIntegral_scale z hz h (1 - h)
    (u.map (fun p => coordinate p z / z))
  rw [List.map_map] at he
  have hf (p : MovingLetter) : z * (coordinate p z / z) = coordinate p z := by
    field_simp
  simpa only [Function.comp_def, hf] using he

/-- A word can approach the endpoints in the first alphabet if it avoids
the upper pole at the front and the lower pole at the back. -/
def firstMovingAdmissible (w : MovingWord) : Prop :=
  w.head? ≠ some D ∧ w.getLast? ≠ some X

/-- In the squared alphabet only the lower-end restriction is needed. -/
def squaredMovingAdmissible (w : MovingWord) : Prop := w.getLast? ≠ some X

/-- The two iterated integrals with a finite symmetric cutoff on the scaled interval. -/
def firstMovingCutoff (u : MovingWord) (z h : ℝ) : ℝ :=
  cutoffIntegral h (u.map (fun p => firstCoordinate p z / z)) (1 - h)

def squaredMovingCutoff (u : MovingWord) (z h : ℝ) : ℝ :=
  cutoffIntegral h (u.map (fun p => squaredCoordinate p z / z)) (1 - h)

/-- The first moving integral as the limit of its scaled cutoffs. -/
def firstMovingValue (u : MovingWord) (z : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (firstMovingCutoff u z)

/-- The squared moving integral as the limit of its scaled cutoffs. -/
def squaredMovingValue (u : MovingWord) (z : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (squaredMovingCutoff u z)

theorem firstMovingCutoff_eq_unscaled (u : MovingWord) {z : ℝ} (hz : 0 < z) (h : ℝ) :
    firstMovingCutoff u z h =
      cutoffIntegral (z * h) (u.map (fun p => firstCoordinate p z)) (z * (1 - h)) :=
  (cutoffIntegral_scale_to_unit firstCoordinate u hz.ne' h).symm

theorem squaredMovingCutoff_eq_unscaled (u : MovingWord) {z : ℝ} (hz : 0 < z) (h : ℝ) :
    squaredMovingCutoff u z h =
      cutoffIntegral (z * h) (u.map (fun p => squaredCoordinate p z)) (z * (1 - h)) :=
  (cutoffIntegral_scale_to_unit squaredCoordinate u hz.ne' h).symm

/-- Real cutoffs at fixed poles compute the real iterated integrals used
in the fixed-word dictionary. -/
theorem cutoffIntegral_fixedWord (w : List DeletionPoint) (a b : ℝ) :
    (cutoffIntegral a (w.map fixedPole) b : ℂ) =
      PolylogDepth.raw PolylogDepth.Ordinary.intervalPath.γ a (fixedWord w) b := by
  open PolylogDepth PolylogDepth.Radial PolylogDepth.Ordinary in
  induction w generalizing b with
  | nil => simp [cutoffIntegral, fixedWord, raw]
  | cons q w ih =>
    change ((∫ t in a..b, (t - fixedPole q)⁻¹ * cutoffIntegral a (w.map fixedPole) t : ℝ) : ℂ) =
      raw (line 1) a (fixedLetter q :: fixedWord w) b
    rw [← intervalIntegral.integral_ofReal, raw]
    apply integral_congr
    intro t _
    have ht := ih t
    change _ = raw (line 1) a (fixedWord w) t at ht
    simp [deriv_line, line, fixedLetter_coordinates, ← ht, one_div]

/-- At admissible fixed words, simultaneous or independent cuts give the
fixed numerical value without endpoint regularization corrections. -/
theorem tendsto_cutoffIntegral_fixedWord {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) (w : List DeletionPoint)
    (hlast : w.getLast? ≠ some .zero) (hhead : w.head? ≠ some .one) :
    Tendsto (fun i => cutoffIntegral (a i) (w.map fixedPole) (1 - b i)) l
      (𝓝 (fixedValue w)) := by
  open PolylogDepth PolylogDepth.Ordinary in
  have ha' := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp ha
  have hb' := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hb
  have hc := Specialization.adjacent_limit ha' hb' (fixedWord_allows w)
    (by
      intro c hc
      rw [fixedWord, List.getLast?_map] at hc
      obtain ⟨q, hq, rfl⟩ := Option.mem_map.mp hc
      cases q
      · exact (hlast hq).elim
      · simp [fixedLetter, letterPole]
      · simp [fixedLetter, letterPole])
    (by
      intro c hc
      rw [fixedWord, List.head?_map] at hc
      obtain ⟨q, hq, rfl⟩ := Option.mem_map.mp hc
      change (1 : ℂ) ≠ letterPole (fixedLetter q)
      cases q
      · simp [fixedLetter, letterPole]
      · exact (hhead hq).elim
      · norm_num [fixedLetter, letterPole])
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  apply hr.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin, hb.eventually self_mem_nhdsWithin] with i hi hj
  change 0 < a i at hi
  change 0 < b i at hj
  simp only [Function.comp_def, neg_neg, Real.exp_log hi, Real.exp_log hj,
    ← cutoffIntegral_fixedWord, Complex.ofReal_re]

/-- For an initial-admissible fixed word the lower cutoff can tend to zero
while the upper endpoint tends to any interior point. -/
theorem tendsto_cutoffIntegral_fixedInterior {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) {x : ℝ} (hb : Tendsto b l (𝓝 x))
    (hx : x ∈ Ioo (0 : ℝ) 1) (w : List DeletionPoint) (hlast : w.getLast? ≠ some .zero) :
    Tendsto (fun i => cutoffIntegral (a i) (w.map fixedPole) (b i)) l
      (𝓝 (fixedInterior w x)) := by
  open PolylogDepth PolylogDepth.Ordinary PolylogDepth.Absolute in
  let d := (x + 1) / 2
  have hd : d ∈ Ioo (0 : ℝ) 1 := by
    dsimp [d]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxd : x < d := by dsimp [d]; linarith [hx.2]
  let W := fixedWord w
  have hW : intervalPath.allows W := fixedWord_allows w
  have hWlast (q : Option Pole) (hq : q ∈ W.getLast?) : (0 : ℂ) ≠ letterPole q := by
    change q ∈ (w.map fixedLetter).getLast? at hq
    rw [List.getLast?_map] at hq
    obtain ⟨p, hp, rfl⟩ := Option.mem_map.mp hq
    cases p
    · exact (hlast hp).elim
    · simp [fixedLetter, letterPole]
    · simp [fixedLetter, letterPole]
  have hFast := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp ha
  have hleft (n : ℕ) :
      Tendsto (fun i => raw intervalPath.γ (a i) (W.drop n) x) l
        (𝓝 (firstSeries intervalPath x hx (W.drop n))) := by
    have hAllow : intervalPath.allows (W.drop n) :=
      fun q hq => hW q (List.mem_of_mem_drop hq)
    have hLast (q : Option Pole) (hq : q ∈ (W.drop n).getLast?) : (0 : ℂ) ≠ letterPole q := by
      obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.mp hq
      apply hWlast
      exact List.getLast?_eq_some_iff.mpr ⟨W.take n ++ v, by rw [List.append_assoc, ← hv, List.take_append_drop]⟩
    refine ((Specialization.near_left_limit hx hAllow hLast).comp hFast).congr' ?_
    filter_upwards [ha.eventually self_mem_nhdsWithin] with i hi
    change 0 < a i at hi
    simp [Function.comp_def, Real.exp_log hi]
  have hright (n : ℕ) :
      Tendsto (fun i => raw intervalPath.γ x (W.take n) (b i)) l
        (𝓝 (raw intervalPath.γ x (W.take n) x)) := by
    have hAllow : intervalPath.allows (W.take n) :=
      fun q hq => hW q (List.mem_of_mem_take hq)
    have hc := (raw_continuous hAllow hx).continuousAt (isOpen_Ioo.mem_nhds hx)
    exact hc.tendsto.comp hb
  have hsum := tendsto_finsetSum (Finset.range (W.length + 1))
    (fun n _ => (hright n).mul (hleft n))
  rw [Finset.sum_eq_single 0] at hsum
  rotate_left
  · intro n hn hn₀
    rw [PathClasses.raw_self, ite_eq_right, zero_mul]
    intro he
    have hlen := congrArg List.length he
    simp only [List.length_take, List.length_nil] at hlen
    have hn' := Finset.mem_range.mp hn
    omega
  · simp
  simp only [List.take_zero, List.drop_zero, raw, one_mul] at hsum
  have hCoefficient : firstSeries intervalPath x hx W = fixedInteriorComplex w x := by
    unfold firstSeries
    split
    · rename_i h
      exact (Classical.choose_spec (initial_part h hx)).unique (fixedInterior_accurate w hx)
    · contradiction
  rw [hCoefficient] at hsum
  have hs : Tendsto (fun i => raw intervalPath.γ (a i) W (b i)) l (𝓝 (fixedInteriorComplex w x)) := by
    apply hsum.congr'
    have hnearA : ∀ᶠ i in l, a i ∈ Ioo (0 : ℝ) x :=
      ha.eventually (Ioo_mem_nhdsGT hx.1)
    have hnearB : ∀ᶠ i in l, b i ∈ Ioo (x/2) d :=
      hb.eventually (Ioo_mem_nhds (by linarith [hx.1]) hxd)
    have hbelow : ∀ᶠ i in l, a i < x / 2 :=
      ha.eventually (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < x / 2 by linarith [hx.1])) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, t < x / 2)
    filter_upwards [hnearA, hnearB, hbelow] with i hi hj hij
    have hai : Inside (a i) := ⟨hi.1, hi.2.trans hx.2⟩
    have hd' : a i ≤ d := hi.2.le.trans hxd.le
    have hxi : x ∈ uIcc (a i) d := by
      rw [uIcc_of_le hd']
      exact ⟨hi.2.le, hxd.le⟩
    have hbi : b i ∈ uIcc (a i) d := by
      rw [uIcc_of_le hd']
      exact ⟨hij.le.trans hj.1.le, hj.2.le⟩
    have hjoin := Angular.iter_join (ω := fun q t => deriv intervalPath.γ t /
      (intervalPath.γ t - letterPole q)) (forms_of_allows hW hai hd) hxi hbi
    simp only [Angular.iter_raw, cuts_concat, Action.concat] at hjoin
    exact hjoin.symm
  have h := Complex.continuous_re.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, W, ← cutoffIntegral_fixedWord, Complex.ofReal_re, fixedInterior] using h

/-- Specializing the first alphabet at one identifies the endpoint pole with one. -/
def firstFixedLetter : MovingLetter → DeletionPoint
  | X => .zero
  | A => .negOne
  | D => .one

/-- If the pole minus one is absent, scaling makes the first-alphabet integral
independent of the moving endpoint, already at finite cutoff. -/
theorem firstMovingCutoff_without_negative (w : MovingWord) (hw : A ∉ w)
    {z : ℝ} (hz : 0 < z) (h : ℝ) :
    firstMovingCutoff w z h =
      cutoffIntegral h ((w.map firstFixedLetter).map fixedPole) (1 - h) := by
  unfold firstMovingCutoff
  rw [List.map_map]
  apply congrArg (fun u => cutoffIntegral h u (1 - h))
  apply List.map_congr_left
  intro p hp
  cases p
  · simp [firstCoordinate, firstFixedLetter, fixedPole]
  · exact (hw hp).elim
  · simp [firstCoordinate, firstFixedLetter, fixedPole, hz.ne']

theorem tendsto_firstMovingCutoff_without_negative (w : MovingWord)
    (hw : A ∉ w) (hadm : firstMovingAdmissible w) {z : ℝ} (hz : 0 < z) :
    Tendsto (firstMovingCutoff w z) (𝓝[>] 0) (𝓝 (fixedValue (w.map firstFixedLetter))) := by
  have hlast : (w.map firstFixedLetter).getLast? ≠ some .zero := by
    rw [List.getLast?_map]
    intro he
    obtain ⟨p, hp, hq⟩ := Option.mem_map.mp (show .zero ∈ w.getLast?.map firstFixedLetter from he)
    cases p
    · exact hadm.2 hp
    · simp [firstFixedLetter] at hq
    · simp [firstFixedLetter] at hq
  have hhead : (w.map firstFixedLetter).head? ≠ some .one := by
    rw [List.head?_map]
    intro he
    obtain ⟨p, hp, hq⟩ := Option.mem_map.mp (show .one ∈ w.head?.map firstFixedLetter from he)
    cases p
    · simp [firstFixedLetter] at hq
    · simp [firstFixedLetter] at hq
    · exact hadm.1 hp
  exact (tendsto_cutoffIntegral_fixedWord tendsto_id tendsto_id _ hlast hhead).congr
    (fun h => (firstMovingCutoff_without_negative w hw hz h).symm)

theorem firstMovingValue_without_negative (w : MovingWord) (hw : A ∉ w)
    (hadm : firstMovingAdmissible w) {z : ℝ} (hz : 0 < z) :
    firstMovingValue w z = fixedValue (w.map firstFixedLetter) :=
  (tendsto_firstMovingCutoff_without_negative w hw hadm hz).limUnder_eq

end

end EulerFibonacci
