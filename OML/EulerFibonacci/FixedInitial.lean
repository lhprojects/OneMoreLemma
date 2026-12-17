import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OML.EulerFibonacci.FixedDifferential
import OML.EulerFibonacci.FixedDictionary

/-! # The initial logarithmic expansion of the fixed word functions -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology Polynomial Asymptotics
open PolylogDepth PolylogDepth.Absolute PolylogDepth.Ordinary PolylogDepth.Radial
open PolylogDepth.Ratios.Shuffle

private theorem accurate_list_sum {α : Type*} (l : List α) (f : α → ℝ → ℂ) (z : α → ℂ)
    (h : ∀ a ∈ l, Accurate (f a) (z a)) :
    Accurate (fun t => (l.map fun a => f a t).sum) (l.map z).sum := by
  induction l with
  | nil => exact Accurate.const 0
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Initial-end regularization preserves shuffle at each interior endpoint. -/
theorem fixedInteriorComplex_shuffle (u v : List DeletionPoint) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    shuffleSum (fun w => fixedInteriorComplex w x) u v =
      fixedInteriorComplex u x * fixedInteriorComplex v x := by
  have ha := accurate_list_sum (shuffles u v)
    (fun w t => raw intervalPath.γ (Real.exp (-t)) (fixedWord w) x)
    (fun w => fixedInteriorComplex w x) (fun w _ => fixedInterior_accurate w hx)
  have hb := (fixedInterior_accurate u hx).mul (fixedInterior_accurate v hx)
  apply ha.unique (hb.congr ?_)
  filter_upwards [Logarithms.near_source,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hx.1] with t ht he
  rw [raw_mul he.le (forms_of_allows (fixedWord_allows u) ht hx)
    (forms_of_allows (fixedWord_allows v) ht hx)]
  rw [fixedWord, fixedWord, ← PolylogDepth.Specialization.ShuffleBlock.map_shuffles]
  simp only [List.map_map, Function.comp_def, fixedWord]

theorem fixedInteriorComplex_replicate_zero (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    fixedInteriorComplex (List.replicate n .zero) x =
      (Real.log x : ℂ) ^ n / (n.factorial : ℂ) := by
  let P : ℂ[X] := C ((n.factorial : ℂ)⁻¹) * (C (Real.log x : ℂ) + X) ^ n
  have hp : P.eval 0 = (Real.log x : ℂ) ^ n / (n.factorial : ℂ) := by
    simp [P, div_eq_mul_inv, mul_comm]
  have ha : Accurate (fun t : ℝ => P.eval (t : ℂ)) (P.eval 0) :=
    ⟨P, rfl, by simpa only [sub_self] using Fast.zero⟩
  rw [← hp]
  apply (fixedInterior_accurate _ hx).unique (ha.congr ?_)
  filter_upwards [Logarithms.near_source,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hx.1] with t ht he
  let r := Real.exp (-t)
  have hk : Logarithms.primitive intervalPath 0 r x =
      (Real.log (x / r) : ℂ) := by
    unfold Logarithms.primitive
    rw [← integral_inv_of_pos ht.1 hx.1, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro z _
    change deriv (line 1) z / ((line 1) z - 0) = (↑(z⁻¹) : ℂ)
    simp [deriv_line, line, one_div]
  have hno (z : ℝ) (hz : z ∈ Icc r x) :
      intervalPath.γ z ≠ letterPole none := by
    change line 1 z ≠ 0
    simpa [line] using (ht.1.trans_le hz.1).ne'
  change P.eval (t : ℂ) = raw intervalPath.γ r (fixedWord (List.replicate n .zero)) x
  rw [show fixedWord (List.replicate n .zero) = List.replicate n none by simp [fixedWord, fixedLetter],
    Logarithms.raw_repeat none n ht.1.le he.le hx.2.le hno]
  change P.eval (t : ℂ) = (Logarithms.primitive intervalPath 0 r x) ^ n / _
  rw [hk, Real.log_div hx.1.ne' ht.1.ne', show Real.log r = -t from Real.log_exp _]
  simp [P, div_eq_mul_inv, mul_comm]

private theorem fixedInitialAccuracy_zero_run (n : ℕ) (hn : 0 < n) :
    Accurate (fun t => fixedInteriorComplex (List.replicate n .zero) (Real.exp (-t))) 0 := by
  let P : ℂ[X] := C ((n.factorial : ℂ)⁻¹) * (-X) ^ n
  have h : Accurate (fun t : ℝ => P.eval (t : ℂ)) 0 :=
    ⟨P, by simp [P, zero_pow hn.ne'], by simpa only [sub_self] using Fast.zero⟩
  apply h.congr
  filter_upwards [Logarithms.near_source] with t ht
  rw [fixedInteriorComplex_replicate_zero n ht, Real.log_exp]
  simp [P, div_eq_mul_inv, mul_comm]

private theorem fixedInitialAccuracy_end_nonzero {w : List DeletionPoint} (hw : w ≠ [])
    (hlast : w.getLast? ≠ some .zero) :
    Accurate (fun t => fixedInteriorComplex w (Real.exp (-t))) 0 := by
  have hEnds : EndsY (fixedWord w) := by
    intro he
    change (w.map fixedLetter).getLast? = some none at he
    rw [List.getLast?_map] at he
    obtain ⟨a, ha, he'⟩ := Option.mem_map.mp (show none ∈ (w.getLast?).map fixedLetter from he)
    cases a <;> simp [fixedLetter] at he'
    exact hlast ha
  obtain ⟨s, a, hcode⟩ := exists_code hEnds rfl rfl
  have ha (i : Fin (depth (fixedWord w))) : ‖ratio 1 (a i)‖ ≤ 1 := by
    have hm : some (a i) ∈ fixedWord w :=
      hcode ▸ (mem_code.mpr ⟨i, rfl⟩)
    have h := fixedWord_allows w (a i) hm
    rw [interval_labels] at h
    rcases (by simpa using h : a i = 1 ∨ a i = -1) with hi | hi <;>
      simp [hi, ratio, letterPole]
  have hE := expansion (b := 1) one_ne_zero s.val a s.property.1 ha
  obtain ⟨M, hM, hbound⟩ := hE.bound (r := 1 / 2) (by norm_num) (by norm_num)
  have hne : code s.val a ≠ [] := by
    rw [hcode]
    simpa [fixedWord] using hw
  have hle (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) : ‖fixedInteriorComplex w x‖ ≤ M * x := by
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
    have hlim := hE.limit hx'.1 hx'.2
    have hc := (fixedInterior_accurate w hx').constant
    rw [← hcode] at hc
    have hxv := hc.unique (LogConstant.of_limit (hlim.comp initial_limit))
    rw [hxv]
    apply le_of_tendsto hlim.norm
    filter_upwards [Ioo_mem_nhdsGT hx.1] with u hu
    exact (hbound hu.1 hu.2.le hx.2).2 hne
  refine ⟨0, by simp, ?_⟩
  have hh : Fast (fun t => fixedInteriorComplex w (Real.exp (-t))) := by
    refine ⟨1, one_pos, isBigO_iff.mpr ⟨M, ?_⟩⟩
    filter_upwards [initial_limit.eventually
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
    simpa only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using hle _ ⟨ht.1, ht.2.le⟩
  exact hh.congr (.of_forall fun t => by simp)

private theorem fixedInitialAccuracy_of_reversed_run
    (p : List DeletionPoint) (a : DeletionPoint) (ha : a ≠ .zero) (q : List DeletionPoint)
    (hp : ∀ b ∈ p, b = .zero) :
    Accurate (fun t => fixedInteriorComplex (p ++ a :: q).reverse (Real.exp (-t))) 0 := by
  induction p using WellFounded.induction (measure (List.length (α := DeletionPoint))).wf
      generalizing q with
  | h p ih =>
    by_cases hnil : p = []
    · subst p
      apply fixedInitialAccuracy_end_nonzero
      · simp
      · simp [ha]
    have hn : 0 < p.length := List.length_pos_iff.mpr hnil
    have hrep := List.eq_replicate_of_mem hp
    have hp' : Accurate (fun t => fixedInteriorComplex p.reverse (Real.exp (-t))) 0 := by
      conv in p.reverse => rw [hrep, List.reverse_replicate]
      exact fixedInitialAccuracy_zero_run _ hn
    have hq' := fixedInitialAccuracy_end_nonzero
      (w := (a :: q).reverse) (by simp) (by simp [ha])
    have htail := accurate_list_sum (shuffles p (a :: q)).tail
      (fun w t => fixedInteriorComplex w.reverse (Real.exp (-t))) (fun _ => 0) (by
        intro w hw
        obtain ⟨r, s, hr, hlt, rfl⟩ := PolylogDepth.Specialization.ShuffleBlock.shorter hw
        exact ih r hlt s (fun b hb => hp b (hr.subset hb)))
    have hh := (hp'.mul hq').sub htail
    simp only [zero_mul, List.map_const', List.sum_replicate, nsmul_zero, sub_zero] at hh
    apply hh.congr
    filter_upwards [Logarithms.near_source] with t ht
    have he := shuffleSum_reverse (fun w => fixedInteriorComplex w (Real.exp (-t))) p (a :: q)
    rw [fixedInteriorComplex_shuffle _ _ ht, shuffleSum, shuffles_head, List.map_cons,
      List.sum_cons] at he
    rw [← he]
    ring

private theorem fixedInitialAccuracy_nonempty {w : List DeletionPoint} (hw : w ≠ []) :
    Accurate (fun t => fixedInteriorComplex w (Real.exp (-t))) 0 := by
  by_cases hp : ∀ a ∈ w, a = .zero
  · have hn := List.length_pos_iff.mpr hw
    conv in w => rw [List.eq_replicate_of_mem hp]
    exact fixedInitialAccuracy_zero_run _ hn
  · obtain ⟨p, a, q, hp, ha, he⟩ := split_initial_run (x := .zero) (w := w.reverse)
      (by simpa using not_forall.mp hp)
    have h := fixedInitialAccuracy_of_reversed_run p a ha q hp
    rw [← he, List.reverse_reverse] at h
    exact h

/-- At the lower endpoint the initial logarithmic constant is one for the
empty word and zero for every nonempty word. -/
theorem fixedInterior_lower_expansion (w : List DeletionPoint) :
    ∃ p : ℝ[X], p.coeff 0 = (if w = [] then 1 else 0) ∧
      HasLogExpansion (𝓝[>] 0) Real.log (fixedInterior w) p := by
  by_cases hw : w = []
  · subst w
    refine ⟨C 1, by simp, (HasLogExpansion.const 1).congr ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (fixedInterior_nil hx).symm
  obtain ⟨P, hP0, hP⟩ := (fixedInitialAccuracy_nonempty hw).constant.1
  have hl : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨P.comp (-X), ?_, ?_⟩
  · simp [coeff_zero_eq_eval_zero, eval_comp, hP0, hw]
  · have h := hP.comp hl
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    simp [fixedInterior, Real.exp_log hx, eval_comp]

end

end EulerFibonacci
