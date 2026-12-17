module

public import OML.PolylogDepth.SpecializationScalePath
public import OML.PolylogDepth.RatiosReparam

/-!
# Translation and cancellation of the auxiliary branch

For a word with no X the original source is regular. The ordinary
integral starting there gives the source constant term. At the translated
source the auxiliary path therefore cancels by signed reversal.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Absolute Action PathClasses Logarithms Filter Set
open scoped Classical Topology Interval

variable {p q r : PathData} {w : Word} {c : ℝ}

theorem coefficient_right_inverse (p : PathData) :
    concat (coefficient p) (reversal (coefficient p)) = basis [] :=
  reversal_right_inverse (group_like p)

theorem composite_of_common_start (hc : Inside c)
    (h : Agree w (firstSeries q c hc) (coefficient r)) :
    composite coefficient q r w = lastSeries q c hc w := by
  change concat (coefficient q) (reversal (coefficient r)) w = _
  rw [composition q hc, concat_assoc]
  have he := (Agree.refl w (lastSeries q c hc)).concat
    (h.concat (Agree.refl w (reversal (coefficient r))))
  simpa only [coefficient_right_inverse, concat_unit] using he w (List.Subset.refl _)

/-- Continuity at the lower limit follows by solving the cut identity
for its full prefix. Every shorter prefix has a vanishing suffix factor. -/
theorem lower_limit (hc : Inside c) (hf : Ratios.Shuffle.Forms p.γ 0 c w) :
    Tendsto (fun t => raw p.γ (Real.exp (-t)) w c) atTop (𝓝 (raw p.γ 0 w c)) := by
  induction n : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    let F (i : ℕ) (t : ℝ) :=
      raw p.γ (Real.exp (-t)) (w.take i) c * raw p.γ 0 (w.drop i) (Real.exp (-t))
    have hz (i : ℕ) (hi : i ∈ Finset.range w.length) : Tendsto (F i) atTop (𝓝 0) := by
      have hl := Finset.mem_range.mp hi
      have h₁ := ih (w.take i).length (by
        rw [← n, List.length_take]
        exact lt_of_le_of_lt (min_le_left ..) hl) (w := w.take i)
        (fun _ ha => hf _ (List.mem_of_mem_take ha)) rfl
      have hm : Tendsto (fun t => Real.exp (-t)) atTop (𝓝[Set.uIcc 0 c] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero, ?_⟩
        filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hc.1] with t ht
        exact mem_uIcc.mpr (.inl ⟨(Real.exp_pos _).le, ht.le⟩)
      have hd : Ratios.Shuffle.Forms p.γ 0 c (w.drop i) :=
        fun _ ha => hf _ (List.mem_of_mem_drop ha)
      have h₂ := (raw_cont hd left_mem_uIcc 0 left_mem_uIcc).tendsto.comp hm
      have hn : w.drop i ≠ [] := fun he => hl.not_ge (List.drop_eq_nil_iff.mp he)
      rw [raw_self, ite_eq_right hn] at h₂
      simpa only [F, Function.comp_apply, mul_zero] using h₁.mul h₂
    have H := (tendsto_finsetSum _ hz).const_sub (raw p.γ 0 w c)
    simp only [Finset.sum_const_zero, sub_zero] at H
    refine H.congr' ?_
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hc.1] with t ht
    have h := raw_join hf (mem_uIcc.mpr (.inl ⟨(Real.exp_pos (-t)).le, ht.le⟩))
    rw [cuts_concat (fun v => raw p.γ (Real.exp (-t)) v c)
      (fun v => raw p.γ 0 v (Real.exp (-t))), concat, Finset.sum_range_succ,
      List.take_length, List.drop_length, raw, mul_one] at h
    exact sub_eq_of_eq_add' h

theorem forms_from_zero (hp : p.allows w) (hw : none ∉ w) (ht : Inside c) :
    Ratios.Shuffle.Forms p.γ 0 c w := by
  intro x hx
  apply form_integrable
  · rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc le_rfl ht.2.le
  rw [uIcc_of_le ht.1.le]
  intro s hs
  rcases hs.1.eq_or_lt with he | he
  · subst s
    rw [p.source]
    cases x with
    | none => exact (hw hx).elim
    | some a => exact (Radial.pole_ne a).symm
  exact safe_of_mem hp hx s ⟨he,hs.2.trans_lt ht.2⟩

theorem source_regular (hp : p.allows w) (hw : none ∉ w) :
    LogConstant (fun t => raw p.γ 0 w (1 - Real.exp (-t))) (coefficient p w) := by
  obtain ⟨F, hF, ha, hb⟩ := has_coefficient hp
  have h : LogConstant (fun t => F (1 - Real.exp (-t))) (coefficient p w) := by
    by_cases h : p.puncture
    · exact ha h
    · exact .of_limit (hb h)
  apply h.congr
  filter_upwards [near_target] with t ht
  apply (hF _ ht).unique
  exact .of_limit (lower_limit ht (forms_from_zero hp hw ht))

theorem last_constant (hq : q.allows w) (hc : Inside c) :
    LogConstant (fun t => raw q.γ c w (1 - Real.exp (-t))) (lastSeries q c hc w) := by
  rw [lastSeries, dite_eq_left hq]
  have h := (Classical.choose_spec (final_part hq hc)).constant
  by_cases he : q.puncture
  · simpa only [endCut, ite_eq_left he] using h
  have heq : (fun t => raw q.γ c w (endCut q t)) = fun _ => raw q.γ c w 1 := by simp [endCut, he]
  rw [(h.congr (EventuallyEq.of_eq heq)).unique (.of_limit tendsto_const_nhds)]
  exact .of_limit (raw_ordinary_from hc hq he)

theorem translate_letter (a : Pole) (x : Option Pole) :
    letterPole (translate a x) = letterPole x - letterPole (some a) := by
  unfold translate
  dsimp only
  split
  · rename_i h
    cases x <;> simp [letterPole] at h ⊢
    · rw [sub_eq_zero.mp h, sub_self]
  · cases x <;> simp [letterPole]

theorem raw_translate {γ η : ℝ → ℂ} {u v : ℝ} (a : Pole) (huv : u ≤ v)
    (h : EqOn η (fun t => γ t - letterPole (some a)) (Icc u v)) (w : Word) :
    raw η u (w.map (translate a)) v = raw γ u w v := by
  induction w generalizing v with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, raw, raw]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ v := by simp [MeasureTheory.ae_iff]
    filter_upwards [hn] with t ht ht'
    rw [uIoc_of_le huv] at ht'
    have hg : η =ᶠ[𝓝 t] (fun s => γ s - letterPole (some a)) :=
      eventually_of_mem (Icc_mem_nhds ht'.1 (lt_of_le_of_ne ht'.2 ht)) fun _ hs => h hs
    rw [hg.deriv_eq, deriv_sub_const, h ⟨ht'.1.le, ht'.2⟩, translate_letter,
      sub_sub_sub_cancel_right, ih ht'.1.le (h.mono (Icc_subset_Icc le_rfl ht'.2))]

theorem first_stationary (hr : r.allows w) (hc : Inside c) (ho : ¬r.puncture)
    (h : EqOn r.γ (fun _ => r.γ c) (Icc c 1)) :
    Agree w (firstSeries r c hc) (coefficient r) := by
  have he : Agree w (lastSeries r c hc) (basis []) := by
    intro v hv
    have hr' := allows_subset hr hv
    rw [lastSeries, dite_eq_left hr']
    have hh := Classical.choose_spec (final_part hr' hc)
    have heq : (fun t => raw r.γ c v (endCut r t)) = fun _ => raw r.γ c v 1 := by simp [endCut, ho]
    rw [(hh.congr (EventuallyEq.of_eq heq)).unique (Accurate.const _)]
    have hs := segment_of_allows hr' hc.1 hc.2.le le_rfl (fun h => (ho h).elim)
    have h₀ := hs.restrict le_rfl (le_refl c) hc.2.le
    obtain ⟨D,hD⟩ := exists_disk (hs.safe c (left_mem_Icc.mpr hc.2.le))
    have hm : MapsTo r.γ (Icc c 1) (disk D.val) := fun _ ht => (h ht).symm ▸ hD
    have hd := raw_eq_in_disk D.property hs h₀ hm
      (hm.mono_left (Icc_subset_Icc le_rfl hc.2.le)) rfl (h (right_mem_Icc.mpr hc.2.le))
    exact hd.trans (raw_self _ _ _)
  rw [composition r hc]
  intro v hv
  simpa only [unit_concat] using (he.concat (Agree.refl w (firstSeries r c hc)) v hv).symm

/-- The two paths share their initial segment to the translated ordinary
source. The first ray of the original path is traversed twice as fast,
so its original parameter is recovered by the second cut. -/
structure Translation (p q r : PathData) (a : Pole) (w : Word) where
  c : ℝ
  pos : 0 < c
  small : 2*c < 1
  left : q.allows (w.map (translate a))
  right : r.allows (w.map (translate a))
  ordinary : ¬r.puncture
  common : EqOn q.γ r.γ (Icc 0 c)
  stationary : EqOn r.γ (fun _ => r.γ c) (Icc c 1)
  ray : EqOn p.γ (fun t => (t : ℂ)) (Icc 0 (2*c))
  bridge : EqOn q.γ (fun t => ((2*(t-c) : ℝ) : ℂ) - letterPole (some a)) (Icc c (2*c))
  tail : EqOn q.γ (fun t => p.γ t - letterPole (some a)) (Icc (2*c) 1)

variable {a : Pole}

theorem Translation.inside (h : Translation p q r a w) : Inside h.c :=
  ⟨h.pos, by linarith [h.pos, h.small]⟩

theorem Translation.bridge_eq (h : Translation p q r a w) (v : Word) :
    raw q.γ h.c (v.map (translate a)) (2*h.c) = raw p.γ 0 v (2*h.c) := by
  let φ : ℝ → ℝ := fun t => 2 * (t - h.c)
  have he : EqOn q.γ (fun t => (Radial.line 1 ∘ φ) t - letterPole (some a))
      (Icc h.c (2*h.c)) := by simpa [Radial.line, φ] using h.bridge
  have hl : h.c ≤ 2*h.c := by linarith [h.pos]
  rw [raw_translate a hl he]
  have hm : StrictMono φ := fun x y hxy => by dsimp [φ]; linarith
  rw [Ratios.raw_reparam (show Continuous φ by unfold φ; fun_prop) hm 0
    (by intro x _; unfold φ; fun_prop) _ _ hl,
    show φ h.c = 0 by simp [φ], show φ (2*h.c) = 2*h.c by dsimp [φ]; ring]
  simpa [multiplier] using raw_dilate (γ := p.γ) (η := Radial.line 1) 1
    (show 0 ≤ 2*h.c by linarith [h.pos]) (by intro t ht; simp [Radial.line, multiplier, h.ray ht]) v

theorem Translation.factor (h : Translation p q r a w) (hp : p.allows w) (hw : none ∉ w) :
    coefficient p w = composite coefficient q r (w.map (translate a)) := by
  have he := (first_agree h.left h.right h.inside h.common).trans
    (first_stationary h.right h.inside h.ordinary h.stationary)
  rw [composite_of_common_start h.inside he]
  refine ((source_regular hp hw).congr ?_).unique (last_constant h.left h.inside)
  filter_upwards [near_target, Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
    (sub_pos.mpr h.small)] with t ht ht'
  let y := 1 - Real.exp (-t)
  have hy : 2*h.c ≤ y := by unfold y; linarith
  have hf := forms_from_zero hp hw ht
  have hf' := forms_of_allows h.left h.inside ht
  rw [raw_join hf (mem_uIcc.mpr (.inl ⟨by linarith [h.pos],hy⟩)),
      raw_join hf' (mem_uIcc.mpr (.inl ⟨by linarith [h.pos],hy⟩))]
  rw [cuts_concat (fun v => raw p.γ (2*h.c) v y) (fun v => raw p.γ 0 v (2*h.c)),
      cuts_concat (fun v => raw q.γ (2*h.c) v y) (fun v => raw q.γ h.c v (2*h.c)),
      concat, concat, List.length_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [← List.map_take, ← List.map_drop, h.bridge_eq,
      raw_translate a hy (h.tail.mono (Icc_subset_Icc le_rfl ht.2.le))]

end PolylogDepth.Specialization
