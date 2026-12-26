import OML.HaiWalsh.SpectralProfileGains

/-! Integrating the isolated local pivot comparisons over the manuscript's frequency profiles. -/

namespace HaiWalsh

open Real Set MeasureTheory

private theorem slot_endpoints {k : ℕ} (hk : k ∈ spectralEmbeddings)
    {I : SpectralOrderInterval} (hI : I ∈ spectralOrderProfile k) :
    (0 : ℝ) < I.lower ∧ (I.lower : ℝ) ≤ I.upper := by
  simp [spectralEmbeddings] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp [spectralOrderProfile] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> norm_num
  all_goals
    simp [spectralOrderProfile] at hI
    subst I
    norm_num

/-- At each frequency the ordinary gain uses the shape for the slot order. -/
noncomputable def spectralSlotGain (I : SpectralOrderInterval) (f : ℝ) : ℝ :=
  if I.order = 1 then spectralGainOne f else spectralGainTwo f

/-- The order-one slots do not use the first-coefficient budget. -/
def spectralSlotBudget (I : SpectralOrderInterval) (B : ℝ) : ℝ :=
  if I.order = 1 then 0 else B

/-- The pivot integral against (df/f^2) of each marked frequency interval. -/
noncomputable def spectralIntegratedPivot (pivot : ℕ → ℝ → ℝ) : ℝ :=
  ∑ k ∈ spectralEmbeddings, ((spectralOrderProfile k).map (fun I =>
    ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot k f/f^2)).sum

theorem spectral_slot_integral_le {I : SpectralOrderInterval}
    (hlo : (0 : ℝ) < I.lower) (hab : (I.lower : ℝ) ≤ I.upper) {c B : ℝ}
    (gain pivot : ℝ → ℝ) (hgCont : Continuous gain)
    (hi : IntervalIntegrable (fun f => pivot f/f^2) volume I.lower I.upper)
    (hlower : ∀ f ∈ Icc (I.lower : ℝ) (I.upper : ℝ), c/2*gain f-B ≤ pivot f) :
    c/2*(∫ f in (I.lower : ℝ)..(I.upper : ℝ), gain f/f^2) -
      B*(I.reciprocalLength : ℝ) ≤ ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot f/f^2 := by
  let G := fun f : ℝ => gain f/f^2
  let U := fun f : ℝ => (1 : ℝ)/f^2
  have hn (f : ℝ) (hf : f ∈ uIcc (I.lower : ℝ) I.upper) : f^2 ≠ 0 := by
    rw [uIcc_of_le hab] at hf
    exact pow_ne_zero 2 (hlo.trans_le hf.1).ne'
  have hg : IntervalIntegrable G volume I.lower I.upper :=
    (hgCont.continuousOn.div (continuous_id.pow 2).continuousOn hn).intervalIntegrable
  have hu : IntervalIntegrable U volume I.lower I.upper :=
    (continuous_const.continuousOn.div (continuous_id.pow 2).continuousOn hn).intervalIntegrable
  have hI := intervalIntegral.integral_mono_on hab
    ((hg.const_mul (c/2)).sub (hu.const_mul B)) hi (fun f hf => by
      change c/2*(gain f/f^2)-B*(1/f^2) ≤ pivot f/f^2
      have h := div_le_div_of_nonneg_right (hlower f hf) (sq_nonneg f)
      convert h using 1
      ring)
  rw [intervalIntegral.integral_sub (hg.const_mul _) (hu.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  have hU : (∫ f in (I.lower : ℝ)..(I.upper : ℝ), U f) = (I.reciprocalLength : ℝ) := by
    simpa [U, SpectralOrderInterval.reciprocalLength] using spectral_affine_gain_integral 0 1 hlo hab
  simpa only [hU] using hI

private theorem spectral_ordinary_slot_integral_le {I : SpectralOrderInterval}
    (hlo : (0 : ℝ) < I.lower) (hab : (I.lower : ℝ) ≤ I.upper) {c B : ℝ} (pivot : ℝ → ℝ)
    (hi : IntervalIntegrable (fun f => pivot f/f^2) volume I.lower I.upper)
    (hlower : ∀ f ∈ Icc (I.lower : ℝ) (I.upper : ℝ),
      c/2*spectralSlotGain I f-spectralSlotBudget I B ≤ pivot f) :
    c/2*(if I.order = 1 then spectralGainOneIntegral 1 I.lower I.upper
        else spectralGainTwoIntegral I.lower I.upper) -
      spectralSlotBudget I B*(I.reciprocalLength : ℝ) ≤
      ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot f/f^2 := by
  have hgCont : Continuous (spectralSlotGain I) := by
    unfold spectralSlotGain spectralGainOne spectralGainTwo
    split_ifs <;> fun_prop
  have H := spectral_slot_integral_le hlo hab (spectralSlotGain I) pivot hgCont hi hlower
  by_cases h : I.order = 1 <;> simpa [spectralSlotGain, h,
    spectralGainOneIntegral, spectralGainTwoIntegral] using H

theorem list_sum_pivot_le {I : Type*} (L : List I) (f g h : I → ℝ) (c : ℝ)
    (hbound : ∀ i ∈ L, c*f i-g i ≤ h i) :
    c*(L.map f).sum-(L.map g).sum ≤ (L.map h).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have H := hbound i (by simp)
    have H' := ih (fun j hj => hbound j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    linarith only [H, H']

private theorem spectral_integrated_slot_budget (B : ℝ) : (∑ k ∈ spectralEmbeddings, ((spectralOrderProfile k).map
      (fun I => spectralSlotBudget I B*(I.reciprocalLength : ℝ))).sum) =
      B*(spectralSecondOrderMass : ℝ) := by
  norm_num [spectralEmbeddings, spectralOrderProfile, spectralSlotBudget,
      spectralSecondOrderMass, SpectralOrderInterval.reciprocalLength]
  ring

/-- The ordinary pointwise comparison yields (c G/2-B R_2^*) after
integration and subtraction of the ordinary flag cost (c log 2). -/
theorem spectral_integrate_ordinary_pivot {c B : ℝ} (pivot : ℕ → ℝ → ℝ)
    (hintegrable : ∀ k ∈ spectralEmbeddings, ∀ I ∈ spectralOrderProfile k,
      IntervalIntegrable (fun f => pivot k f/f^2) volume (I.lower : ℝ) (I.upper : ℝ))
    (hlower : ∀ k ∈ spectralEmbeddings, ∀ I ∈ spectralOrderProfile k,
      ∀ f ∈ Icc (I.lower : ℝ) (I.upper : ℝ),
        c/2*spectralSlotGain I f-spectralSlotBudget I B ≤ pivot k f) :
    c/2*spectralIntegratedGain-B*(spectralSecondOrderMass : ℝ) ≤
      spectralIntegratedPivot pivot-c*log 2 := by
  have h :=
    Finset.sum_le_sum (s := spectralEmbeddings) fun k hk =>
      list_sum_pivot_le (spectralOrderProfile k)
        (fun I => if I.order = 1 then spectralGainOneIntegral 1 I.lower I.upper
          else spectralGainTwoIntegral I.lower I.upper)
        (fun I => spectralSlotBudget I B*(I.reciprocalLength : ℝ))
        (fun I => ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot k f/f^2) (c/2)
        (fun I hI => spectral_ordinary_slot_integral_le (slot_endpoints hk hI).1 (slot_endpoints hk hI).2
          (pivot k) (hintegrable k hk I hI) (hlower k hk I hI))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, spectral_integrated_slot_budget] at h
  unfold spectralIntegratedGain spectralIntegratedPivot
  linarith only [h]


/-- The order-two slots do not contribute a positive gain with the reduced flag. -/
noncomputable def spectralReducedSlotGain (I : SpectralOrderInterval) (f : ℝ) : ℝ :=
  if I.order = 1 then spectralGainOne ((7/8)*f) else 0

/-- The reduced pointwise comparison integrates to the discriminant gain
and retains the order-two allowance. -/
theorem spectral_integrate_reduced_pivot {c B : ℝ} (pivot : ℕ → ℝ → ℝ)
    (hintegrable : ∀ k ∈ spectralEmbeddings, ∀ I ∈ spectralOrderProfile k,
      IntervalIntegrable (fun f => pivot k f/f^2) volume (I.lower : ℝ) (I.upper : ℝ))
    (hlower : ∀ k ∈ spectralEmbeddings, ∀ I ∈ spectralOrderProfile k,
      ∀ f ∈ Icc (I.lower : ℝ) (I.upper : ℝ),
        c/2*spectralReducedSlotGain I f-spectralSlotBudget I B ≤ pivot k f) :
    c/2*spectralIntegratedDiscriminantGain-B*(spectralSecondOrderMass : ℝ) ≤
      spectralIntegratedPivot pivot-((7/8)*c)*log 2 := by
  have hslot k (hk : k ∈ spectralEmbeddings) I (hI : I ∈ spectralOrderProfile k) :
      c/2*(if I.order = 1 then spectralGainOneIntegral (7/8) I.lower I.upper else 0) -
        spectralSlotBudget I B*(I.reciprocalLength : ℝ) ≤
        ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot k f/f^2 := by
    have hgCont : Continuous (spectralReducedSlotGain I) := by
      unfold spectralReducedSlotGain spectralGainOne
      split_ifs <;> fun_prop
    have H := spectral_slot_integral_le (slot_endpoints hk hI).1 (slot_endpoints hk hI).2
      (spectralReducedSlotGain I) (pivot k) hgCont (hintegrable k hk I hI) (hlower k hk I hI)
    by_cases h : I.order = 1 <;> simpa [spectralReducedSlotGain, h, spectralGainOneIntegral] using H
  have h := Finset.sum_le_sum (s := spectralEmbeddings) fun k hk =>
    list_sum_pivot_le (spectralOrderProfile k)
      (fun I => if I.order = 1 then spectralGainOneIntegral (7/8) I.lower I.upper else 0)
      (fun I => spectralSlotBudget I B*(I.reciprocalLength : ℝ))
      (fun I => ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot k f/f^2) (c/2)
      (fun I hI => hslot k hk I hI)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, spectral_integrated_slot_budget] at h
  unfold spectralIntegratedDiscriminantGain spectralIntegratedPivot
  linarith only [h]

end HaiWalsh
