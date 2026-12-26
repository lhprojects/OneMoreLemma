import OML.HaiWalsh.OddSpectralGainIntegral
import OML.HaiWalsh.SpectralPivotIntegration

/-! The isolated pivot lower integral on the exact Appendix G profile. -/

namespace HaiWalsh

open Real Set MeasureTheory

noncomputable def oddSpectralSlotGain (I : SpectralOrderInterval) (f : ℝ) : ℝ :=
  if I.order = 1 then spectralGainOne f else oddSpectralGainTwo f

noncomputable def oddSpectralIntegratedPivots
    (pivot : ℕ → SpectralOrderInterval → ℝ → ℝ) : ℝ :=
  ∑ i ∈ spectralEmbeddings, ((oddSpectralProfile i).map (fun I =>
    ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot i I f/f^2)).sum

def OddSpectralPointwisePivots (c B : ℝ) (pivot : ℕ → SpectralOrderInterval → ℝ → ℝ) : Prop :=
  ∀ i ∈ spectralEmbeddings, ∀ I ∈ oddSpectralProfile i,
    IntervalIntegrable (fun f => pivot i I f/f^2) volume (I.lower : ℝ) (I.upper : ℝ) ∧
    ∀ f ∈ Icc (I.lower : ℝ) (I.upper : ℝ),
      c/2*oddSpectralSlotGain I f-spectralSlotBudget I B ≤ pivot i I f

private theorem odd_spectral_slot_endpoints {i : ℕ} (hi : i ∈ spectralEmbeddings)
    {I : SpectralOrderInterval} (hI : I ∈ oddSpectralProfile i) :
    (0 : ℝ) < I.lower ∧ (I.lower : ℝ) ≤ I.upper := by
  simp [spectralEmbeddings] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · simp [oddSpectralProfile] at hI
    rcases hI with rfl | rfl | rfl <;> norm_num
  all_goals
    simp [oddSpectralProfile] at hI
    subst I
    norm_num

theorem odd_spectral_integrate_ordinary_pivot {c B : ℝ}
    {pivot : ℕ → SpectralOrderInterval → ℝ → ℝ} (h : OddSpectralPointwisePivots c B pivot) :
    c/2*oddSpectralIntegratedGain-B*(oddSpectralSecondMass : ℝ) ≤
      oddSpectralIntegratedPivots pivot-c*log 2 := by
  let G := fun I : SpectralOrderInterval =>
    ∫ f in (I.lower : ℝ)..(I.upper : ℝ), oddSpectralSlotGain I f/f^2
  let A := fun I : SpectralOrderInterval => spectralSlotBudget I B*(I.reciprocalLength : ℝ)
  let P := fun i I => ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot i I f/f^2
  have H := Finset.sum_le_sum (s := spectralEmbeddings) (fun i hi =>
    list_sum_pivot_le (oddSpectralProfile i) G A (P i) (c/2) (fun I hI => by
      obtain ⟨hl,hab⟩ := odd_spectral_slot_endpoints hi hI
      have hg : Continuous (oddSpectralSlotGain I) := by
        unfold oddSpectralSlotGain spectralGainOne oddSpectralGainTwo
        split_ifs <;> fun_prop
      exact spectral_slot_integral_le hl hab (oddSpectralSlotGain I) (pivot i I)
        hg (h i hi I hI).1 (h i hi I hI).2))
  have hg : (∑ i ∈ spectralEmbeddings, ((oddSpectralProfile i).map G).sum) =
      oddSpectralIntegratedGain+2*log 2 := by
    unfold oddSpectralIntegratedGain
    rw [sub_add_cancel]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply List.map_congr_left
    intro I hI
    cases h₁ : decide (I.order = 1) <;>
      simp_all [G, oddSpectralSlotGain, spectralGainOneIntegral]
  have hB : (∑ i ∈ spectralEmbeddings, ((oddSpectralProfile i).map A).sum) =
      B*(oddSpectralSecondMass : ℝ) := by
    norm_num [spectralEmbeddings, A, oddSpectralSecondMass, oddSpectralProfile, spectralSlotBudget,
      SpectralOrderInterval.reciprocalLength]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hg, hB] at H
  exact (by
    unfold oddSpectralIntegratedPivots
    change c/2*oddSpectralIntegratedGain-B*(oddSpectralSecondMass : ℝ) ≤
      (∑ i ∈ spectralEmbeddings, ((oddSpectralProfile i).map (P i)).sum)-c*log 2
    linarith only [H])

end HaiWalsh
