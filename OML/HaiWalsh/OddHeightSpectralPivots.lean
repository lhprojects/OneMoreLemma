import OML.HaiWalsh.OddHeightSpectralFrame
import OML.HaiWalsh.SpectralPivotIntegration

/-! Integration of the two isolated pivot estimates for the rational frame. -/

namespace HaiWalsh

open Real Set MeasureTheory

/-- The order-one or order-two gain on a given interval of the rational frame. -/
noncomputable def oddHeightSpectralSlotGain (p : ℕ) (I : SpectralOrderInterval) (f : ℝ) : ℝ :=
  if I.order = 1 then spectralGainOne f
  else spectralPlateauGain (if p = 5 then 8/5 else 12/7) f

/-- The pointwise isolated pivot lower bounds from the rational frame. -/
def OddHeightPointwisePivots (p : ℕ) (contact coefficient : ℝ)
    (pivot : SpectralOrderInterval → ℝ → ℝ) : Prop :=
  ∀ I ∈ oddHeightSpectralProfile,
    IntervalIntegrable (fun f => pivot I f/f^2) volume (I.lower : ℝ) (I.upper : ℝ) ∧
    ∀ f ∈ Icc (I.lower : ℝ) (I.upper : ℝ),
      contact/2*oddHeightSpectralSlotGain p I f-spectralSlotBudget I coefficient ≤ pivot I f

noncomputable def oddHeightIntegratedPivots (pivot : SpectralOrderInterval → ℝ → ℝ) : ℝ :=
  (oddHeightSpectralProfile.map (fun I => ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot I f/f^2)).sum

private theorem odd_height_spectral_slot_endpoints {I : SpectralOrderInterval}
    (hI : I ∈ oddHeightSpectralProfile) :
    (0 : ℝ) < I.lower ∧ (I.lower : ℝ) ≤ I.upper := by
  simp [oddHeightSpectralProfile] at hI
  rcases hI with rfl | rfl | rfl <;> norm_num

theorem odd_height_integrated_pivots_lower {p : ℕ} {contact coefficient : ℝ}
    {pivot : SpectralOrderInterval → ℝ → ℝ} (h : OddHeightPointwisePivots p contact coefficient pivot) :
    (oddHeightSpectralGainForExponent p+log 2/4)*contact-
      (oddHeightSpectralSecondMass : ℝ)*coefficient ≤ oddHeightIntegratedPivots pivot := by
  let G := fun I : SpectralOrderInterval =>
    ∫ f in (I.lower : ℝ)..(I.upper : ℝ), oddHeightSpectralSlotGain p I f/f^2
  let B := fun I : SpectralOrderInterval =>
    spectralSlotBudget I coefficient*(I.reciprocalLength : ℝ)
  let P := fun I : SpectralOrderInterval => ∫ f in (I.lower : ℝ)..(I.upper : ℝ), pivot I f/f^2
  have H := list_sum_pivot_le oddHeightSpectralProfile G B P (contact/2) (fun I hI => by
    obtain ⟨hl, hab⟩ := odd_height_spectral_slot_endpoints hI
    have hg : Continuous (oddHeightSpectralSlotGain p I) := by
      unfold oddHeightSpectralSlotGain spectralGainOne spectralPlateauGain
      split_ifs <;> fun_prop
    exact spectral_slot_integral_le hl hab (oddHeightSpectralSlotGain p I) (pivot I)
      hg (h I hI).1 (h I hI).2)
  have hG : (oddHeightSpectralProfile.map G).sum/2 =
      oddHeightSpectralGainForExponent p+log 2/4 := by
    simp [G, oddHeightSpectralGainForExponent, oddHeightSpectralGain, oddHeightSpectralProfile,
      oddHeightSpectralSlotGain, spectralGainOneIntegral]
  have hB : (oddHeightSpectralProfile.map B).sum = (oddHeightSpectralSecondMass : ℝ)*coefficient := by
    norm_num [B, oddHeightSpectralSecondMass, oddHeightSpectralProfile, spectralSlotBudget,
      SpectralOrderInterval.reciprocalLength]
    ring
  change _ ≤ (oddHeightSpectralProfile.map P).sum
  rw [hB] at H
  linarith only [H, congrArg (contact * ·) hG]

/-- The exact upper frame inequality uses the integral of the same
frequency-dependent pivots as the pointwise lower estimates. -/
def HasOddHeightPointwiseFrame : Prop :=
  ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p →
    a ≠ 0 → Even a → (shiftedPellCurve m).eval a = w^p →
    let L := (p : ℝ)/(2*(m : ℝ)-1)*log |(w : ℝ)|
    40 ≤ L → ∃ L' mark coefficient : ℝ, ∃ pivot : SpectralOrderInterval → ℝ → ℝ,
      L' = L-oddHeightContactCorrection (2*m-1) w ∧
      mark ≤ L/6+0.28 ∧
      coefficient ≤ (if p = 5 then L/30 else 0)+log 6+oddHeightDiscriminantAllowance m ∧
      OddHeightPointwisePivots p L' coefficient pivot ∧
      oddHeightIntegratedPivots pivot ≤ (oddHeightSpectralRationalMass : ℝ)*mark+L'*log 2/4+
        (oddHeightSpectralSameMarkCost+oddHeightSpectralReflectionCost+oddHeightSpectralScalarCost)/2

theorem has_odd_height_exact_frame_of_pointwise (H : HasOddHeightPointwiseFrame) :
    HasOddHeightExactFrame := by
  intro a w m p hm hm' hp hp' ha he h L hL
  obtain ⟨L', mark, coefficient, pivot, hL', hmark, hcoeff, hlocal, hupper⟩ :=
    H hm hm' hp hp' ha he h hL
  exact ⟨L', mark, coefficient, oddHeightIntegratedPivots pivot,
    hL', hmark, hcoeff, odd_height_integrated_pivots_lower hlocal, hupper⟩

end HaiWalsh
