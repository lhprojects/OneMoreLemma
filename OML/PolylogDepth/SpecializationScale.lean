module

public import OML.PolylogDepth.SpecializationMoves
public import OML.PolylogDepth.RatiosTangent

/-!
# Scaling a branch to endpoint one

Away from the source a common dilation cancels in each differential
form. Near the source, two smooth pieces ending at the same point in
a disk have the same limits for words ending in Y. Thus the change
of the source tangent disappears from every suffix in the cut formula.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Absolute Ratios.Shuffle Ratios.Disk Filter Set MeasureTheory Action
open scoped Classical Topology

def multiplier (b : Pole) : ℂ := ((b : k) : ℂ)⁻¹

theorem multiplier_ne (b : Pole) : multiplier b ≠ 0 := inv_ne_zero (Radial.pole_ne b)

theorem scale_letter (b : Pole) (a : Option Pole) :
    letterPole (a.map (· / b)) = multiplier b * letterPole a := by
  cases a <;> simp [letterPole, multiplier, div_eq_mul_inv, mul_comm]

/-- Equality on the closed interval suffices, even at breaks of the path. -/
theorem raw_dilate {γ η : ℝ → ℂ} {u v : ℝ} (b : Pole) (huv : u ≤ v)
    (h : EqOn η (fun t => multiplier b * γ t) (Icc u v)) (w : Word) :
    raw η u (scale b w) v = raw γ u w v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    change raw η u (a.map (· / b) :: scale b w) v = _
    rw [raw, raw]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ v := by simp [ae_iff]
    filter_upwards [hn] with t ht ht'
    rw [uIoc_of_le huv] at ht'
    have hg : η =ᶠ[𝓝 t] (fun s => multiplier b * γ s) :=
      eventually_of_mem (Icc_mem_nhds ht'.1 (lt_of_le_of_ne ht'.2 ht)) fun _ hs => h hs
    rw [hg.deriv_eq, deriv_const_mul_field, h ⟨ht'.1.le, ht'.2⟩, scale_letter,
      ← mul_sub, mul_div_mul_left _ _ (multiplier_ne b),
      ih ht'.1.le (h.mono (Icc_subset_Icc le_rfl ht'.2))]

/-- A geometric witness for the two pieces. The smooth curves extend
the initial segments to the disk on which the primitive is defined. -/
structure Scaling (p q : PathData) (b : Pole) (w : Word) where
  c : ℝ
  inside : Inside c
  allows : q.allows (scale b w)
  endpoint : q.b = 1
  puncture : p.puncture ↔ q.puncture
  tail : EqOn q.γ (fun t => multiplier b * p.γ t) (Icc c 1)
  R : ℝ
  positive : 0 < R
  disk : ∀ a, some a ∈ scale b w → R ≤ ‖letterPole (some a)‖
  γ : ℝ → ℂ
  η : ℝ → ℂ
  left : Curve R γ
  right : Curve R η
  start : EqOn γ (fun t => multiplier b * p.γ t) (Icc 0 c)
  adjusted : EqOn η q.γ (Icc 0 c)

variable {p q : PathData} {w u : Word} {b : Pole}

theorem scale_subset (b : Pole) (hu : u ⊆ w) : scale b u ⊆ scale b w :=
  List.map_subset _ hu

theorem Scaling.first (h : Scaling p q b w) (hp : p.allows w) (hu : u ⊆ w) (he : EndsY u) :
    firstSeries q h.c h.inside (scale b u) = firstSeries p h.c h.inside u := by
  have hp' := allows_subset hp hu
  have hq' := allows_subset h.allows (scale_subset b hu)
  obtain ⟨F, _, _, hF⟩ := exists_primitive h.positive
    (fun a ha => h.disk a (scale_subset b hu ha)) (scale_endsY b he)
  have heq : h.η h.c = h.γ h.c := by
    rw [h.adjusted (right_mem_Icc.mpr h.inside.1.le), h.start (right_mem_Icc.mpr h.inside.1.le),
      h.tail (left_mem_Icc.mpr h.inside.2.le)]
  have hl := ((hF h.γ h.left).limit h.inside.1 h.inside.2).comp Radial.initial_limit
  have hr := ((hF h.η h.right).limit h.inside.1 h.inside.2).comp Radial.initial_limit
  rw [heq] at hr
  rw [firstSeries, firstSeries, dite_eq_left hq', dite_eq_left hp']
  refine Eq.trans (b := F (h.γ h.c)) ?_ ?_
  · apply (Classical.choose_spec (initial_part hq' h.inside)).constant.unique
    apply LogConstant.of_limit
    refine hr.congr' ?_
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const h.inside.1] with t ht
    have ha := h.adjusted.mono (Icc_subset_Icc (Real.exp_pos (-t)).le le_rfl)
    simpa [multiplier] using raw_dilate (γ := q.γ) (η := h.η) 1 ht.le
      (by simpa [multiplier] using ha) (scale b u)
  · symm
    apply (Classical.choose_spec (initial_part hp' h.inside)).constant.unique
    apply LogConstant.of_limit
    refine hl.congr' ?_
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const h.inside.1] with t ht
    exact raw_dilate b ht.le (h.start.mono (Icc_subset_Icc (Real.exp_pos _).le le_rfl)) u

theorem Scaling.last (h : Scaling p q b w) (hp : p.allows w) (hu : u ⊆ w) :
    lastSeries q h.c h.inside (scale b u) = lastSeries p h.c h.inside u := by
  have hp' := allows_subset hp hu
  have hq' := allows_subset h.allows (scale_subset b hu)
  rw [lastSeries, lastSeries, dite_eq_left hq', dite_eq_left hp']
  refine ((Classical.choose_spec (final_part hq' h.inside)).congr ?_).unique
    (Classical.choose_spec (final_part hp' h.inside))
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
    (sub_pos.mpr h.inside.2)] with t ht
  have he : endCut q t = endCut p t := by simp only [endCut, h.puncture]
  have hc : h.c ≤ endCut p t ∧ endCut p t ≤ 1 := by
    unfold endCut
    split
    · constructor <;> linarith [Real.exp_pos (-t)]
    · exact ⟨h.inside.2.le, le_rfl⟩
  rw [he]
  exact raw_dilate b hc.1 (h.tail.mono (Icc_subset_Icc le_rfl hc.2)) u

theorem Scaling.coefficient_eq (h : Scaling p q b w) (hp : p.allows w) (he : EndsY w) :
    coefficient q (scale b w) = coefficient p w := by
  rw [composition q h.inside, composition p h.inside, concat, concat, scale_length]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htail : EndsY (w.drop i) := endsY_of_suffix (u := w.take i) (by rwa [List.take_append_drop])
  have ht : (scale b w).take i = scale b (w.take i) := by simp [scale]
  have hd : (scale b w).drop i = scale b (w.drop i) := by simp [scale]
  rw [ht, hd, h.last hp (List.take_subset i w), h.first hp (List.drop_subset i w) htail]

/-- The branch at one can be chosen independently of the scaled path. -/
theorem Scaling.normalize (h : Scaling p q b w) (paths : PathFactorization)
    (hp : p.allows w) (he : EndsY w) {r : PathData} (hr : r.b = 1)
    (ha : r.allows (scale b w)) :
    coefficient p w - coefficient r (scale b w) ∈ A (depth w) (w.length-1) := by
  have hh := paths.branch (h.endpoint.trans hr.symm) h.allows ha
  rwa [scale_depth, scale_length, h.coefficient_eq hp he] at hh

end PolylogDepth.Specialization
