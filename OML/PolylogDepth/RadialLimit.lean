module

public import OML.PolylogDepth.Paths
public import OML.PolylogDepth.RadialIntegrals

/-!
# The lower limit in iterated integrals on a ray

We keep the lower cutoff until the inner iterated integral has been
formed. Words ending at a nonzero pole admit bounds uniform in this
cutoff, of order x on every truncated ray. This justifies passing to
the lower limit even at a letter dt/t.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Topology MeasureTheory

def line (b : ℂ) (t : ℝ) : ℂ := b * t

/-- The order-x estimate is needed only for a nonempty inner word. -/
structure Expansion (b : ℂ) (w : Word) (F : ℝ → ℂ) : Prop where
  cont : ∀ {u r : ℝ}, 0 < u → u ≤ r → r < 1 →
    ContinuousOn (raw (line b) u w) (Set.Icc u r)
  bound : ∀ {r : ℝ}, 0 < r → r < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {u x : ℝ}, 0 < u → u ≤ x → x ≤ r →
    ‖raw (line b) u w x‖ ≤ C ∧ (w ≠ [] → ‖raw (line b) u w x‖ ≤ C * x)
  limit : ∀ {r : ℝ}, 0 < r → r < 1 →
    Tendsto (fun u => raw (line b) u w r) (𝓝[>] 0) (𝓝 (F r))

theorem expansion_empty (b : ℂ) : Expansion b [] (fun _ => 1) where
  cont := fun _ _ _ => continuousOn_const
  bound := fun _ _ => ⟨1, zero_le_one, by intros; simp [raw]⟩
  limit := fun _ _ => tendsto_const_nhds

theorem varying_lower {r : ℝ} (hr : 0 < r) (A : ℝ → ℝ → ℂ) (B : ℝ → ℂ)
    (hc : ∀ u ∈ Set.Ioo 0 r, ContinuousOn (A u) (Set.Icc u r))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Ioo 0 r, ∀ x ∈ Set.Ioc u r, ‖A u x‖ ≤ C)
    (hl : ∀ x ∈ Set.Ioc 0 r, Tendsto (fun u => A u x) (𝓝[>] 0) (𝓝 (B x))) :
    Tendsto (fun u => ∫ x in u..r, A u x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..r, B x)) := by
  let G (u : ℝ) := (Set.Ioc u r).indicator (A u)
  obtain ⟨C, hC, hbound⟩ := hb
  have he : (fun u => ∫ x in (0 : ℝ)..r, G u x) =ᶠ[𝓝[>] 0]
      (fun u => ∫ x in u..r, A u x) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with u hu
    simp only [G, intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hu.2.le,
      setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, max_eq_right hu.1.le, min_self]
  apply Filter.Tendsto.congr' he
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [Ioo_mem_nhdsGT hr] with u hu
    unfold G
    rw [Set.uIoc_of_le hr.le, aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
        (Set.Ioc_subset_Ioc hu.1.le (le_refl r))]
    exact ((hc u hu).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Ioo_mem_nhdsGT hr] with u hu
    refine .of_forall fun x _ => ?_
    by_cases hx : x ∈ Set.Ioc u r
    · simpa only [G, Set.indicator_of_mem hx] using hbound u hu x hx
    · simpa only [G, Set.indicator_of_notMem hx, norm_zero] using hC
  · exact intervalIntegrable_const
  · refine .of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hr.le] at hx
    apply (hl x hx).congr'
    filter_upwards [Ioo_mem_nhdsGT hx.1] with u hu
    exact (Set.indicator_of_mem (show x ∈ Set.Ioc u r from ⟨hu.2, hx.2⟩) (A u)).symm

variable {b : ℂ} {w : Word} {F : ℝ → ℂ}

private theorem Expansion.prepend (h : Expansion b w F)
    (l : Option Pole) (K G : ℝ → ℂ)
    (hK : ∀ x, deriv (line b) x / (line b x - letterPole l) = K x)
    (hc : ∀ {u r : ℝ}, 0 < u → u ≤ r → r < 1 → ContinuousOn K (Set.Icc u r))
    (hb : ∀ {r : ℝ}, 0 < r → r < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u x : ℝ}, 0 < u → u ≤ x → x ≤ r → ‖K x * raw (line b) u w x‖ ≤ C)
    (hg : ∀ {r : ℝ}, 0 < r → r < 1 → (∫ x in (0 : ℝ)..r, K x * F x) = G r) :
    Expansion b (l :: w) G := by
  have fact (u : ℝ) : raw (line b) u (l :: w) =
      fun y => ∫ x in u..y, K x * raw (line b) u w x := by
    funext y
    simp only [raw, hK]
  constructor
  · intro u r hu hur hr
    rw [fact]
    have hcont := (hc hu hur hr).mul (h.cont hu hur hr)
    rw [← Set.uIcc_of_le hur] at hcont ⊢
    exact intervalIntegral.continuousOn_primitive_interval'
      hcont.intervalIntegrable Set.left_mem_uIcc
  · intro r hr hr'
    obtain ⟨C, hC, hbound⟩ := hb hr hr'
    refine ⟨C, hC, ?_⟩
    intro u x hu hux hxr
    have hh : ‖raw (line b) u (l :: w) x‖ ≤ C * x := by
      rw [fact]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
      · intro t ht
        rw [Set.uIoc_of_le hux] at ht
        exact hbound hu ht.1.le (ht.2.trans hxr)
      · rw [abs_of_nonneg (sub_nonneg.mpr hux)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hu.le) hC
    exact ⟨hh.trans (mul_le_of_le_one_right hC (hxr.trans hr'.le)), fun _ => hh⟩
  · intro r hr hr'
    obtain ⟨C, hC, hbound⟩ := hb hr hr'
    simp_rw [fact, ← hg hr hr']
    refine varying_lower hr (fun u x => K x * raw (line b) u w x) (fun x => K x * F x)
      (fun _ hu => (hc hu.1 hu.2.le hr').mul (h.cont hu.1 hu.2.le hr'))
      ⟨C, hC, fun _ hu _ hx => hbound hu.1 hx.1.le hx.2⟩ ?_
    exact fun x hx => (h.limit hx.1 (hx.2.trans_lt hr')).const_mul (K x)

theorem deriv_line (b : ℂ) (t : ℝ) : deriv (line b) t = b := by
  change deriv (fun y : ℝ => b * (y : ℂ)) t = b
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul b |>.deriv

theorem Expansion.X (h : Expansion b w F) (hb : b ≠ 0) (hw : w ≠ [])
    (G : ℝ → ℂ)
    (hg : ∀ {r : ℝ}, 0 < r → r < 1 → (∫ x in (0 : ℝ)..r, (x : ℂ)⁻¹ * F x) = G r) :
    Expansion b (none :: w) G := by
  refine h.prepend none (fun x => (x : ℂ)⁻¹) G ?_ ?_ ?_ hg
  · intro x
    rw [deriv_line, line, letterPole, sub_zero, div_mul_eq_div_div, div_self hb, one_div]
  · intro u r hu _ _
    exact Complex.continuous_ofReal.continuousOn.inv₀
      (fun x hx => Complex.ofReal_ne_zero.mpr (hu.trans_le hx.1).ne')
  · intro r hr hr'
    obtain ⟨C, hC, hc⟩ := h.bound hr hr'
    refine ⟨C, hC, ?_⟩
    intro u x hu hux hxr
    have hx := hu.trans_le hux
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
    exact (inv_mul_le_iff₀ hx).mpr (by rw [mul_comm]; exact (hc hu hux hxr).2 hw)

theorem pole_ne (a : Pole) : letterPole (some a) ≠ 0 :=
  (map_ne_zero (algebraMap k ℂ)).mpr (Units.ne_zero a)

def ratio (b : ℂ) (a : Pole) := b / letterPole (some a)

theorem form_Y (a : Pole) (x : ℝ) :
    deriv (line b) x / (line b x - letterPole (some a)) =
      -(ratio b a * (1 - ratio b a * (x : ℂ))⁻¹) := by
  have he : 1 - ratio b a * (x : ℂ) =
      -(line b x - letterPole (some a)) / letterPole (some a) := by
    unfold ratio line
    field_simp [pole_ne a]
    ring
  rw [deriv_line, ← div_eq_mul_inv, he, ratio, div_div_div_cancel_right₀ (pole_ne a),
    div_neg, neg_neg]

theorem Expansion.Y (h : Expansion b w F) (a : Pole) (ha : ‖ratio b a‖ ≤ 1) (G : ℝ → ℂ)
    (hg : ∀ {r : ℝ}, 0 < r → r < 1 →
      (∫ x in (0 : ℝ)..r, -(ratio b a * (1 - ratio b a * (x : ℂ))⁻¹) * F x) = G r) :
    Expansion b (some a :: w) G := by
  let K (x : ℝ) := -(ratio b a * (1 - ratio b a * (x : ℂ))⁻¹)
  have hc {u r : ℝ} (hu : 0 ≤ u) (hr : r < 1) : ContinuousOn K (Set.Icc u r) := by
    have hn (t : ℝ) (ht : t ∈ Set.Icc u r) : 1 - ratio b a * (t : ℂ) ≠ 0 := by
      intro he
      have hh := norm_mul_lt ha (hu.trans ht.1) (ht.2.trans_lt hr)
      rw [← sub_eq_zero.mp he, norm_one] at hh
      exact lt_irrefl _ hh
    exact (continuousOn_const.mul ((continuousOn_const.sub
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)).inv₀ hn)).neg
  refine h.prepend (some a) K G (form_Y a) (fun hu _ hr => hc hu.le hr) ?_ hg
  intro r hr hr'
  obtain ⟨C, hC, hw⟩ := h.bound hr hr'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc le_rfl hr')
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hr.le⟩)
  refine ⟨B * C, mul_nonneg hB0 hC, ?_⟩
  intro u x hu hux hxr
  rw [norm_mul]
  exact mul_le_mul (hB x ⟨hu.le.trans hux, hxr⟩) (hw hu hux hxr).1 (norm_nonneg _) hB0

end PolylogDepth.Radial
