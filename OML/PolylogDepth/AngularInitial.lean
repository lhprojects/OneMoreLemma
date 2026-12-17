module

public import OML.PolylogDepth.AngularLast

/-!
# Replacing the singular form up to 1 − √t

The first part of the angular argument uses the L¹ integral of
t/(1 − x)². The same cutoff bounds the mass of either form by
a constant times 1 + |log t|.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set intervalIntegral
open MeasureTheory (volume)
open scoped Interval

variable {a b x y t M E : ℝ} {c : ℤ}

theorem mass_restrict {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b)
    (h : [[x,y]] ⊆ [[a,b]]) : mass f x y ≤ mass f a b := by
  have hs := uIcc_subset_uIcc_iff_le.mp h
  exact integral_mono_interval hs.1 (min_le_max ..) hs.2
    (Eventually.of_forall fun _ => norm_nonneg _)
    (hf.norm.mono_set (by rw [uIcc_of_le (min_le_max ..)]; exact Subset.rfl))

theorem Bounds.restrict {f g : ℝ → ℂ} (h : Bounds a b f g M E) (hs : [[x,y]] ⊆ [[a,b]]) :
    Bounds x y f g M E :=
  ⟨h.left.mono_set hs, h.right.mono_set hs, (mass_restrict h.left hs).trans h.left_mass,
    (mass_restrict h.right hs).trans h.right_mass,
    (mass_restrict (h.left.sub h.right) hs).trans h.error⟩

theorem Approx.restrict {α β F G α' β'} (h : Approx α β F G)
    (hs : ∀ᶠ t in 𝓝[>] 0, [[α' t, β' t]] ⊆ [[α t, β t]]) : Approx α' β' F G := by
  obtain ⟨K, hK, hf⟩ := h
  exact ⟨K, hK, (hf.and hs).mono fun _ ht => ht.1.restrict ht.2⟩

theorem near_one_norm (hx : x ≤ 1) : ‖(x : ℂ) - 1‖ = 1 - x := by
  rw [norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hx)]

theorem cutoff_positive (ht : 0 < t) (hx : x ∈ Icc 0 (1 - Real.sqrt t)) : 0 < 1 - x := by
  linarith [hx.2, Real.sqrt_pos.mpr ht]

theorem cutoff_inv (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ x in (0 : ℝ)..(1 - Real.sqrt t), (1 - x)⁻¹) = -Real.log t / 2 := by
  have h : 0 ∉ [[Real.sqrt t, 1]] := by
    rw [uIcc_of_le (Real.sqrt_le_one.mpr ht')]
    exact fun hx => (Real.sqrt_pos.mpr ht).not_ge hx.1
  rw [integral_comp_sub_left (fun u : ℝ => u⁻¹) 1, sub_sub_cancel, sub_zero, integral_inv h,
    one_div, Real.log_inv, Real.log_sqrt ht.le, neg_div]

theorem cutoff_inv_sq (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ x in (0 : ℝ)..(1 - Real.sqrt t), 1 / (1 - x)^2) = (Real.sqrt t)⁻¹ - 1 := by
  have h : 0 ∉ [[Real.sqrt t, 1]] := by
    rw [uIcc_of_le (Real.sqrt_le_one.mpr ht')]
    exact fun hx => (Real.sqrt_pos.mpr ht).not_ge hx.1
  rw [integral_comp_sub_left (fun u : ℝ => 1 / u^2) 1, sub_sub_cancel, sub_zero]
  have hi := integral_zpow (n := -2) (.inr ⟨by norm_num, h⟩)
  norm_num [zpow_neg, one_div] at hi ⊢
  linarith

theorem initial_norm_integral {z : ℂ} (ht : 0 < t) (ht' : t ≤ 1)
    (hz : ∀ x ∈ Icc 0 (1 - Real.sqrt t), (1 - x) / 2 ≤ ‖(x : ℂ) - z‖) :
    mass (density z) 0 (1 - Real.sqrt t) ≤ growth t := by
  have h := sub_nonneg.mpr (Real.sqrt_le_one.mpr ht')
  have hp (x) (hx : x ∈ Icc 0 (1 - Real.sqrt t)) :=
    (half_pos (cutoff_positive ht hx)).trans_le (hz x hx)
  have hc : ContinuousOn (fun x : ℝ => 2 * (1 - x)⁻¹) (Icc 0 (1 - Real.sqrt t)) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      (fun x hx => (cutoff_positive ht hx).ne'))
  rw [mass_of_le h]
  refine (integral_mono_on h ((density_continuous hp).norm.intervalIntegrable_of_Icc h)
    (hc.intervalIntegrable_of_Icc h) ?_).trans ?_
  · intro x hx
    rw [density, norm_inv, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (hp x hx) (cutoff_positive ht hx), one_mul]
    linarith [hz x hx]
  rw [integral_const_mul, cutoff_inv ht ht']
  unfold growth
  linarith [neg_le_abs (Real.log t)]

theorem small_cutoff_angle (c : ℤ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧ |(c : ℝ)| * t ≤ 1 ∧
      2 * (2 * |(c : ℝ)| * t) ≤ Real.sqrt t := by
  have h := (sqrt_limit.const_mul (4 * |(c : ℝ)|)).eventually_lt_const
    (show 4 * |(c : ℝ)| * 0 < 1 by simp)
  filter_upwards [small_angle c, h] with t ht ht'
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_⟩
  have hi := mul_le_mul_of_nonneg_right ht'.le (Real.sqrt_nonneg t)
  rw [mul_assoc, ← sq, Real.sq_sqrt ht.1.le, one_mul] at hi
  linarith

/-- On the truncated first part, the moving and fixed singular forms
differ by at most 4|c|√t in L¹. -/
theorem first_singular_bounds (c : ℤ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Bounds 0 (1 - Real.sqrt t)
      (density (deform 1 (-c) t)) (density 1) (growth t) (4 * |(c : ℝ)| * Real.sqrt t) := by
  filter_upwards [small_cutoff_angle c] with t ht
  obtain ⟨ht, ht', hct, hs⟩ := ht
  rw [deform, one_mul]
  let d := 2 * |(c : ℝ)| * t
  let I := Icc 0 (1 - Real.sqrt t)
  have h := sub_nonneg.mpr (Real.sqrt_le_one.mpr ht')
  have hx (x) (hx : x ∈ I) : ‖(x : ℂ) - 1‖ = 1 - x :=
    near_one_norm (hx.2.trans (sub_le_self _ (Real.sqrt_nonneg _)))
  have hd (x : ℝ) : ‖((x : ℂ) - phase (-c) t) - ((x : ℂ) - 1)‖ ≤ d := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact phase_displacement ht.le hct
  have hs' (x) (hu : x ∈ I) : 2 * d ≤ ‖(x : ℂ) - 1‖ := by
    rw [hx x hu]
    exact hs.trans (by linarith [hu.2])
  have hz (x) (hu : x ∈ I) : (1 - x) / 2 ≤ ‖(x : ℂ) - phase (-c) t‖ := by
    rw [← hx x hu]
    exact perturb_lower (hd x) (hs' x hu)
  have hi := (density_continuous (fun x hu =>
    (half_pos (cutoff_positive ht hu)).trans_le (hz x hu))).intervalIntegrable_of_Icc h (μ := volume)
  have hj := (density_continuous (a := 1) (s := I) (fun x hu =>
    (cutoff_positive ht hu).trans_eq (hx x hu).symm)).intervalIntegrable_of_Icc h (μ := volume)
  refine ⟨hi, hj, initial_norm_integral ht ht' hz, initial_norm_integral ht ht'
    (fun x hu => by rw [hx x hu]; linarith [cutoff_positive ht hu]), ?_⟩
  have hc : ContinuousOn (fun x : ℝ => 2 * d * (1 / (1 - x)^2)) I :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun x hu => pow_ne_zero _ (cutoff_positive ht hu).ne'))
  rw [mass_of_le h]
  refine (integral_mono_on h (hi.sub hj).norm (hc.intervalIntegrable_of_Icc h) ?_).trans ?_
  · intro x hu
    exact perturb_error (pow_pos (cutoff_positive ht hu) 2)
      (by rw [hx x hu]) (hd x) (hs' x hu)
  rw [integral_const_mul, cutoff_inv_sq ht ht']
  calc
    _ ≤ 2 * d * (Real.sqrt t)⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by unfold d; positivity)
    _ = _ := by unfold d; rw [mul_assoc, mul_assoc, mul_inv_sqrt ht]; ring

theorem first_singular_approx (c : ℤ) :
    Approx (fun _ => 0) (fun t => 1 - Real.sqrt t)
      (fun t => density (deform 1 (-c) t)) (fun _ => density 1) := by
  refine ⟨max 1 (4 * |(c : ℝ)|), by positivity, ?_⟩
  filter_upwards [first_singular_bounds c] with t ht
  exact ht.mono (le_mul_of_one_le_left (by unfold growth; positivity) (le_max_left ..))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))

theorem mass_times {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume a b)
    (hg : ContinuousOn g [[a,b]]) (hM : ∀ u ∈ [[a,b]], ‖g u‖ ≤ M) :
    mass (fun u => f u * g u) a b ≤ mass f a b * M := by
  unfold mass
  rw [← integral_mul_const]
  have hs : [[min a b, max a b]] ⊆ [[a,b]] := by
    rw [uIcc_of_le (min_le_max ..)]
    exact Subset.rfl
  exact integral_mono_on (min_le_max ..) (((hf.mul_continuousOn hg).norm).mono_set hs)
    ((hf.norm.mul_const M).mono_set hs)
    (fun u hu => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hM _ hu) (norm_nonneg _)))

def pull (γ v : ℝ → ℂ) (z : ℂ) (u : ℝ) : ℂ := v u / (γ u - z)

/-- The compact part may have corners. The numerator needs only L¹
integrability. A positive separation from the limiting pole gives
a uniform bound on the mass and O(t) on the error. -/
theorem compact_bounds {γ v : ℝ → ℂ} {z : ℂ} (c : ℤ)
    (hγ : ContinuousOn γ [[a,b]]) (hv : IntervalIntegrable v volume a b)
    (hz : ∀ x ∈ [[a,b]], γ x ≠ z) :
    ∃ M E : ℝ, 0 ≤ M ∧ 0 ≤ E ∧ ∀ᶠ t in 𝓝[>] 0,
      Bounds a b (pull γ v (deform z (-c) t)) (pull γ v z) M (E * t) := by
  obtain ⟨x, hx, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (hγ.sub (continuousOn_const (c := z))).norm
  let δ := ‖γ x - z‖
  have hp : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz x hx))
  have hδ (u) (hu : u ∈ [[a,b]]) : δ ≤ ‖γ u - z‖ := hmin hu
  let C := ‖z‖ * (2 * |(c : ℝ)|)
  have hc : 0 ≤ C := by unfold C; positivity
  have hm := mass_nonneg v a b
  refine ⟨mass v a b * (δ / 2)⁻¹, mass v a b * (2 * C * (1 / δ^2)),
    by positivity, by positivity, ?_⟩
  filter_upwards [small_angle c, eventually_mul_le (2*C) hp] with t ht ht'
  have hd (u : ℝ) : ‖(γ u - deform z (-c) t) - (γ u - z)‖ ≤ C * t := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev, deform,
      show z * phase (-c) t - z = z * (phase (-c) t - 1) by ring, norm_mul]
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (phase_displacement ht.1.le ht.2.2.1) (norm_nonneg _)
  rw [mul_assoc] at ht'
  have hs (u) (hu : u ∈ [[a,b]]) : 2 * (C * t) ≤ ‖γ u - z‖ := ht'.trans (hδ u hu)
  have he (u) (hu : u ∈ [[a,b]]) : δ / 2 ≤ ‖γ u - deform z (-c) t‖ :=
    (div_le_div_of_nonneg_right (hδ u hu) (by norm_num)).trans (perturb_lower (hd u) (hs u hu))
  have hf (w : ℂ) (hw : ∀ u ∈ [[a,b]], δ / 2 ≤ ‖γ u - w‖) :
      ContinuousOn (fun u => (γ u - w)⁻¹) [[a,b]] ∧
        mass (pull γ v w) a b ≤ mass v a b * (δ / 2)⁻¹ := by
    have hu := (hγ.sub (continuousOn_const (c := w))).inv₀ (fun u h =>
      norm_pos_iff.mp ((half_pos hp).trans_le (hw u h)))
    refine ⟨hu, ?_⟩
    unfold pull
    simp only [div_eq_mul_inv]
    apply mass_times hv hu
    intro u h
    simp only [Pi.inv_apply, Pi.sub_apply, norm_inv]
    exact (inv_le_inv₀ ((half_pos hp).trans_le (hw u h)) (half_pos hp)).mpr (hw u h)
  obtain ⟨hf₁, hf₂⟩ := hf _ he
  obtain ⟨hg₁, hg₂⟩ := hf z (fun u h => by linarith [hδ u h])
  refine ⟨by unfold pull; simpa only [div_eq_mul_inv] using hv.mul_continuousOn hf₁,
    by unfold pull; simpa only [div_eq_mul_inv] using hv.mul_continuousOn hg₁, hf₂, hg₂, ?_⟩
  have hsub : pull γ v (deform z (-c) t) - pull γ v z =
      fun u => v u * ((γ u - deform z (-c) t)⁻¹ - (γ u - z)⁻¹) := by
    funext u
    simp [pull, div_eq_mul_inv, mul_sub]
  rw [hsub, mul_assoc]
  apply mass_times hv (hf₁.sub hg₁)
  intro u h
  simp only [Pi.sub_apply]
  rw [show 2 * C * (1 / δ^2) * t = 2 * (C*t) * (1 / δ^2) by ring]
  exact perturb_error (pow_pos hp _) (pow_le_pow_left₀ hp.le (hδ u h) 2) (hd u) (hs u h)

theorem compact_approx {γ v : ℝ → ℂ} {z : ℂ} (c : ℤ)
    (hγ : ContinuousOn γ [[a,b]]) (hv : IntervalIntegrable v volume a b)
    (hz : ∀ x ∈ [[a,b]], γ x ≠ z) :
    Approx (fun _ => a) (fun _ => b) (fun t => pull γ v (deform z (-c) t))
      (fun _ => pull γ v z) := by
  obtain ⟨M, E, hM, _, h⟩ := compact_bounds c hγ hv hz
  refine ⟨max M E, hM.trans (le_max_left ..), ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with t ht hn
  exact ht.mono ((le_max_left M E).trans (le_mul_of_one_le_right
    (hM.trans (le_max_left ..)) (le_add_of_nonneg_right (abs_nonneg _))))
    (mul_le_mul (le_max_right ..) (small_sqrt hn.1.le hn.2.le) hn.1.le
      (hM.trans (le_max_left ..)))

/-- The complete replacement on a final straight neighborhood of one,
up to the cutoff. The assumption allows a limiting pole at one. -/
theorem first_approx {z : ℂ} (c : ℤ) (ha : a ∈ Ico (0 : ℝ) 1)
    (hz : z ≠ 1 → ∀ x ∈ Icc a 1, (x : ℂ) ≠ z) :
    Approx (fun _ => a) (fun t => 1 - Real.sqrt t)
      (fun t => density (deform z (-c) t)) (fun _ => density z) := by
  have h : ∀ᶠ t in 𝓝[>] 0, a ≤ 1 - Real.sqrt t := by
    filter_upwards [sqrt_limit.eventually_lt_const (sub_pos.mpr ha.2)] with t ht
    linarith
  by_cases he : z = 1
  · subst z
    apply (first_singular_approx c).restrict
    filter_upwards [h] with t ht
    rw [uIcc_of_le (ha.1.trans ht), uIcc_of_le ht]
    exact Icc_subset_Icc ha.1 le_rfl
  have hs : ∀ x ∈ [[a,1]], (x : ℂ) ≠ z := by rw [uIcc_of_le ha.2.le]; exact hz he
  have hp := compact_approx (v := fun _ => 1) c Complex.continuous_ofReal.continuousOn
    intervalIntegrable_const hs
  unfold pull at hp
  simp only [one_div] at hp
  apply hp.restrict
  filter_upwards [h] with t ht
  rw [uIcc_of_le ha.2.le, uIcc_of_le ht]
  exact Icc_subset_Icc le_rfl (sub_le_self _ (Real.sqrt_nonneg _))

theorem first_error {ι : Type*} (z : ι → ℂ) (c : ι → ℤ) (w : List ι)
    (ha : a ∈ Ico (0 : ℝ) 1) (hz : ∀ i ∈ w, z i ≠ 1 → ∀ x ∈ Icc a 1, (x : ℂ) ≠ z i) :
    LogBound Real.sqrt (fun t =>
      iter (movingForm z c t) a w (1 - Real.sqrt t) -
      iter (fun i => density (z i)) a w (1 - Real.sqrt t)) :=
  iter_approx (Ω := movingForm z c) (Η := fun _ i => density (z i))
    (fun i hi => first_approx (c i) ha (hz i hi))

end PolylogDepth.Angular
