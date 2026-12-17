module

public import OML.PolylogDepth.AngularMotion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rescaling the final straight part in Appendix B

The pole approaching one has speed −c. Under x = 1 − tu it goes
to (1 − exp(−ict))/t. The L¹ cost of replacing this pole by ic is
bounded on the whole half line, uniformly in the integration cutoff.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set intervalIntegral
open scoped Interval

def density (z : ℂ) (u : ℝ) : ℂ := ((u : ℂ) - z)⁻¹

def scaledPole (c : ℤ) (t : ℝ) : ℂ := (1 - phase (-c) t) / (t : ℂ)

def modelPole (c : ℤ) : ℂ := (c : ℂ) * Complex.I

variable {c : ℤ} {t u T : ℝ}

theorem density_continuous {s : Set ℝ} {a : ℂ}
    (h : ∀ x ∈ s, 0 < ‖(x : ℂ) - a‖) : ContinuousOn (density a) s :=
  (Complex.continuous_ofReal.continuousOn.sub continuousOn_const).inv₀
    (fun x hx => norm_pos_iff.mp (h x hx))

theorem density_scale (c : ℤ) (ht : 0 < t) (u : ℝ) :
    -(t : ℂ) * density (phase (-c) t) (1 - t*u) = density (scaledPole c t) u := by
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (u : ℂ) - scaledPole c t = (1 - (t : ℂ) * u - phase (-c) t) / -(t : ℂ) := by
    unfold scaledPole
    field_simp
    ring
  rw [density, density, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, he,
    inv_div, div_eq_mul_inv]

theorem density_reciprocal {v : ℝ} (hv : 0 < v) (hc : c ≠ 0) :
    -((v : ℂ)^2)⁻¹ * density (modelPole c) v⁻¹ =
      density (modelPole c)⁻¹ v - density 0 v := by
  have hn : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hm : modelPole c ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
  have he : (v : ℂ)⁻¹ - modelPole c =
      -(modelPole c) * ((v : ℂ) - (modelPole c)⁻¹) / (v : ℂ) := by field_simp; ring
  have hd : (v : ℂ)⁻¹ - modelPole c ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.mp h)
    simp [modelPole, ← Complex.ofReal_inv] at this
    exact hc (by exact_mod_cast this.symm)
  have hne : (v : ℂ) - (modelPole c)⁻¹ ≠ 0 := fun h => hd (by rw [he, h]; simp)
  simp only [density, Complex.ofReal_inv, sub_zero, he, inv_sub_inv hne hn, sub_sub_cancel]
  field_simp

theorem norm_angle (c : ℤ) (ht : 0 ≤ t) :
    ‖(↑(((-c : ℤ) : ℝ) * t) : ℂ) * Complex.I‖ = |(c : ℝ)| * t := by
  simp [abs_of_nonneg ht]

theorem phase_displacement (ht : 0 ≤ t) (hct : |(c : ℝ)| * t ≤ 1) :
    ‖phase (-c) t - 1‖ ≤ 2 * |(c : ℝ)| * t := by
  rw [mul_assoc, ← norm_angle c ht]
  exact Complex.norm_exp_sub_one_le ((norm_angle c ht).trans_le hct)

theorem scaled_displacement (ht : 0 < t) (hct : |(c : ℝ)| * t ≤ 1) :
    ‖scaledPole c t - modelPole c‖ ≤ (c : ℝ)^2 * t := by
  let z : ℂ := ↑(((-c : ℤ) : ℝ) * t) * Complex.I
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : ‖z‖ = |(c : ℝ)| * t := norm_angle c ht.le
  have he : scaledPole c t - modelPole c = -(Complex.exp z - 1 - z) / (t : ℂ) := by
    change (1 - Complex.exp z) / (t : ℂ) - modelPole c = _
    field_simp
    simp only [z, modelPole, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_intCast]
    ring
  rw [he, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
    div_le_iff₀ ht, mul_assoc, ← sq, ← sq_abs (c : ℝ), ← mul_pow, ← hz]
  exact Complex.norm_exp_sub_one_sub_id_le (hz.trans_le hct)

theorem model_re (c : ℤ) (u : ℝ) : |u| ≤ ‖(u : ℂ) - modelPole c‖ := by
  simpa [modelPole] using Complex.abs_re_le_norm ((u : ℂ) - modelPole c)

theorem model_im (hc : c ≠ 0) (u : ℝ) : 1 ≤ ‖(u : ℂ) - modelPole c‖ := by
  have h : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  exact h.trans (by simpa [modelPole] using Complex.abs_im_le_norm ((u : ℂ) - modelPole c))

theorem model_sq (hc : c ≠ 0) (u : ℝ) : 1 + u^2 ≤ ‖(u : ℂ) - modelPole c‖^2 := by
  have h : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [modelPole, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.intCast_im,
    neg_zero, sub_zero, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.intCast_re,
    zero_sub, neg_mul_neg]
  nlinarith [sq_abs (c : ℝ)]

/-- A displacement of less than half the distance preserves avoidance. -/
theorem perturb_lower {a b : ℂ} {E : ℝ} (hd : ‖b - a‖ ≤ E)
    (hs : 2 * E ≤ ‖a‖) : ‖a‖ / 2 ≤ ‖b‖ := by
  rw [norm_sub_rev] at hd
  linarith [norm_sub_norm_le a b]

theorem perturb_error {a b : ℂ} {M E : ℝ} (hm : 0 < M) (ha : M ≤ ‖a‖^2)
    (hd : ‖b - a‖ ≤ E) (hs : 2 * E ≤ ‖a‖) :
    ‖b⁻¹ - a⁻¹‖ ≤ 2 * E * (1 / M) := by
  have h₁ : 0 < ‖a‖ := by nlinarith [norm_nonneg a]
  have h₂ : ‖a‖ / 2 ≤ ‖b‖ := perturb_lower hd hs
  have h₃ : 0 < ‖b‖ := (half_pos h₁).trans_le h₂
  rw [inv_sub_inv (norm_pos_iff.mp h₃) (norm_pos_iff.mp h₁), norm_div, norm_mul, norm_sub_rev]
  calc
    _ ≤ E / (M / 2) := div_le_div₀ ((norm_nonneg _).trans hd) hd (half_pos hm)
      (by nlinarith [mul_le_mul_of_nonneg_right h₂ h₁.le])
    _ = _ := by field_simp

theorem scaled_lower (hc : c ≠ 0) (ht : 0 < t) (hct : |(c : ℝ)| * t ≤ 1)
    (hs : 2 * ((c : ℝ)^2 * t) ≤ 1) (u : ℝ) :
    ‖(u : ℂ) - modelPole c‖ / 2 ≤ ‖(u : ℂ) - scaledPole c t‖ := by
  apply perturb_lower _ (hs.trans (model_im hc u))
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact scaled_displacement ht hct

theorem scaled_error (hc : c ≠ 0) (ht : 0 < t) (hct : |(c : ℝ)| * t ≤ 1)
    (hs : 2 * ((c : ℝ)^2 * t) ≤ 1) (u : ℝ) :
    ‖density (scaledPole c t) u - density (modelPole c) u‖ ≤
      2 * ((c : ℝ)^2 * t) * (1 / (1 + u^2)) := by
  apply perturb_error (by positivity) (model_sq hc u) _ (hs.trans (model_im hc u))
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact scaled_displacement ht hct

/-- The O(t) bound is independent of the upper integration limit. -/
theorem scaled_error_integral (hc : c ≠ 0) (ht : 0 < t) (hct : |(c : ℝ)| * t ≤ 1)
    (hs : 2 * ((c : ℝ)^2 * t) ≤ 1) (hT : 0 ≤ T) :
    (∫ u in (0 : ℝ)..T, ‖density (scaledPole c t) u - density (modelPole c) u‖) ≤
      Real.pi * (c : ℝ)^2 * t := by
  have hm (u : ℝ) := zero_lt_one.trans_le (model_im hc u)
  have he (u : ℝ) := (half_pos (hm u)).trans_le (scaled_lower hc ht hct hs u)
  have hi := ((density_continuous (s := Icc 0 T) fun x _ => he x).sub
    (density_continuous fun x _ => hm x)).norm.intervalIntegrable_of_Icc hT (μ := MeasureTheory.volume)
  have hj : Continuous (fun u : ℝ => 2 * ((c : ℝ)^2 * t) * (1 / (1 + u^2))) := by
    fun_prop (disch := intros; positivity)
  refine (integral_mono_on hT hi (hj.intervalIntegrable _ _)
    (fun u _ => scaled_error hc ht hct hs u)).trans ?_
  rw [integral_const_mul, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
  calc
    _ ≤ 2 * ((c : ℝ)^2 * t) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two T).le (by positivity)
    _ = _ := by ring

theorem eventually_mul_le (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x * t ≤ a := by
  have ht : Tendsto (fun t : ℝ => x * t) (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous (fun t : ℝ => x * t) by fun_prop).tendsto' 0 0
      (mul_zero _)).mono_left nhdsWithin_le_nhds
  exact (ht.eventually_lt_const ha).mono fun _ h => h.le

theorem small_angle (c : ℤ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧ |(c : ℝ)| * t ≤ 1 ∧ 2 * ((c : ℝ)^2 * t) ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_mul_le |(c : ℝ)| zero_lt_one,
    eventually_mul_le (2 * (c : ℝ)^2) zero_lt_one] with t ht ht₁ ht₂
  exact ⟨ht.1, ht.2.le, ht₁, by simpa only [mul_assoc] using ht₂⟩

theorem scaled_error_isBigO (hc : c ≠ 0) :
    (fun t : ℝ => ∫ u in (0 : ℝ)..(Real.sqrt t)⁻¹,
      ‖density (scaledPole c t) u - density (modelPole c) u‖) =O[𝓝[>] 0] fun t => t := by
  apply IsBigO.of_bound (Real.pi * (c : ℝ)^2)
  filter_upwards [small_angle c] with t ht
  have hT : 0 ≤ (Real.sqrt t)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (integral_nonneg hT (fun _ _ => norm_nonneg _)),
    Real.norm_of_nonneg ht.1.le]
  exact scaled_error_integral hc ht.1 ht.2.2.1 ht.2.2.2 hT

theorem scaled_norm_integral {a : ℂ} (ht : 0 < t) (ht' : t ≤ 1)
    (ha : ∀ u : ℝ, 0 ≤ u → 1 + u ≤ 4 * ‖(u : ℂ) - a‖) :
    (∫ u in (0 : ℝ)..(Real.sqrt t)⁻¹, ‖density a u‖) ≤ 4 * growth t := by
  let T := (Real.sqrt t)⁻¹
  have hT : 1 ≤ T := one_le_inv₀ (by positivity) |>.mpr
    (by simpa using Real.sqrt_le_sqrt ht')
  have hp (u : ℝ) (hu : 0 ≤ u) : 0 < ‖(u : ℂ) - a‖ := by linarith [ha u hu]
  have hi := (density_continuous (s := Icc 0 T) fun x hx => hp x hx.1).norm
  have hj : ContinuousOn (fun u : ℝ => 4 * (1 + u)⁻¹) (Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀
      (fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one hx.1).ne'))
  have hT' := zero_lt_one.trans_le hT
  refine (integral_mono_on hT'.le (hi.intervalIntegrable_of_Icc hT'.le)
    (hj.intervalIntegrable_of_Icc hT'.le) ?_).trans ?_
  · intro u hu
    rw [density, norm_inv, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (hp _ hu.1)
      (add_pos_of_pos_of_nonneg zero_lt_one hu.1), one_mul]
    exact ha _ hu.1
  have hne : 0 ∉ [[(1 : ℝ) + 0, 1 + T]] := by
    rw [uIcc_of_le (by linarith)]
    simp
  rw [integral_const_mul, integral_comp_add_left (fun u : ℝ => u⁻¹) 1, integral_inv hne,
    add_zero, div_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ Real.log (2 * T) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 - Real.log t / 2 := by
      rw [Real.log_mul (by norm_num) hT'.ne', show T = _ from rfl, Real.log_inv,
        Real.log_sqrt ht.le, sub_eq_add_neg]
    _ ≤ growth t := by
      unfold growth
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
        neg_le_abs (Real.log t), abs_nonneg (Real.log t)]

theorem scaled_norm_bounds (hc : c ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ ({modelPole c, scaledPole c t} : Set ℂ),
      (∫ u in (0 : ℝ)..(Real.sqrt t)⁻¹, ‖density a u‖) ≤ 4 * growth t := by
  filter_upwards [small_angle c] with t ht a ha
  apply scaled_norm_integral ht.1 ht.2.1
  intro u hu
  have hu' := model_re c u
  rw [abs_of_nonneg hu] at hu'
  rcases ha with rfl | ha
  · linarith [model_im hc u]
  rw [mem_singleton_iff] at ha
  rw [ha]
  linarith [model_im hc u, scaled_lower hc ht.1 ht.2.2.1 ht.2.2.2 u]

end PolylogDepth.Angular
