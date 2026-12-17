module

public import OML.PolylogDepth.AngularIterated
public import OML.PolylogDepth.AngularScaled

/-!
# The final straight piece of the angular deformation

This part runs from 1 − √t to 1. The proof changes coordinates in
the entire iterated integral, then replaces each form by the model
at a pole over one and by zero for every other letter.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set intervalIntegral
open MeasureTheory (volume)

variable {ι : Type*} {c : ℤ} {z : ℂ} {t : ℝ}

def rescale (t : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ := -(t : ℂ) * f (1 - t*u)

theorem rescale_integral (ht : 0 < t) (f : ℝ → ℂ) (a b : ℝ) :
    (∫ u in a..b, rescale t f u) = ∫ x in (1 - t*a)..(1 - t*b), f x := by
  unfold rescale
  rw [integral_const_mul, integral_comp_mul_left (fun u => f (1 - u)) ht.ne',
    integral_comp_sub_left f 1, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    neg_mul, mul_inv_cancel₀ (by exact_mod_cast ht.ne'), neg_mul, one_mul, ← integral_symm]

theorem iter_rescale (ht : 0 < t) (ω : ι → ℝ → ℂ) (w : List ι) (a b : ℝ) :
    iter (fun i => rescale t (ω i)) a w b = iter ω (1 - t*a) w (1 - t*b) := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih =>
    rw [iter, iter, ← rescale_integral ht]
    apply integral_congr
    intro u _
    simp only [ih, rescale, mul_assoc]

theorem mul_inv_sqrt (ht : 0 < t) : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
  rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr ht).ne', ← sq, Real.sq_sqrt ht.le]

theorem iter_last (ht : 0 < t) (ω : ι → ℝ → ℂ) (w : List ι) :
    iter ω (1 - Real.sqrt t) w 1 =
      iter (fun i => rescale t (ω i)) (Real.sqrt t)⁻¹ w 0 := by
  rw [iter_rescale ht, mul_inv_sqrt ht, mul_zero, sub_zero]

theorem sqrt_limit : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
  (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds

theorem regular_separation (hz : z ≠ 1) (c : ℤ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ Icc 0 (Real.sqrt t)⁻¹,
      ‖1 - z‖ / 2 ≤ ‖((↑(1 - t*u) : ℂ) - deform z (-c) t)‖ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have he := ((tendsto_deform z (-c)).const_sub 1).norm
  filter_upwards [self_mem_nhdsWithin,
    he.eventually_const_lt (show 3 * ‖1 - z‖ / 4 < ‖1 - z‖ by linarith),
    sqrt_limit.eventually_lt_const (show 0 < ‖1 - z‖ / 4 by positivity)] with t ht ht₁ ht₂ u hu
  change 0 < t at ht
  have htu := (mul_le_mul_of_nonneg_left hu.2 ht.le).trans_eq (mul_inv_sqrt ht)
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_right_comm]
  have h := norm_sub_norm_le (1 - deform z (-c) t) (↑(t*u) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.le hu.1)] at h
  linarith

/-- Letters not tending to one, including X, contribute O(√t) in L¹. -/
theorem regular_approx (hz : z ≠ 1) (c : ℤ) :
    Approx (fun t => (Real.sqrt t)⁻¹) (fun _ => 0)
      (fun t => rescale t (density (deform z (-c) t))) (fun _ => 0) := by
  apply Approx.rev
  let δ := ‖1 - z‖ / 2
  have hp : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
  refine ⟨δ⁻¹, by positivity, ?_⟩
  filter_upwards [regular_separation hz c, Ioo_mem_nhdsGT zero_lt_one] with t hs ht
  have ht' : 0 < t := ht.1
  let T := (Real.sqrt t)⁻¹
  have hT : 0 ≤ T := by unfold T; positivity
  let f := rescale t (density (deform z (-c) t))
  have hi : IntervalIntegrable f volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT ?_
    unfold f rescale density
    exact continuousOn_const.mul ((by fun_prop :
      ContinuousOn (fun u : ℝ => (↑(1 - t*u) : ℂ) - deform z (-c) t) (Icc 0 T)).inv₀
      (fun u hu => norm_pos_iff.mp (hp.trans_le (hs _ hu))))
  have hmass : mass f 0 T ≤ δ⁻¹ * Real.sqrt t := by
    rw [mass_of_le hT]
    refine (integral_mono_on hT hi.norm (intervalIntegrable_const (c := t * δ⁻¹)) ?_).trans ?_
    · intro u hu
      simp only [f, rescale, density, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht'.le, norm_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hp.trans_le (hs _ hu)) hp).mpr
        (hs _ hu)) ht'.le
    rw [integral_const, sub_zero, smul_eq_mul, mul_comm, mul_assoc, mul_comm δ⁻¹, ← mul_assoc,
      show T = (Real.sqrt t)⁻¹ from rfl, mul_inv_sqrt ht', mul_comm]
  have hg : Real.sqrt t ≤ growth t :=
    (Real.sqrt_le_one.mpr ht.2.le).trans (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨hi, intervalIntegrable_const,
    hmass.trans (mul_le_mul_of_nonneg_left hg (by positivity)), ?_, ?_⟩
  · rw [mass_of_le hT]
    simp only [Pi.zero_apply, norm_zero, integral_zero]
    exact mul_nonneg (by positivity) ((Real.sqrt_nonneg _).trans hg)
  · simpa only [sub_zero] using hmass

/-- The nonzero model on the last piece has pole ic. -/
theorem singular_approx (hc : c ≠ 0) :
    Approx (fun t => (Real.sqrt t)⁻¹) (fun _ => 0)
      (fun t => rescale t (density (deform 1 (-c) t))) (fun _ => density (modelPole c)) := by
  apply Approx.rev
  refine ⟨max 4 (Real.pi * (c : ℝ)^2), by positivity, ?_⟩
  filter_upwards [small_angle c, scaled_norm_bounds hc] with t ht hb
  have ht' := ht.1
  have he : rescale t (density (deform 1 (-c) t)) = density (scaledPole c t) := by
    funext u
    rw [deform, one_mul]
    exact density_scale _ ht' u
  rw [he]
  have hT : 0 ≤ (Real.sqrt t)⁻¹ := by positivity
  have hm (u : ℝ) := zero_lt_one.trans_le (model_im hc u)
  have hs (u : ℝ) := (half_pos (hm u)).trans_le (scaled_lower hc ht' ht.2.2.1 ht.2.2.2 u)
  have hg : 0 ≤ growth t := by unfold growth; positivity
  refine ⟨(density_continuous fun u _ => hs u).intervalIntegrable_of_Icc hT,
    (density_continuous fun u _ => hm u).intervalIntegrable_of_Icc hT, ?_, ?_, ?_⟩
  · rw [mass_of_le hT]
    exact (hb _ (by simp)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hg)
  · rw [mass_of_le hT]
    exact (hb _ (by simp)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hg)
  · rw [mass_of_le hT]
    exact (scaled_error_integral hc ht' ht.2.2.1 ht.2.2.2 hT).trans
      (mul_le_mul (le_max_right ..) (small_sqrt ht'.le ht.2.1) ht'.le (by positivity))

def movingForm (z : ι → ℂ) (c : ι → ℤ) (t : ℝ) (i : ι) : ℝ → ℂ :=
  density (deform (z i) (-c i) t)

def lastForm (z : ι → ℂ) (c : ι → ℤ) (i : ι) : ℝ → ℂ :=
  if z i = 1 then density (modelPole (c i)) else 0

/-- The simultaneous replacement on the final piece for arbitrary words.
Only speeds at letters over one need to be nonzero. -/
theorem last_error (z : ι → ℂ) (c : ι → ℤ) (w : List ι)
    (hc : ∀ i ∈ w, z i = 1 → c i ≠ 0) :
    LogBound Real.sqrt (fun t =>
      iter (movingForm z c t) (1 - Real.sqrt t) w 1 -
      iter (lastForm z c) (Real.sqrt t)⁻¹ w 0) := by
  have h (i : ι) (hi : i ∈ w) : Approx (fun t => (Real.sqrt t)⁻¹) (fun _ => 0)
      (fun t => rescale t (movingForm z c t i)) (fun _ => lastForm z c i) := by
    unfold movingForm lastForm
    split_ifs with he
    · rw [he]
      exact singular_approx (hc i hi he)
    exact regular_approx he _
  apply (iter_approx (Ω := fun t i => rescale t (movingForm z c t i))
    (Η := fun _ => lastForm z c) h).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [iter_last (show 0 < t from ht)]

theorem iter_zero_letter {ω : ι → ℝ → ℂ} {i : ι} {w : List ι} (hi : i ∈ w)
    (hz : ω i = 0) (a b : ℝ) : iter ω a w b = 0 := by
  induction w generalizing b with
  | nil => simp at hi
  | cons j w ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [iter, hz]
    simp [iter, ih hi]

/-- Every last piece containing an X or another regular letter disappears
from the constant term. -/
theorem last_zero (z : ι → ℂ) (c : ι → ℤ) (w : List ι)
    (hc : ∀ i ∈ w, z i = 1 → c i ≠ 0) (h : ∃ i ∈ w, z i ≠ 1) :
    Expansion (fun t => iter (movingForm z c t) (1 - Real.sqrt t) w 1) 0 := by
  obtain ⟨i, hi, hz⟩ := h
  have he : lastForm z c i = 0 := by simp [lastForm, hz]
  simpa only [Expansion, iter_zero_letter hi he, Polynomial.eval_zero] using last_error z c w hc

end PolylogDepth.Angular
