import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import OML.EulerFibonacci.CutoffBounds

/-! # Differentiating nested integrals on a fixed compact interval -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

variable {α : Type*}

private def cutoffPrimitive {a b : ℝ} (hab : a ≤ b) : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => ∫ s in a..(t : ℝ), f (projIcc a b hab s),
        (continuous_primitive
          (fun u v => (f.continuous.comp continuous_projIcc).intervalIntegrable u v) a).comp
            continuous_subtype_val⟩
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        ext t
        exact intervalIntegral.integral_smul c _ }
    (b - a) (by
      intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg f))).mpr
      intro t
      calc
        ‖∫ s in a..(t : ℝ), f (projIcc a b hab s)‖ ≤ ‖f‖ * |(t : ℝ) - a| :=
          norm_integral_le_of_norm_le_const (fun s _ => f.norm_coe_le_norm (projIcc a b hab s))
        _ ≤ (b - a) * ‖f‖ := by
          rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_comm ‖f‖]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right t.property.2 a) (norm_nonneg f))

private theorem cutoffPrimitive_apply {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) (t : Icc a b) :
    cutoffPrimitive hab f t = ∫ s in a..(t : ℝ), f (projIcc a b hab s) := rfl

private def profile {a b : ℝ} (hab : a ≤ b) (f : α → C(Icc a b, ℝ)) :
    List α → C(Icc a b, ℝ)
  | [] => 1
  | p :: w => cutoffPrimitive hab (f p * profile hab f w)

private def profileVariation {a b : ℝ} (hab : a ≤ b) (f df : α → C(Icc a b, ℝ)) :
    List α → C(Icc a b, ℝ)
  | [] => 0
  | p :: w => cutoffPrimitive hab (df p * profile hab f w + f p * profileVariation hab f df w)

/-- The derivative of the integral with respect to the parameter is the
sum of the slot variations, starting with the outermost slot. -/
def cutoffVariation (f df : α → ℝ → ℝ) (a : ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | p :: w, b => ∫ t in a..b, df p t * iteratedCutoff f a w t + f p t * cutoffVariation f df a w t

private theorem profile_apply {a b : ℝ} (hab : a ≤ b) (f : α → C(Icc a b, ℝ))
    (w : List α) (t : Icc a b) :
    profile hab f w t = iteratedCutoff (fun p u => f p (projIcc a b hab u)) a w t := by
  induction w generalizing t with
  | nil => rfl
  | cons p w ih =>
    rw [profile, cutoffPrimitive_apply, iteratedCutoff]
    apply integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans t.property.2⟩
    simp only [ContinuousMap.mul_apply, ih, projIcc_of_mem _ hu']

private theorem profileVariation_apply {a b : ℝ} (hab : a ≤ b)
    (f df : α → C(Icc a b, ℝ)) (w : List α) (t : Icc a b) :
    profileVariation hab f df w t =
      cutoffVariation (fun p u => f p (projIcc a b hab u))
        (fun p u => df p (projIcc a b hab u)) a w t := by
  induction w generalizing t with
  | nil => rfl
  | cons p w ih =>
    rw [profileVariation, cutoffPrimitive_apply, cutoffVariation]
    apply integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans t.property.2⟩
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, profile_apply, ih,
      projIcc_of_mem _ hu']

private theorem hasDerivAt_profile {a b z : ℝ} (hab : a ≤ b)
    {f : ℝ → α → C(Icc a b, ℝ)} {df : α → C(Icc a b, ℝ)}
    (w : List α) (hd : ∀ p ∈ w, HasDerivAt (fun s => f s p) (df p) z) :
    HasDerivAt (fun s => profile hab (f s) w) (profileVariation hab (f z) df w) z := by
  induction w with
  | nil => exact hasDerivAt_const _ _
  | cons a w ih =>
    exact (cutoffPrimitive hab).hasFDerivAt.comp_hasDerivAt z
      ((hd a List.mem_cons_self).mul (ih fun p hp => hd p (List.mem_cons_of_mem _ hp)))

private def constantProfile {a b : ℝ} : ℝ →L[ℝ] C(Icc a b, ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

@[simp] private theorem constantProfile_apply {a b : ℝ} (x : ℝ) (t : Icc a b) :
    (constantProfile x : C(Icc a b, ℝ)) t = x := by simp [constantProfile, smul_eq_mul]

private def reciprocalProfile {a b : ℝ} (p : ℝ) : C(Icc a b, ℝ) :=
  Ring.inverse (⟨Subtype.val, continuous_subtype_val⟩ - constantProfile p)

private theorem reciprocalProfile_isUnit {a b p : ℝ} (hp : ∀ t ∈ Icc a b, t ≠ p) :
    IsUnit ((⟨Subtype.val, continuous_subtype_val⟩ : C(Icc a b, ℝ)) - constantProfile p) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun t => by simpa using sub_ne_zero.mpr (hp t t.property)

private theorem reciprocalProfile_apply {a b p : ℝ} (hp : ∀ t ∈ Icc a b, t ≠ p) (t : Icc a b) :
    reciprocalProfile p t = (t.val - p)⁻¹ := by
  obtain ⟨u, hu⟩ := reciprocalProfile_isUnit hp
  unfold reciprocalProfile
  rw [← hu, Ring.inverse_unit]
  have h := congrArg (fun w : C(Icc a b, ℝ) => w t) u.val_inv
  change (↑u : C(Icc a b, ℝ)) t * (↑u⁻¹ : C(Icc a b, ℝ)) t = 1 at h
  rw [hu] at h
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, constantProfile_apply] at h
  exact inv_eq_of_mul_eq_one_right h |>.symm

private theorem hasDerivAt_reciprocalProfile {a b z v : ℝ} {p : ℝ → ℝ}
    (hd : HasDerivAt p v z) (hp : ∀ t ∈ Icc a b, t ≠ p z) :
    HasDerivAt (fun s => (reciprocalProfile (p s) : C(Icc a b, ℝ)))
      (constantProfile v * reciprocalProfile (p z) ^ 2) z := by
  have hc := (constantProfile (a := a) (b := b)).hasFDerivAt.comp_hasDerivAt z hd
  let t : C(Icc a b, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : HasDerivAt (fun s => t - constantProfile (p s)) (-constantProfile v) z := hc.const_sub t
  obtain ⟨u, hu⟩ := reciprocalProfile_isUnit hp
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq z he hu
  change HasDerivAt (fun s => reciprocalProfile (p s)) _ z at hi
  convert hi using 1
  have hh : reciprocalProfile (p z) = (↑u⁻¹ : C(Icc a b, ℝ)) := by
    unfold reciprocalProfile
    rw [← hu, Ring.inverse_unit]
  rw [hh]
  ext s
  simp [ContinuousLinearMap.mulLeftRight_apply, pow_two, mul_assoc, mul_comm, mul_left_comm]

theorem cutoffVariation_congr {f g df dg : α → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (w : List α)
    (h : ∀ p ∈ w, ∀ t ∈ Icc a b, f p t = g p t)
    (hd : ∀ p ∈ w, ∀ t ∈ Icc a b, df p t = dg p t) :
    cutoffVariation f df a w b = cutoffVariation g dg a w b := by
  induction w generalizing b with
  | nil => rfl
  | cons p w ih =>
    rw [cutoffVariation, cutoffVariation]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    have h₁ (q : α) (hq : q ∈ w) (x : ℝ) (hx : x ∈ Icc a t) :=
      h q (List.mem_cons_of_mem _ hq) x (Icc_subset_Icc_right ht.2 hx)
    have h₂ (q : α) (hq : q ∈ w) (x : ℝ) (hx : x ∈ Icc a t) :=
      hd q (List.mem_cons_of_mem _ hq) x (Icc_subset_Icc_right ht.2 hx)
    rw [h p List.mem_cons_self t ht, hd p List.mem_cons_self t ht,
      iteratedCutoff_congr ht.1 w h₁, ih ht.1 h₁ h₂]

/-- On a compact cutoff interval where the poles are avoided locally,
differentiation passes through every integral and marks one slot at a time. -/
theorem hasDerivAt_cutoffIntegral {a b z : ℝ} (hab : a ≤ b) (pole : ℝ → α → ℝ) (v : α → ℝ)
    (w : List α)
    (hd : ∀ p ∈ w, HasDerivAt (fun s => pole s p) (v p) z)
    (hp : ∀ᶠ s in 𝓝 z, ∀ p ∈ w, ∀ t ∈ Icc a b, t ≠ pole s p) :
    HasDerivAt (fun s => cutoffIntegral a (w.map (pole s)) b)
      (cutoffVariation (fun p t => (t - pole z p)⁻¹)
        (fun p t => v p * (t - pole z p)⁻¹ ^ 2) a w b) z := by
  let f (s : ℝ) (p : α) : C(Icc a b, ℝ) := reciprocalProfile (pole s p)
  let df (p : α) : C(Icc a b, ℝ) := constantProfile (v p) * reciprocalProfile (pole z p) ^ 2
  let y : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  have h := (ContinuousMap.evalCLM (R := ℝ) y).hasFDerivAt.comp_hasDerivAt z
    (hasDerivAt_profile hab (f := f) (df := df) w
      (fun p hw => hasDerivAt_reciprocalProfile (hd p hw) (hp.self_of_nhds p hw)))
  change HasDerivAt (fun s => profile hab (f s) w y) (profileVariation hab (f z) df w y) z at h
  have hval : profileVariation hab (f z) df w y =
      cutoffVariation (fun p t => (t - pole z p)⁻¹) (fun p t => v p * (t - pole z p)⁻¹ ^ 2) a w b := by
    rw [profileVariation_apply]
    apply cutoffVariation_congr hab w
    · intro p hw t ht
      rw [show f z p = reciprocalProfile (pole z p) from rfl, reciprocalProfile_apply (hp.self_of_nhds p hw)]
      simp [projIcc_of_mem _ ht]
    · intro p hw t ht
      simp only [df, ContinuousMap.mul_apply, ContinuousMap.pow_apply, constantProfile_apply,
        reciprocalProfile_apply (hp.self_of_nhds p hw), projIcc_of_mem _ ht]
  rw [hval] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hp] with s hs
  rw [profile_apply, ← iteratedCutoff_poles]
  exact iteratedCutoff_congr hab w (fun p hw t ht => by
    rw [show f s p = reciprocalProfile (pole s p) from rfl, reciprocalProfile_apply (hs p hw)]
    simp [projIcc_of_mem _ ht])

end

end EulerFibonacci
