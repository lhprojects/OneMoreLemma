module

public import OML.PolylogDepth.RadialLimit
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# An integrable bound at the source tangent

On a smooth path γ(t) = q(t)t with q nowhere zero, the form dγ/γ
has at most a simple pole. For each nonempty word ending in a Y,
the inner integral is O(x) uniformly in the lower cutoff. This bound
justifies the source limit even when the next letter is X.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Disk
open Filter MeasureTheory Metric Set Topology

/-- A curve inside the open disk until its endpoint. -/
structure Curve (R : ℝ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 γ
  factor : ∃ q : ℝ → ℂ, Continuous q ∧ (∀ t, q t ≠ 0) ∧ ∀ t, γ t = q t * (t : ℂ)
  inside : ∀ t ∈ Ico (0 : ℝ) 1, ‖γ t‖ < R

/-- Bounds and limits for an iterated integral along a fixed curve. -/
structure Integral (γ : ℝ → ℂ) (w : Word) (F : ℂ → ℂ) : Prop where
  cont : ∀ {u r : ℝ}, 0 < u → u ≤ r → r < 1 → ContinuousOn (raw γ u w) (Icc u r)
  bound : ∀ {r : ℝ}, 0 < r → r < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {u x : ℝ}, 0 < u → u ≤ x → x ≤ r →
    ‖raw γ u w x‖ ≤ C ∧ (w ≠ [] → ‖raw γ u w x‖ ≤ C * x)
  limit : ∀ {r : ℝ}, 0 < r → r < 1 →
    Tendsto (fun u => raw γ u w r) (𝓝[>] 0) (𝓝 (F (γ r)))

variable {R : ℝ} {γ : ℝ → ℂ} {w : Word} {F G : ℂ → ℂ} {a : Option Pole}

theorem Curve.zero (h : Curve R γ) : γ 0 = 0 := by
  obtain ⟨q,_,_,he⟩ := h.factor
  simp [he]

theorem Curve.ne_zero (h : Curve R γ) {t : ℝ} (ht : 0 < t) : γ t ≠ 0 := by
  obtain ⟨q,_,hn,he⟩ := h.factor
  rw [he]
  exact mul_ne_zero (hn _) (Complex.ofReal_ne_zero.mpr ht.ne')

theorem Curve.ne_pole (h : Curve R γ) {p : Pole} (hp : R ≤ ‖letterPole (some p)‖)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : γ t ≠ letterPole (some p) :=
  fun e => (h.inside t ht).not_ge (e.symm ▸ hp)

theorem Curve.mem (h : Curve R γ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    γ t ∈ ball (0 : ℂ) R := by
  simpa [mem_ball] using h.inside t ht

def form (γ : ℝ → ℂ) (a : Option Pole) (x : ℝ) : ℂ :=
  deriv γ x / (γ x - letterPole a)

theorem Curve.cont_form (h : Curve R γ) (ha : ∀ p, a = some p → R ≤ ‖letterPole (some p)‖)
    {u r : ℝ} (hu : 0 < u) (hr : r < 1) :
    ContinuousOn (form γ a) (Icc u r) := by
  refine (h.smooth.continuous_deriv le_rfl).continuousOn.div
    (h.smooth.continuous.sub continuous_const).continuousOn ?_
  intro x hx
  have hx' := hu.trans_le hx.1
  apply sub_ne_zero.mpr
  cases a with
  | none => exact h.ne_zero hx'
  | some p => exact h.ne_pole (ha p rfl) ⟨hx'.le,hx.2.trans_lt hr⟩

theorem Curve.bound_form (h : Curve R γ) (hw : Integral γ w F)
    (ha : ∀ p, a = some p → R ≤ ‖letterPole (some p)‖) (hx : a = none → w ≠ [])
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u x : ℝ}, 0 < u → u ≤ x → x ≤ r →
      ‖form γ a x * raw γ u w x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := hw.bound hr hr'
  have hd := h.smooth.continuous_deriv le_rfl
  cases a with
  | some p =>
    have hcont : ContinuousOn (form γ (some p)) (Icc 0 r) :=
      hd.continuousOn.div (h.smooth.continuous.sub continuous_const).continuousOn
        (fun _ ht => sub_ne_zero.mpr (h.ne_pole (ha p rfl) ⟨ht.1,ht.2.trans_lt hr'⟩))
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hr.le⟩)
    refine ⟨D*C, mul_nonneg hD₀ hC, ?_⟩
    intro u x hu hux hxr
    rw [norm_mul]
    exact mul_le_mul (hD _ ⟨hu.le.trans hux,hxr⟩) (hb hu hux hxr).1 (norm_nonneg _) hD₀
  | none =>
    obtain ⟨q,hq,hqn,he⟩ := h.factor
    have hcont : ContinuousOn (fun x => deriv γ x / q x) (Icc 0 r) :=
      (hd.div hq hqn).continuousOn
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hr.le⟩)
    refine ⟨D*C, mul_nonneg hD₀ hC, ?_⟩
    intro u x hu hux hxr
    have hx' := hu.trans_le hux
    rw [form, letterPole, sub_zero, he, div_mul_eq_div_div, div_mul_eq_mul_div,
      norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx'.le, div_le_iff₀ hx', mul_assoc]
    exact mul_le_mul (hD _ ⟨hx'.le,hxr⟩) ((hb hu hux hxr).2 (hx rfl)) (norm_nonneg _) hD₀

theorem Integral.prepend (h : Curve R γ) (hw : Integral γ w F)
    (ha : ∀ p, a = some p → R ≤ ‖letterPole (some p)‖) (hx : a = none → w ≠ [])
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ x in (0 : ℝ)..r, form γ a x * F (γ x)) = G (γ r)) :
    Integral γ (a :: w) G := by
  have fact (u : ℝ) : raw γ u (a :: w) = fun r => ∫ x in u..r, form γ a x * raw γ u w x := by
    funext r
    rw [raw]
    rfl
  constructor
  · intro u r hu hur hr
    rw [fact]
    have hc := (h.cont_form ha hu hr).mul (hw.cont hu hur hr)
    rw [← uIcc_of_le hur] at hc ⊢
    exact intervalIntegral.continuousOn_primitive_interval' hc.intervalIntegrable left_mem_uIcc
  · intro r hr hr'
    obtain ⟨C,hC,hb⟩ := h.bound_form hw ha hx hr hr'
    refine ⟨C,hC,?_⟩
    intro u x hu hux hxr
    have hh : ‖raw γ u (a :: w) x‖ ≤ C * x := by
      rw [fact]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
      · intro t ht
        rw [uIoc_of_le hux] at ht
        exact hb hu ht.1.le (ht.2.trans hxr)
      · rw [abs_of_nonneg (sub_nonneg.mpr hux)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hu.le) hC
    exact ⟨hh.trans (mul_le_of_le_one_right hC (hxr.trans hr'.le)),fun _ => hh⟩
  · intro r hr hr'
    obtain ⟨C,hC,hb⟩ := h.bound_form hw ha hx hr hr'
    simp_rw [fact, ← hg r ⟨hr,hr'⟩]
    refine Radial.varying_lower hr (fun u x => form γ a x * raw γ u w x)
      (fun x => form γ a x * F (γ x))
      (fun _ hu => (h.cont_form ha hu.1 hr').mul (hw.cont hu.1 hu.2.le hr'))
      ⟨C,hC,fun _ hu _ ht => hb hu.1 ht.1.le ht.2⟩ ?_
    exact fun x ht => (hw.limit ht.1 (ht.2.trans_lt hr')).const_mul (form γ a x)

end PolylogDepth.Ratios.Disk
