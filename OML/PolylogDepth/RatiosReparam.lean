module

public import OML.PolylogDepth.Radial
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parametrizing a positive ray with a unit source tangent

A line of slope b has the wrong source parametrization unless b = 1.
We use two affine segments, with a single break strictly between zero
and both b and one. The one-dimensional change of variables applies
after deleting the break, which does not affect either integral.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios
open MeasureTheory Set Filter Topology Radial

private theorem omit_point (s : Set ℝ) (c : ℝ) :
    s \ {c} =ᵐ[volume] s := by
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ c := by simp [ae_iff]
  filter_upwards [hn] with x hx
  simp [hx]

/-- Change of variables on the truncated path, for every word. -/
theorem raw_reparam {φ : ℝ → ℝ} (hc : Continuous φ) (hm : StrictMono φ) (c : ℝ)
    (hd : ∀ x, x ≠ c → DifferentiableAt ℝ φ x) (b : ℂ) (w : Word)
    {l r : ℝ} (hlr : l ≤ r) :
    raw (line b ∘ φ) l w r = raw (line b) (φ l) w (φ r) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    let S := Ioc l r \ {c}
    have hs : MeasurableSet S := measurableSet_Ioc.diff (measurableSet_singleton c)
    have hφ (x) (hx : x ∈ S) : HasDerivAt φ (deriv φ x) x := (hd x hx.2).hasDerivAt
    have him : φ '' S =ᵐ[volume] Ioc (φ l) (φ r) := by
      rw [show S = _ from rfl, image_sdiff hm.injective, hc.image_Ioc_of_strictMono hm,
        image_singleton]
      exact omit_point _ _
    rw [raw, raw, intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le (hm.monotone hlr),
      ← setIntegral_congr_set (omit_point (Ioc l r) c), ← setIntegral_congr_set him,
      integral_image_eq_integral_deriv_smul_of_monotoneOn hs
        (fun x hx => (hφ x hx).hasDerivWithinAt) (hm.monotone.monotoneOn S)]
    apply setIntegral_congr_fun hs
    intro x hx
    have hline : HasDerivAt (line b) b (φ x) := by
      have he : DifferentiableAt ℝ (line b) (φ x) := by unfold line; fun_prop
      simpa only [deriv_line] using he.hasDerivAt
    dsimp only [Function.comp_apply]
    rw [(hline.scomp x (hφ x hx)).deriv, deriv_line, ih hx.1.1.le, Complex.real_smul,
      Complex.real_smul, mul_div_assoc, mul_assoc]

/-- The parameter of a ray. The break is at c in the source interval. -/
def parameter (b c x : ℝ) : ℝ :=
  if x ≤ c then x / b else c / b + ((1 - c / b) / (1 - c)) * (x - c)

section Parameter
variable {b c : ℝ}

theorem parameter_left {x : ℝ} (hx : x ≤ c) : parameter b c x = x / b := by simp [parameter, hx]

theorem parameter_right {x : ℝ} (hx : c ≤ x) :
    parameter b c x = c / b + ((1 - c / b) / (1 - c)) * (x - c) := by
  rcases hx.eq_or_lt with rfl | h
  · simp [parameter]
  · simp [parameter, h.not_ge]

theorem parameter_continuous (b c : ℝ) : Continuous (parameter b c) := by
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro x hx
  change x = c at hx
  simp [hx]

theorem parameter_diff (b c : ℝ) (x : ℝ) (hx : x ≠ c) :
    DifferentiableAt ℝ (parameter b c) x := by
  rcases hx.lt_or_gt with hx | hx
  · refine (show DifferentiableAt ℝ (fun y => y / b) x by fun_prop).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact parameter_left hy.le
  · refine (show DifferentiableAt ℝ
      (fun y => c / b + ((1 - c / b) / (1 - c)) * (y - c)) x by fun_prop).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact parameter_right hy.le

theorem parameter_strict (hb : 0 < b) (hc : c < b) (hc' : c < 1) :
    StrictMono (parameter b c) := by
  have hs : 0 < (1 - c / b) / (1 - c) :=
    div_pos (sub_pos.mpr ((div_lt_one hb).mpr hc)) (sub_pos.mpr hc')
  intro x y hxy
  rcases le_or_gt y c with hy | hy
  · rw [parameter_left (hxy.le.trans hy), parameter_left hy]
    exact div_lt_div_of_pos_right hxy hb
  · rw [parameter_right hy.le]
    rcases le_or_gt x c with hx | hx
    · rw [parameter_left hx]
      exact (div_le_div_of_nonneg_right hx hb.le).trans_lt
        (lt_add_of_pos_right _ (mul_pos hs (sub_pos.mpr hy)))
    · rw [parameter_right hx.le]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy c) hs) _

theorem parameter_zero (b : ℝ) (hc : 0 < c) : parameter b c 0 = 0 := by
  rw [parameter_left hc.le, zero_div]

theorem parameter_one (b : ℝ) (hc : c < 1) : parameter b c 1 = 1 := by
  rw [parameter_right hc.le, div_mul_cancel₀ _ (sub_ne_zero.mpr hc.ne'), add_sub_cancel]

theorem parameter_piecewise (b : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, ContDiffOn ℝ 1 (line (b : ℂ) ∘ parameter b c) (Icc (t i.castSucc) (t i.succ)) := by
  refine ⟨2, ![0,c,1], ?_, rfl, rfl, ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hc
    · exact hc'
  · intro i
    have hline : ContDiff ℝ 1 (line (b : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    apply hline.comp_contDiffOn
    fin_cases i
    · exact (show ContDiff ℝ 1 (fun y : ℝ => y / b) by fun_prop).contDiffOn.congr
        (fun _ hx => parameter_left hx.2)
    · exact (show ContDiff ℝ 1
        (fun y : ℝ => c / b + ((1 - c / b) / (1 - c)) * (y - c)) by fun_prop).contDiffOn.congr
        (fun _ hx => parameter_right hx.1)

end Parameter
end PolylogDepth.Ratios
