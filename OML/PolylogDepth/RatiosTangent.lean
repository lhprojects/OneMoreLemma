module

public import OML.PolylogDepth.RatiosPrimitives
public import OML.PolylogDepth.Radial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A radial path to an arbitrary nonzero algebraic endpoint

For a complex endpoint b the literal line t ↦ bt has initial tangent b.
A smooth transition in the logarithm changes the direction within an
arbitrarily small disk around zero. The resulting path starts as t ↦ t
and agrees identically with the prescribed ray after the transition.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ratios.Disk
open Filter Set Topology Radial

variable {b : ℂ} {δ : ℝ}

/-- The size of the initial transition. -/
structure Cutoff (b : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  small : max 1 ‖b‖ * δ < ‖b‖

theorem exists_cutoff (hb : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, Cutoff b δ ∧ δ < ε := by
  have hm : 0 < max 1 ‖b‖ := lt_max_of_lt_left zero_lt_one
  obtain ⟨δ,hδ,ht⟩ := exists_between
    (lt_min (lt_min zero_lt_one (div_pos (norm_pos_iff.mpr hb) hm)) hε)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp ht).1
  exact ⟨δ,⟨hδ,h₁,by rw [mul_comm]; exact (lt_div_iff₀ hm).mp h₂⟩,(lt_min_iff.mp ht).2⟩

def turn (b : ℂ) (δ t : ℝ) : ℂ :=
  Complex.exp ((Real.smoothTransition (2 * t / δ - 1) : ℂ) * Complex.log b)

/-- A unit initial segment, a smooth rotation with rescaling, and the original ray. -/
def path (b : ℂ) (δ t : ℝ) : ℂ := turn b δ t * (t : ℂ)

theorem path_initial (h : Cutoff b δ) {t : ℝ} (ht : t ≤ δ / 2) :
    path b δ t = (t : ℂ) := by
  have he : 2 * t / δ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ h.pos).mpr (by linarith))
  simp [path, turn, Real.smoothTransition.zero_of_nonpos he]

theorem path_line (hb : b ≠ 0) (h : Cutoff b δ) {t : ℝ} (ht : δ ≤ t) :
    path b δ t = line b t := by
  have he : 1 ≤ 2 * t / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ h.pos]
    linarith
  simp [path, turn, Real.smoothTransition.one_of_one_le he, Complex.exp_log hb, line]

theorem turn_norm (hb : b ≠ 0) (δ t : ℝ) : ‖turn b δ t‖ ≤ max 1 ‖b‖ := by
  unfold turn
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]
  rcases le_total (Real.log ‖b‖) 0 with h | h
  · exact (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) h)).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h (Real.smoothTransition.le_one _))).trans_eq
      (Real.exp_log (norm_pos_iff.mpr hb))

theorem turn_smooth (b : ℂ) (δ : ℝ) : ContDiff ℝ 1 (turn b δ) := by
  have tr : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.smoothTransition (2 * t / δ - 1)) :=
    tr.comp (by fun_prop)
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp he).mul contDiff_const)

theorem path_curve (hb : b ≠ 0) (h : Cutoff b δ) : Curve ‖b‖ (path b δ) where
  smooth := (turn_smooth b δ).mul Complex.ofRealCLM.contDiff
  factor := ⟨turn b δ, (turn_smooth b δ).continuous, fun _ => Complex.exp_ne_zero _, fun _ => rfl⟩
  inside := by
    intro t ht
    rcases le_or_gt δ t with he | he
    · rw [path_line hb h he, line, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hb) ht.2
    · rw [path, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul (turn_norm hb δ t) he.le ht.1 (le_max_of_le_left zero_le_one)).trans_lt
        h.small

theorem line_curve (hb : b ≠ 0) : Curve ‖b‖ (line b) where
  smooth := contDiff_const.mul Complex.ofRealCLM.contDiff
  factor := ⟨fun _ => b,continuous_const,fun _ => hb,fun _ => rfl⟩
  inside := by
    intro t ht
    rw [line, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hb) ht.2

theorem ratio_le_iff {p : Pole} : ‖ratio b p‖ ≤ 1 ↔ ‖b‖ ≤ ‖letterPole (some p)‖ := by
  rw [ratio, norm_div, div_le_one (norm_pos_iff.mpr (pole_ne p))]

variable {d : ℕ}

theorem endpoint_ne (β : Pole) : ((β : k) : ℂ) ≠ 0 := pole_ne β

/-- At every endpoint the final tangent scalar is −b when it is needed. -/
def radialPath (β : Pole) (a : Fin d → Pole)
    (ha : ∀ i, ‖ratio ((β : k) : ℂ) (a i)‖ ≤ 1)
    (h : Cutoff ((β : k) : ℂ) δ) : PathData where
  S := Finset.univ.image a
  b := β
  v := -β
  γ := path ((β : k) : ℂ) δ
  piecewise := by
    refine ⟨1,fun i => (i.val : ℝ),?_,by simp,by simp,?_⟩
    · exact fun _ _ he => Nat.cast_lt.mpr he
    · exact fun _ => (path_curve (endpoint_ne β) h).smooth.contDiffOn
  source := (path_curve (endpoint_ne β) h).zero
  target := by rw [path_line (endpoint_ne β) h h.lt_one.le]; simp [line]
  avoids := by
    intro t ht
    have hc := path_curve (endpoint_ne β) h
    refine ⟨hc.ne_zero ht.1,?_⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hc.ne_pole (ratio_le_iff.mp (ha i)) ⟨ht.1.le,ht.2⟩
  initial := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos h.pos)] with t ht
    exact path_initial h ht.2.le
  terminal := by
    intro _
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h.lt_one)] with t ht
    rw [path_line (endpoint_ne β) h (show δ ≤ 1 - t by linarith [ht.2])]
    simp [line, letterPole]
    ring

end PolylogDepth.Ratios.Disk
