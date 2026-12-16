module

public import OML.ZetaBeta.Values
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! # The principal branch at i and the Tate period -/

@[expose] public noncomputable section

open Complex
open OAI.NumberTheory.Transcendence

namespace ZetaBeta

theorem liOne_eq : liOne = -(Real.log 2 : ℂ) / 2 + tatePeriod / 8 := by
  have hn : ‖(1 : ℂ) - I‖ = Real.sqrt 2 := by
    norm_num [Complex.norm_def, Complex.normSq_apply]
  have ha : arg (1 - I) = -(Real.pi / 4) := by
    have hs : (-1 : ℝ) / Real.sqrt 2 = Real.sin (-(Real.pi / 4)) := by
      rw [Real.sin_neg, Real.sin_pi_div_four]
      have hp : 0 < Real.sqrt 2 := by positivity
      field_simp
      ring_nf
      norm_num
    rw [arg, hn]
    simp only [sub_re, one_re, I_re, sub_zero, zero_le_one, ite_true, sub_im, one_im, I_im,
      zero_sub, hs]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [liOne, Complex.log, hn, ha, Real.log_sqrt (by norm_num), tatePeriod]
  push_cast
  ring

end ZetaBeta
