import OAI.NumberTheory.Transcendence.Exponential.Fields.Gamma
import OML.ReciprocalGamma.FractionalParts
import Mathlib.Tactic.LinearCombination

/-! Reflection and multiplication give all three Gamma identities needed at the small denominators. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential
open scoped BigOperators

def gammaProduct (m : ℕ) (s : ℝ) : ℝ :=
  ∏ j ∈ Finset.range m, Real.Gamma ((s + j) / m)

/-- Gauss multiplication in a form normalized by substituting s = 1. -/
def GaussMultiplication : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {s : ℝ}, 0 < s →
    gammaProduct m s = Real.Gamma s * (m : ℝ) ^ (1 - s) * gammaProduct m 1

def gammaReciprocal (n : ℕ) : ℂ := Complex.Gamma (reciprocal n)

theorem gammaReciprocal_ne_zero {n : ℕ} (hn : 0 < n) : gammaReciprocal n ≠ 0 := by
  have hr : 0 < reciprocal n := by unfold reciprocal; positivity
  exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hr)

private theorem gammaClass_one : gammaClass 1 = 0 := by simp [gammaClass, Complex.Gamma_one]

private theorem gammaClass_half : gammaClass (1 / 2) + gammaClass (1 / 2) = mclass Real.pi := by
  have h := gammaClass_reflect (x := 1 / 2) (by norm_num)
  convert h using 2
  norm_num

private def normalizedClass (x : ℚ) : MClass := gammaClass x - gammaClass (1 / 2)

private theorem normalized_reflection {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    normalizedClass (1 - x) = - normalizedClass x := by
  unfold normalizedClass
  linear_combination (norm := abel) gammaClass_reflect hx - gammaClass_half

private theorem mclass_rpow_nat (m : ℕ) (x : ℚ) :
    mclass (((m : ℝ) ^ (x : ℝ) : ℝ) : ℂ) = 0 := by
  have h : mclass (m : ℂ) = 0 := mclass_eq_zero.mpr (qbar.natCast_mem m)
  rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, Complex.ofReal_ratCast,
    mclass_cpow, h, smul_zero]

theorem gammaProduct_pos {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    0 < gammaProduct m s := by
  apply Finset.prod_pos
  intro j _
  apply Real.Gamma_pos_of_pos
  positivity

private theorem class_gammaProduct {m : ℕ} (hm : 0 < m) {x : ℚ} (hx : 0 < x) :
    mclass (gammaProduct m x : ℂ) = ∑ j ∈ Finset.range m, gammaClass ((x + j) / m) := by
  unfold gammaProduct
  rw [Complex.ofReal_prod, mclass_prod]
  · simp only [gammaClass, ← Complex.Gamma_ofReal, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ratCast, Complex.ofReal_natCast]
  · intro j _
    have h : (0 : ℝ) < ((x : ℝ) + j) / m := by positivity
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos h).ne'

private theorem class_distribution (gauss : GaussMultiplication) {m : ℕ} (hm : 0 < m)
    {x : ℚ} (hx : 0 < x) :
    (∑ j ∈ Finset.range m, gammaClass ((x + j) / m)) =
      gammaClass x + ∑ j ∈ Finset.range m, gammaClass ((1 + j) / m) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have h := congrArg (fun y : ℝ => mclass (y : ℂ)) (gauss m hm hxR)
  have hg : ((Real.Gamma x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hxR).ne'
  have hpow : (((m : ℝ) ^ (1 - (x : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hm) _).ne'
  have hbase : (gammaProduct m 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gammaProduct_pos hm one_pos).ne'
  have hzero : mclass (((m : ℝ) ^ (1 - (x : ℝ)) : ℝ) : ℂ) = 0 := by
    simpa only [Rat.cast_sub, Rat.cast_one] using mclass_rpow_nat m (1 - x)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mclass_mul (mul_ne_zero hg hpow) hbase,
    mclass_mul hg hpow, hzero, add_zero, class_gammaProduct hm hx, ← Complex.Gamma_ofReal,
    Complex.ofReal_ratCast] at h
  have h₁ := class_gammaProduct hm (x := 1) (by norm_num)
  rw [Rat.cast_one] at h₁
  exact h.trans (congrArg (gammaClass x + ·) h₁)

private theorem twice_normalized (gauss : GaussMultiplication) {x : ℚ} (hx : 0 < x) :
    normalizedClass (x / 2) + normalizedClass ((x + 1) / 2) = normalizedClass x := by
  have h := class_distribution gauss (m := 2) (by decide) hx
  norm_num [Finset.sum_range_succ, gammaClass_one] at h
  unfold normalizedClass
  linear_combination (norm := abel) h

private theorem three_normalized (gauss : GaussMultiplication) {x : ℚ} (hx : 0 < x) :
    normalizedClass (x / 3) + normalizedClass ((x + 1) / 3) + normalizedClass ((x + 2) / 3) =
      normalizedClass x := by
  have h := class_distribution gauss (m := 3) (by decide) hx
  have hr := gammaClass_reflect (x := 1 / 3) (by norm_num)
  norm_num [Finset.sum_range_succ, gammaClass_one] at h hr
  unfold normalizedClass
  linear_combination (norm := abel) h + hr - gammaClass_half

private theorem five_normalized (gauss : GaussMultiplication) {x : ℚ} (hx : 0 < x) :
    normalizedClass (x / 5) + normalizedClass ((x + 1) / 5) + normalizedClass ((x + 2) / 5) +
      normalizedClass ((x + 3) / 5) + normalizedClass ((x + 4) / 5) = normalizedClass x := by
  have h := class_distribution gauss (m := 5) (by decide) hx
  have hr₁ := gammaClass_reflect (x := 1 / 5) (by norm_num)
  have hr₂ := gammaClass_reflect (x := 2 / 5) (by norm_num)
  norm_num [Finset.sum_range_succ, gammaClass_one] at h hr₁ hr₂
  unfold normalizedClass
  linear_combination (norm := abel) h + hr₁ + hr₂ - gammaClass_half - gammaClass_half

private theorem normalized_six (gauss : GaussMultiplication) :
    normalizedClass (1 / 6) = 2 • normalizedClass (1 / 3) := by
  have h := twice_normalized gauss (x := 1 / 3) (by norm_num)
  have hr := normalized_reflection (x := 1 / 3) (by norm_num)
  norm_num at h hr
  linear_combination (norm := abel) h - hr

private theorem normalized_twelve (gauss : GaussMultiplication) :
    2 • normalizedClass (1 / 12) = normalizedClass (1 / 6) + 2 • normalizedClass (1 / 4) := by
  have h₂ := twice_normalized gauss (x := 1 / 6) (by norm_num)
  have h₃ := three_normalized gauss (x := 1 / 4) (by norm_num)
  have hr₅ := normalized_reflection (x := 5 / 12) (by norm_num)
  have hr₄ := normalized_reflection (x := 1 / 4) (by norm_num)
  norm_num at h₂ h₃ hr₅ hr₄
  linear_combination (norm := abel) h₂ + h₃ - hr₅ - hr₄

private theorem normalized_thirty (gauss : GaussMultiplication) :
    2 • normalizedClass (1 / 30) = normalizedClass (1 / 6) + 2 • normalizedClass (1 / 5) := by
  have h₂ := twice_normalized gauss (x := 1 / 15) (by norm_num)
  have h₃₁ := three_normalized gauss (x := 1 / 5) (by norm_num)
  have h₃₂ := three_normalized gauss (x := 2 / 5) (by norm_num)
  have h₅ := five_normalized gauss (x := 1 / 3) (by norm_num)
  have hr₇ := normalized_reflection (x := 7 / 15) (by norm_num)
  have hr₄ := normalized_reflection (x := 4 / 15) (by norm_num)
  have hr₂ := normalized_reflection (x := 2 / 15) (by norm_num)
  have hr₃ := normalized_reflection (x := 1 / 3) (by norm_num)
  have hr₅ := normalized_reflection (x := 1 / 5) (by norm_num)
  norm_num at h₂ h₃₁ h₃₂ h₅ hr₇ hr₄ hr₂ hr₃ hr₅
  linear_combination (norm := abel) h₂ + h₂ + h₃₁ + h₃₂ + h₅ -
    hr₇ - hr₇ - hr₄ - hr₂ - hr₃ - hr₅ - normalized_six gauss

theorem gamma_monomial_relations_of_gauss (gauss : GaussMultiplication) :
    ∃ (a b c : qbar),
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      (Real.pi : ℂ) * gammaReciprocal 6 ^ 2 = (a : ℂ) * gammaReciprocal 3 ^ 4 ∧
      (Real.pi : ℂ) * gammaReciprocal 12 ^ 4 =
        (b : ℂ) * (gammaReciprocal 6 ^ 2 * gammaReciprocal 4 ^ 4) ∧
      (Real.pi : ℂ) * gammaReciprocal 30 ^ 4 =
        (c : ℂ) * (gammaReciprocal 6 ^ 2 * gammaReciprocal 5 ^ 4) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg (n : ℕ) (hn : 0 < n) (j : ℕ) : gammaReciprocal n ^ j ≠ 0 :=
    pow_ne_zero _ (gammaReciprocal_ne_zero hn)
  have h₆ : mclass ((Real.pi : ℂ) * gammaReciprocal 6 ^ 2) = mclass (gammaReciprocal 3 ^ 4) := by
    rw [mclass_mul hp (hg 6 (by decide) 2), mclass_pow, mclass_pow]
    change mclass Real.pi + 2 • gammaClass (1 / 6) = 4 • gammaClass (1 / 3)
    have h := normalized_six gauss
    unfold normalizedClass at h
    linear_combination (norm := abel) h + h - gammaClass_half
  have h₁₂ : mclass ((Real.pi : ℂ) * gammaReciprocal 12 ^ 4) =
      mclass (gammaReciprocal 6 ^ 2 * gammaReciprocal 4 ^ 4) := by
    rw [mclass_mul hp (hg 12 (by decide) 4), mclass_mul (hg 6 (by decide) 2) (hg 4 (by decide) 4)]
    simp only [mclass_pow]
    change mclass Real.pi + 4 • gammaClass (1 / 12) =
      2 • gammaClass (1 / 6) + 4 • gammaClass (1 / 4)
    have h := normalized_twelve gauss
    unfold normalizedClass at h
    linear_combination (norm := abel) h + h - gammaClass_half
  have h₃₀ : mclass ((Real.pi : ℂ) * gammaReciprocal 30 ^ 4) =
      mclass (gammaReciprocal 6 ^ 2 * gammaReciprocal 5 ^ 4) := by
    rw [mclass_mul hp (hg 30 (by decide) 4), mclass_mul (hg 6 (by decide) 2) (hg 5 (by decide) 4)]
    simp only [mclass_pow]
    change mclass Real.pi + 4 • gammaClass (1 / 30) =
      2 • gammaClass (1 / 6) + 4 • gammaClass (1 / 5)
    have h := normalized_thirty gauss
    unfold normalizedClass at h
    linear_combination (norm := abel) h + h - gammaClass_half
  obtain ⟨a, ha⟩ := (mclass_eq_mul (mul_ne_zero hp (hg 6 (by decide) 2)) (hg 3 (by decide) 4)).mp h₆
  obtain ⟨b, hb⟩ := (mclass_eq_mul (mul_ne_zero hp (hg 12 (by decide) 4))
    (mul_ne_zero (hg 6 (by decide) 2) (hg 4 (by decide) 4))).mp h₁₂
  obtain ⟨c, hc⟩ := (mclass_eq_mul (mul_ne_zero hp (hg 30 (by decide) 4))
    (mul_ne_zero (hg 6 (by decide) 2) (hg 5 (by decide) 4))).mp h₃₀
  have coeff_ne {u v : ℂ} {d : qbar} (hu : u ≠ 0) (h : u = (d : ℂ) * v) : d ≠ 0 := by
    rintro rfl
    exact hu (by simpa using h)
  exact ⟨a, b, c, coeff_ne (mul_ne_zero hp (hg 6 (by decide) 2)) ha,
    coeff_ne (mul_ne_zero hp (hg 12 (by decide) 4)) hb,
    coeff_ne (mul_ne_zero hp (hg 30 (by decide) 4)) hc, ha, hb, hc⟩

def obstructionTuple : Fin 4 → ℂ :=
  ![(Real.pi : ℂ), gammaReciprocal 5, gammaReciprocal 6, gammaReciprocal 30]

theorem polynomial_obstruction_of_gauss (gauss : GaussMultiplication) :
    ∃ P : MvPolynomial (Fin 4) qbar, P ≠ 0 ∧
      MvPolynomial.aeval obstructionTuple P = 0 := by
  obtain ⟨_, _, c, _, _, _, _, _, hc⟩ := gamma_monomial_relations_of_gauss gauss
  let P : MvPolynomial (Fin 4) qbar :=
    MvPolynomial.X 0 * MvPolynomial.X 3 ^ 4 -
      MvPolynomial.C c * (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 ^ 4)
  refine ⟨P, ?_, ?_⟩
  · let test : Fin 4 → ℂ := ![1, 0, 0, 1]
    have htest : MvPolynomial.aeval test P = 1 := by simp [P, test]
    intro h
    rw [h, map_zero] at htest
    exact zero_ne_one htest
  · simpa [P, obstructionTuple, sub_eq_zero] using hc

end ReciprocalGamma
