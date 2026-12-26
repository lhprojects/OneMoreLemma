import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The coefficients and the error in the spectral index inequality of Appendix C. -/

namespace HaiWalsh

open Real

/-- The embedding indices of the real flag field. -/
def spectralEmbeddings : Finset ℕ := {1, 7, 11, 13}

/-- The integrated coefficients of the spectral index inequality. The masses
are the integrals of the order functions against the frequency measure. -/
structure SpectralIndexCoefficients where
  mass : ℕ → ℝ
  gain : ℝ
  discriminantGain : ℝ
  secondOrderMass : ℝ
  cost : ℝ
  frobeniusGain : ℝ
  gainTwo : ℝ
  gainThree : ℝ
  gainFive : ℝ

namespace SpectralIndexCoefficients

def totalMass (a : SpectralIndexCoefficients) : ℝ :=
  ∑ k ∈ spectralEmbeddings, a.mass k

def heightMass (a : SpectralIndexCoefficients) : ℝ :=
  ∑ k ∈ spectralEmbeddings, (k : ℝ) * a.mass k

noncomputable def logCoefficient (a : SpectralIndexCoefficients) : ℝ :=
  a.gain/4 - a.heightMass/60

noncomputable def parameterCoefficient (a : SpectralIndexCoefficients) : ℝ :=
  2*a.secondOrderMass + a.heightMass/60 - a.discriminantGain/4

noncomputable def constantTerm (a : SpectralIndexCoefficients) : ℝ :=
  a.cost + a.secondOrderMass * log 15 + a.discriminantGain/8 * log 40 -
    a.frobeniusGain - a.gainTwo - a.gainThree - a.gainFive

/-- The error term in the estimate of the log of the Pell coefficient. -/
noncomputable def error (a : SpectralIndexCoefficients) (y v : ℝ) : ℝ :=
  a.secondOrderMass * (log ((1+y⁻¹^2)*(1+2*y⁻¹^2))/2) +
    a.gain/4 * log (v/(v-1)) + a.heightMass/60 * log (1+1/(2*y^2)) +
    (∑ k ∈ spectralEmbeddings, a.mass k * (2/v)^((k : ℝ)/15))/2

/-- The inequality after summing the local spectral estimates. -/
def IndexInequality (a : SpectralIndexCoefficients) (y v : ℝ) : Prop :=
  a.logCoefficient * log v ≤ a.parameterCoefficient * log (2*y) + a.constantTerm + a.error y v

/-- The portion of the manuscript's numerical enclosures used by the index cutoff. -/
structure Enclosures (a : SpectralIndexCoefficients) : Prop where
  mass_nonneg : ∀ k ∈ spectralEmbeddings, 0 ≤ a.mass k
  totalMass_lt : a.totalMass < 10
  gain_gt : 1.51099 < a.gain
  gain_lt : a.gain < 1.51100
  discriminantGain_gt : 0.40913 < a.discriminantGain
  discriminantGain_lt : a.discriminantGain < 0.40914
  secondOrderMass_gt : 1.47839 < a.secondOrderMass
  secondOrderMass_lt : a.secondOrderMass < 1.47840
  heightMass_gt : 18.46540 < a.heightMass
  heightMass_lt : a.heightMass < 18.46541
  cost_lt : a.cost < 1.575
  frobeniusGain_gt : 2.417 < a.frobeniusGain
  gainTwo_gt : 0.243 < a.gainTwo
  gainThree_gt : 0.337 < a.gainThree
  gainFive_gt : 0.326 < a.gainFive

theorem rounded_log_coefficient {a : SpectralIndexCoefficients} (h : a.Enclosures) :
    0.06999 < a.logCoefficient := by
  unfold logCoefficient
  linarith only [h.gain_gt, h.heightMass_lt]

theorem rounded_parameter_coefficient {a : SpectralIndexCoefficients} (h : a.Enclosures) :
    a.parameterCoefficient < 3.163 := by
  unfold parameterCoefficient
  linarith only [h.secondOrderMass_lt, h.heightMass_lt, h.discriminantGain_gt]

theorem rounded_constant_term {a : SpectralIndexCoefficients} (h : a.Enclosures) :
    a.constantTerm < 2.45 := by
  have h15 : log 15 < 2.709 := by
    have he : log 15 = log 3 + log 5 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    linarith only [he, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have h40 : log 40 < 3.689 := by
    have he : log 40 = 3*log 2 + log 5 := by
      rw [← show (2 : ℝ)^3 * 5 = 40 by norm_num, log_mul (by positivity) (by norm_num), log_pow]
      norm_num
    linarith only [he, Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h1 : a.secondOrderMass * log 15 ≤ 1.47840 * 2.709 :=
    mul_le_mul h.secondOrderMass_lt.le h15.le (by positivity) (by norm_num)
  have h2 : a.discriminantGain/8 * log 40 ≤ 0.40914/8 * 3.689 :=
    mul_le_mul (by linarith only [h.discriminantGain_lt]) h40.le (by positivity) (by norm_num)
  unfold constantTerm
  linarith only [h.cost_lt, h1, h2, h.frobeniusGain_gt, h.gainTwo_gt, h.gainThree_gt, h.gainFive_gt]

end SpectralIndexCoefficients

end HaiWalsh
