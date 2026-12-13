module

public import ZetaBeta.GaussianAction
public import ZetaBeta.Ordered
public import ZetaBeta.Coordinates
import ZetaBeta.CatalanLimit

/-! # The Gaussian specialization conditional on three OpenAI theorems -/

public section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

/-- Precisely the three inputs supplied by the full build in ZetaBeta.Proof. -/
structure OpenAIResults : Prop where
  kummer : OneKummerTheory
  velocity : PolylogVelocityTheorem
  primeLogs : Exponential.PiAndPrimeLogs

namespace Quick

variable (h : OpenAIResults)
include h

/-- The arithmetic period action separates the polylogarithms at i in every weight. -/
theorem polylog_independent :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) polylogFamily := by
  let : OneKummerTheory := h.kummer
  exact independent_of_period_action h.velocity h.primeLogs

/-- Evaluation has zero kernel on the polynomial algebra of the depth-one coordinates. -/
theorem depthOne_ker : RingHom.ker depthOnePeriodMap = ⊥ :=
  depthOne_ker_iff.mpr (polylog_independent h)

/-- All the specified values form one algebraically independent family over ℚ̄. -/
theorem joint : AlgebraicIndependent (algebraicClosure ℚ ℂ) family :=
  coordinates_iff.mp (polylog_independent h)

/-- No nonzero polynomial in the indicated 2M + 2 variables vanishes. -/
theorem polynomial_ne_zero {M : ℕ}
    (P : MvPolynomial (Variable M) (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval point P ≠ 0 :=
  fun hp => hP ((finite_of_independent (joint h) M).eq_zero_of_aeval_eq_zero P hp)

/-- The same polynomial assertion with the variables numbered in their displayed order. -/
theorem ordered_polynomial_ne_zero {M : ℕ}
    (P : MvPolynomial (Fin (2*M + 2)) (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval (orderedPoint (M := M)) P ≠ 0 :=
  ordered_polynomial_ne_zero_of_independent (joint h) P hP

/-- Catalan's constant, as a real convergent series, is transcendental over ℚ. -/
theorem catalan_transcendental :
    Transcendental ℚ (∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^2) :=
  catalan_of_independent (joint h)

/-- The real limit of the Catalan partial sums is transcendental. -/
theorem catalan_limit_transcendental {G : ℝ}
    (hG : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, (-1 : ℝ)^k / (2*k + 1)^2)
      Filter.atTop (nhds G)) : Transcendental ℚ G :=
  catalan_transcendental_of_tendsto (joint h) hG

end Quick

end ZetaBeta
