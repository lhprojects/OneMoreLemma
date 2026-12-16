module

public import OML.ZetaBeta.Proof

/-! # Joint algebraic independence of odd zeta and even beta values -/

public section

namespace ZetaBeta

/-- Evaluation has zero kernel on the polynomial algebra of the depth-one coordinates. -/
theorem depthOne_ker : RingHom.ker depthOnePeriodMap = ⊥ :=
  Quick.depthOne_ker openAIResults

/-- All the specified values form one algebraically independent family over ℚ̄. -/
theorem joint : AlgebraicIndependent (algebraicClosure ℚ ℂ) family :=
  Quick.joint openAIResults

/-- No nonzero polynomial in the indicated 2M + 2 variables vanishes. -/
theorem polynomial_ne_zero {M : ℕ}
    (P : MvPolynomial (Variable M) (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval point P ≠ 0 :=
  Quick.polynomial_ne_zero openAIResults P hP

/-- The same polynomial assertion with the variables numbered in their displayed order. -/
theorem ordered_polynomial_ne_zero {M : ℕ}
    (P : MvPolynomial (Fin (2*M + 2)) (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval (orderedPoint (M := M)) P ≠ 0 :=
  Quick.ordered_polynomial_ne_zero openAIResults P hP

/-- Catalan's constant, as a real convergent series, is transcendental over ℚ. -/
theorem catalan_transcendental :
    Transcendental ℚ (∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^2) :=
  Quick.catalan_transcendental openAIResults

/-- The real limit of the Catalan partial sums is transcendental. -/
theorem catalan_limit_transcendental {G : ℝ}
    (hG : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, (-1 : ℝ)^k / (2*k + 1)^2)
      Filter.atTop (nhds G)) : Transcendental ℚ G :=
  Quick.catalan_limit_transcendental openAIResults hG

end ZetaBeta
