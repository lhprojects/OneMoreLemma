module

import OML.ZetaBeta.Quick

/-! # Checks against the analytic statements without project abbreviations -/

open Complex
open ZetaBeta

noncomputable section

variable (inputs : OpenAIResults)
include inputs

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (Sum.elim (fun j : ℕ => ∑' k : ℕ, I^k / (k : ℂ)^(j + 2))
      (fun b : Bool => if b then -Complex.log (1 - I) else 2 * (Real.pi : ℂ) * I)) := by
  convert Quick.polylog_independent inputs using 1
  funext i
  rcases i with j | (_ | _) <;> rfl

example : RingHom.ker (MvPolynomial.aeval (R := algebraicClosure ℚ ℂ) polylogFamily) = ⊥ :=
  Quick.depthOne_ker inputs

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (Sum.elim
      (Sum.elim (fun j : ℕ => ((∑' k : ℕ, 1 / (k + 1 : ℝ)^(2*j + 3) : ℝ) : ℂ))
        (fun j : ℕ => ((∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^(2*j + 2) : ℝ) : ℂ)))
      (fun b : Bool => if b then (Real.log 2 : ℂ) else (Real.pi : ℂ))) := by
  convert Quick.joint inputs using 1
  funext i
  rcases i with (j | j) | (_ | _) <;> rfl

-- Equation (4.1) uses variables numbered from zero and powers starting at one.
example : RingHom.ker (MvPolynomial.aeval (R := algebraicClosure ℚ ℂ) (fun n : ℕ =>
    if n = 0 then 2 * (Real.pi : ℂ) * I
    else if n = 1 then -Complex.log (1 - I)
    else ∑' a : ℕ, I^(a+1) / (a+1 : ℂ)^n)) = ⊥ := by
  rw [← periodByWeight_eq]
  exact depthOne_by_weight_iff.mpr (Quick.depthOne_ker inputs)

-- Theorem 1.1 uses m ≥ 1 and places the two constants first.
example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (Sum.elim (fun b : Bool => if b then (Real.log 2 : ℂ) else (Real.pi : ℂ))
      (Sum.elim (fun m : ℕ+ =>
        ((∑' a : ℕ, 1 / (a+1 : ℝ)^(2*(m : ℕ)+1) : ℝ) : ℂ))
        (fun m : ℕ+ => ((∑' a : ℕ, (-1 : ℝ)^a / (2*a+1)^(2*(m : ℕ)) : ℝ) : ℂ)))) := by
  convert positiveFamily_iff.mp (Quick.joint inputs) using 1
  funext i
  rcases i with (_ | _) | m | m <;> rfl

example (M : ℕ) (P : MvPolynomial (Variable M) (algebraicClosure ℚ ℂ)) (h : P ≠ 0) :
    MvPolynomial.aeval (fun v : Variable M =>
      match v with
      | .X => (Real.pi : ℂ)
      | .Y => (Real.log 2 : ℂ)
      | .Z j => ((∑' k : ℕ, 1 / (k + 1 : ℝ)^(2*j.val + 3) : ℝ) : ℂ)
      | .B j => ((∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^(2*j.val + 2) : ℝ) : ℂ)) P ≠ 0 := by
  exact Quick.polynomial_ne_zero inputs P h

example : Transcendental ℚ (∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^2) :=
  Quick.catalan_transcendental inputs

example {M : ℕ} (P : MvPolynomial (Fin (2*M + 2)) (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval (orderedPoint (M := M)) P ≠ 0 :=
  Quick.ordered_polynomial_ne_zero inputs P hP

example {G : ℝ} (h : Filter.Tendsto
    (fun N => ∑ k ∈ Finset.range N, (-1 : ℝ)^k / (2*k + 1)^2) Filter.atTop (nhds G)) :
    Transcendental ℚ G :=
  Quick.catalan_limit_transcendental inputs h
