module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # The real series and the polylogarithm coordinates -/

@[expose] public noncomputable section

open Complex

namespace ZetaBeta

/-- The zeta series starting at one. Only exponents greater than one are used. -/
def zetaReal (s : ℕ) : ℝ := ∑' k : ℕ, 1 / (k + 1 : ℝ)^s

/-- The real series defining the Dirichlet beta values used here. -/
def beta (s : ℕ) : ℝ := ∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^s

def specialValues : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun j : ℕ => (zetaReal (2*j + 3) : ℂ)) (fun j : ℕ => (beta (2*j + 2) : ℂ))

def constants : Bool → ℂ
  | false => Real.pi
  | true => Real.log 2

def family : (ℕ ⊕ ℕ) ⊕ Bool → ℂ := Sum.elim specialValues constants

/-- We use the absolutely convergent series on the unit circle for n ≥ 2.
The summand at k = 0 vanishes in Lean. -/
def polylog (n : ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, z^k / (k : ℂ)^n

/-- The order-one polylogarithm uses the principal logarithm. -/
def liOne : ℂ := -Complex.log (1 - I)

def periods : Bool → ℂ
  | false => 2 * (Real.pi : ℂ) * I
  | true => liOne

def polylogFamily : ℕ ⊕ Bool → ℂ :=
  Sum.elim (fun j : ℕ => polylog (j + 2) I) periods

/-- Evaluate polynomial coordinates for the Tate period and depth-one values at i. -/
def depthOnePeriodMap :
    MvPolynomial (ℕ ⊕ Bool) (algebraicClosure ℚ ℂ) →ₐ[algebraicClosure ℚ ℂ] ℂ :=
  MvPolynomial.aeval polylogFamily

end ZetaBeta
