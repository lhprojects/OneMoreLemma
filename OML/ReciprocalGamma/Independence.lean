import FourRows.Joint
import OML.ReciprocalGamma.Conditional
import OML.ReciprocalGamma.GaussMultiplication
import OML.ReciprocalGamma.GeneratorFields
import OML.ReciprocalGamma.RelationSpace

/-! Algebraic independence at reciprocal integers and its optimal starting denominator. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence

theorem jointCriterion : JointCriterion :=
  fun _ x hx h => (FourRows.joint_iff x hx).mpr h

theorem tail_joint :
    AlgebraicIndependent qbar (FourRows.numerical fun i : TailDen => reciprocal i.val) :=
  tail_joint_of_criterion jointCriterion

theorem basis_joint :
    AlgebraicIndependent qbar (FourRows.numerical fun i : BasisDen => reciprocal i.val) :=
  basis_joint_of_criterion jointCriterion

theorem optimal_start (b : ℕ) :
    AlgebraicIndependent qbar (piFamily fun i : StartingDen b => reciprocal i.val) ↔ 6 ≤ b :=
  optimal_start_of_criterion jointCriterion gaussMultiplication b

theorem tail_pi_independent :
    AlgebraicIndependent qbar (piFamily fun i : TailDen => reciprocal i.val) :=
  (optimal_start 6).mpr (by decide)

theorem basis_pi_independent :
    AlgebraicIndependent qbar (piFamily fun i : BasisDen => reciprocal i.val) :=
  piFamily_of_joint basis_joint

theorem polynomial_obstruction :
    ∃ P : MvPolynomial (Fin 4) qbar, P ≠ 0 ∧ MvPolynomial.aeval obstructionTuple P = 0 :=
  polynomial_obstruction_of_gauss gaussMultiplication

theorem triples_algebraic :
    (IsAlgebraic smallField (gammaReciprocal 6) ∧
      IsAlgebraic smallField (gammaReciprocal 12) ∧ IsAlgebraic smallField (gammaReciprocal 30)) ∧
    (IsAlgebraic replacedField (gammaReciprocal 3) ∧
      IsAlgebraic replacedField (gammaReciprocal 4) ∧ IsAlgebraic replacedField (gammaReciprocal 5)) :=
  triples_algebraic_of_gauss gaussMultiplication

end ReciprocalGamma
