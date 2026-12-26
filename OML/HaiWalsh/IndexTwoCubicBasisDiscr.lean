import OML.HaiWalsh.IndexTwoCubicSignature
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! The discriminant of the integral cubic model and its number field. -/

namespace HaiWalsh.IndexTwoCubic

open NumberField
open scoped NumberField Matrix

noncomputable def cubicBasis : Module.Basis (Fin 3) ℤ Order :=
  (AdjoinRoot.powerBasis' definingPolynomial_monic).basis.reindex
    (finCongr definingPolynomial_natDegree)

private theorem cubicBasis_apply (i : Fin 3) : cubicBasis i = theta^(i : ℕ) := by
  rw [cubicBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

private def companion : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,0,-1; 1,0,-2; 0,1,0]

private theorem leftMulMatrix_theta : Algebra.leftMulMatrix cubicBasis theta = companion := by
  ext i j
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  fin_cases j
  · change (cubicBasis.repr (theta * cubicBasis 0)) i = companion i 0
    have H : theta*cubicBasis 0 = cubicBasis 1 := by norm_num [cubicBasis_apply]
    rw [H,Module.Basis.repr_self]
    fin_cases i <;> norm_num [companion,Finsupp.single_apply,Finsupp.add_apply,Finsupp.smul_apply]
  · change (cubicBasis.repr (theta * cubicBasis 1)) i = companion i 1
    have H : theta*cubicBasis 1 = cubicBasis 2 := by norm_num [cubicBasis_apply,pow_two]
    rw [H,Module.Basis.repr_self]
    fin_cases i <;> norm_num [companion,Finsupp.single_apply,Finsupp.add_apply,Finsupp.smul_apply]
  · change (cubicBasis.repr (theta * cubicBasis 2)) i = companion i 2
    have H : theta*cubicBasis 2 = (-1 : ℤ) • cubicBasis 0 + (-2 : ℤ) • cubicBasis 1 := by
      norm_num [cubicBasis_apply,zsmul_eq_mul]
      linear_combination theta_relation
    rw [H,map_add,map_smul,map_smul,Module.Basis.repr_self,Module.Basis.repr_self]
    fin_cases i <;> norm_num [companion,Finsupp.single_apply,Finsupp.add_apply,Finsupp.smul_apply]

private theorem trace_power (n : ℕ) :
    Algebra.trace ℤ Order (theta^n) = (companion^n).trace := by
  rw [Algebra.trace_eq_matrix_trace cubicBasis,map_pow,leftMulMatrix_theta]

private theorem trace_matrix_cubicBasis :
    Algebra.traceMatrix ℤ cubicBasis = !![3,0,-4; 0,-4,-3; -4,-3,8] := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,cubicBasis_apply,cubicBasis_apply,
    ← pow_add,trace_power]
  fin_cases i <;> fin_cases j <;> decide

/-- The basis discriminant of the cubic order used in the manuscript. -/
theorem integral_basis_discr : Algebra.discr ℤ cubicBasis = -59 := by
  rw [Algebra.discr_def,trace_matrix_cubicBasis]
  decide

/-- The number field discriminant once the cubic order is identified with
its full ring of integers. -/
theorem discr_of_ringOfIntegers_model {K : Type*} [Field K] [NumberField K]
    (e : Order ≃+* 𝓞 K) : NumberField.discr K = -59 := by
  rw [← NumberField.discr_eq_discr K (cubicBasis.map e.toIntAlgEquiv.toLinearEquiv)]
  exact (Algebra.discr_eq_discr_of_algEquiv cubicBasis e.toIntAlgEquiv).symm.trans
    integral_basis_discr

end HaiWalsh.IndexTwoCubic
