import OML.HaiWalsh.LowIndexPointLists
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Residue point and differential calculations used in the fourth- and
fifth-index appendix. The logarithm rows are inputs to the linear tests. -/

namespace HaiWalsh

theorem fourth_minus_affine_residue_points (u z : ZMod 3) :
    z ^ 2 = fourthIndexPolynomial u + 1 ↔ z = 1 ∨ z = -1 := by
  revert u z
  decide

theorem fifth_plus_affine_residue_points (u z : ZMod 3) :
    z ^ 2 = fifthIndexPolynomial u - 1 ↔
      (u = 1 ∧ z = 0) ∨ (u = 2 ∧ (z = 1 ∨ z = -1)) := by
  revert u z
  decide

theorem fifth_minus_affine_residue_points (u z : ZMod 3) :
    z ^ 2 = fifthIndexPolynomial u + 1 ↔
      (u = 0 ∧ (z = 1 ∨ z = -1)) ∨ (u = 2 ∧ z = 0) := by
  revert u z
  decide

/-- The fourth-index logarithm rows have the claimed annihilator. Its
first and last coefficients are units at the two kinds of retained disks. -/
theorem fourth_index_differential_residue :
    let c : Fin 3 → ZMod 3 := ![1, 0, -1]
    c ⬝ᵥ ![0, 2, 0] = 0 ∧ c ⬝ᵥ ![2, 0, 2] = 0 ∧ c 0 ≠ 0 ∧ c 2 ≠ 0 := by
  decide

/-- The displaced logarithm row cannot lie on the two lines allowed by
the rational class direction and the local tangent. -/
theorem fifth_plus_residue_line_exclusion (a b : ZMod 3) :
    a • (![1, 0, 1, 1] : Fin 4 → ZMod 3) +
      b • (![2, 1, 2, 1] : Fin 4 → ZMod 3) ≠ ![1, 2, 1, 0] := by
  revert a b
  decide

/-- In the remaining plus disks the tangent directions are independent
of the rational class direction. -/
theorem fifth_plus_remaining_disk_tangents (a : ZMod 3) :
    a • (![1, 0, 1, 1] : Fin 4 → ZMod 3) ≠ ![1, 1, 1, 1] ∧
      a • (![1, 0, 1, 1] : Fin 4 → ZMod 3) ≠ ![0, 0, 0, 1] := by
  revert a
  decide

/-- The two normalized fifth-index minus logarithm rows have the claimed
annihilator, with unit leading coefficients at the retained disks. -/
theorem fifth_minus_differential_residue :
    let c : Fin 4 → ZMod 3 := ![1, 0, 0, 1]
    c ⬝ᵥ ![0, 2, 2, 0] = 0 ∧ c ⬝ᵥ ![2, 1, 2, 1] = 0 ∧ c 0 ≠ 0 ∧ c 3 ≠ 0 := by
  decide

end HaiWalsh
