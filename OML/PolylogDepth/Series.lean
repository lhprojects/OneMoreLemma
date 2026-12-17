module

public import OML.MultiplePolylogarithms.Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public noncomputable section
namespace PolylogDepth

abbrev k := algebraicClosure ℚ ℂ

/-- All branches are included by taking the inverse image under exp. -/
def L : IntermediateField k ℂ :=
  IntermediateField.adjoin k (insert (Real.pi : ℂ) {u | Complex.exp u ∈ k})

end PolylogDepth
