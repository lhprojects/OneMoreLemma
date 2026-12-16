import OML.Zlobin2.FiniteWeightGenerators
import Lean.Data.Json

namespace Zlobin2

open Lean

private def decodeCoordinateTerm (data : Json) : Except String (ℚ × List ℕ) := do
  let fields ← data.getArr?
  let some numerator := fields[0]? | throw "Missing coordinate numerator"
  let some denominator := fields[1]? | throw "Missing coordinate denominator"
  let some labels := fields[2]? | throw "Missing coordinate monomial"
  let d ← denominator.getNat?
  if d = 0 then throw "Zero coordinate denominator"
  let indices ← (← labels.getArr?).toList.mapM Json.getNat?
  return ((← numerator.getInt? : ℤ) / (d : ℚ), indices)

private def decodeCoordinateRow (data : Json) : Except String (List Block × CoordinatePolynomial) := do
  let fields ← data.getArr?
  let some word := fields[0]? | throw "Missing coordinate word"
  let some coefficients := fields[1]? | throw "Missing coordinate polynomial"
  let indices ← (← word.getArr?).toList.mapM Json.getInt?
  let polynomial ← (← coefficients.getArr?).toList.mapM decodeCoordinateTerm
  return (blocksOfSignedIndices indices, polynomial)

/-- Read an array of signed words and sparse rational polynomial coordinates. -/
def decodeCoordinateRows (raw : String) : Except String (Array (List Block × CoordinatePolynomial)) := do
  let values ← (← Json.parse raw).getArr?
  values.mapM decodeCoordinateRow

end Zlobin2
