import OML.Zlobin2.LowerCoordinates
import OML.Zlobin2.DistributionComparison
import OML.Zlobin2.CoordinateDataReader

namespace Zlobin2

private def loadBBVCoordinateTable : Except String CoordinateTable := do
  let rows ← decodeCoordinateRows (include_str "ComparisonData/coordinates.json")
  rows.foldlM (fun (t : CoordinateTable) (w, p) =>
    let i := wordAddress (encode w)
    if i < t.size then pure (t.set! i p) else throw "Address outside the coordinate table")
    (Array.replicate (2 * 3 ^ 8) [])

def bbvCoordinateTable : CoordinateTable := loadBBVCoordinateTable.toOption.getD #[]

private def checkBBVCoordinates : Bool :=
  loadBBVCoordinateTable.toOption.isSome &&
    checkSelectedNormalization bbvCoordinateTable &&
    (List.range 9).all (checkCoordinateWeight bbvCoordinateTable) &&
    (List.range 9).all (checkLowerCoordinates bbvCoordinateTable) &&
    (List.range 9).all (checkDistributionWeight bbvCoordinateTable 17)

set_option maxHeartbeats 0 in
/-- The arithmetic checks use Lean's evaluator. Their algebraic interpretation
is established separately by the coordinate soundness theorems. -/
private theorem bbvCoordinateChecks : checkBBVCoordinates = true := by
  decide +native

theorem bbvCoordinateNormalization : checkSelectedNormalization bbvCoordinateTable = true := by
  have h := bbvCoordinateChecks
  simp only [checkBBVCoordinates, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem bbvCoordinateWeight (n : ℕ) (hn : n ≤ 8) :
    checkCoordinateWeight bbvCoordinateTable n = true := by
  have h := bbvCoordinateChecks
  simp only [checkBBVCoordinates, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.2 n (List.mem_range.mpr (by omega))

theorem bbvLowerCoordinateWeight (n : ℕ) (hn : n ≤ 8) :
    checkLowerCoordinates bbvCoordinateTable n = true := by
  have h := bbvCoordinateChecks
  simp only [checkBBVCoordinates, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.2 n (List.mem_range.mpr (by omega))

theorem bbvDistributionCoordinateWeight (n : ℕ) (hn : n ≤ 8) :
    checkDistributionWeight bbvCoordinateTable 17 n = true := by
  have h := bbvCoordinateChecks
  simp only [checkBBVCoordinates, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 n (List.mem_range.mpr (by omega))

/-- The concrete coordinate polynomials give the claimed lower bounds in the
full presentation, before invoking any calculation of the restricted rank. -/
theorem bbvPresentationDimensionLower (n : ℕ) (hn : n ≤ 8) :
    (selectedExponents n).length ≤ presentationDimension true n :=
  presentationDimension_lower_of_selected bbvCoordinateTable n
    (fun i hi => bbvCoordinateWeight i (hi.trans hn)) bbvCoordinateNormalization

end Zlobin2
