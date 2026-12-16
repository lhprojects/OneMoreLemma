import OML.Zlobin2.ModularRank
import OML.Zlobin2.RestrictedRows
import Mathlib.Data.ZMod.Basic
import Lean.Data.Json

namespace Zlobin2

open Lean

private abbrev BBVMod := ZMod 2147483647

/-- The selected word columns and restricted relations of a square minor. -/
structure BBVMinor (n k : ℕ) where
  rows : Vector (RestrictedRow n) k
  cols : Vector (RestrictedWordColumn n) k

private def blockCode (w : List Block) : ℕ := wordAddress (encode w)

private def BBVMinor.columnTable (M : BBVMinor n k) : Array (Option (Fin k)) :=
  (List.finRange k).foldl (fun table j => table.set! (blockCode M.cols[j].val) (some j))
    (Array.replicate (2 * 3 ^ 8) none)

private def BBVMinor.columnIndex (M : BBVMinor n k) (t : Array (Option (Fin k)))
    (w : List Block) : Option (Fin k) := do
  let j ← t[blockCode w]?.join
  if M.cols[j].val = w then some j else none

private theorem BBVMinor.columnIndex_sound (M : BBVMinor n k)
    (t : Array (Option (Fin k))) (w : List Block) (j : Fin k)
    (h : M.columnIndex t w = some j) : M.cols[j].val = w := by
  unfold columnIndex at h
  cases hidx : (t[blockCode w]?).join with
  | none => simp [hidx] at h
  | some i =>
    rcases (by simpa [hidx] using h : M.cols[i].val = w ∧ i = j) with ⟨hw, rfl⟩
    exact hw

private def BBVMinor.rowEntries (M : BBVMinor n k) (t : Array (Option (Fin k)))
    : List SignedWordTerm → List (Fin k × BBVMod)
  | [] => []
  | (c, w) :: terms => match M.columnIndex t w with
    | none => M.rowEntries t terms
    | some j => (j, (c : BBVMod)) :: M.rowEntries t terms

private def BBVMinor.sparse (M : BBVMinor n k) (t : Array (Option (Fin k))) :
    SparseSquare k BBVMod :=
  Vector.ofFn fun i => SparseRow.ofEntries (M.rowEntries t M.rows[i].wordTerms)

private def BBVMinor.integerMatrix (M : BBVMinor n k) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => wordRowCoefficient M.rows[i].wordTerms M.cols[j].val

private theorem BBVMinor.rowEntries_sum (M : BBVMinor n k) (t : Array (Option (Fin k)))
    (terms : List SignedWordTerm) (j : Fin k) (hj : M.columnIndex t M.cols[j].val = some j) :
    ((M.rowEntries t terms).map (fun e => if e.1 = j then e.2 else 0)).sum =
      (wordRowCoefficient terms M.cols[j].val : BBVMod) := by
  induction terms with
  | nil => simp [rowEntries, wordRowCoefficient]
  | cons a terms ih =>
    obtain ⟨c, w⟩ := a
    change _ = (↑((if w = M.cols[j].val then c else 0) +
      wordRowCoefficient terms M.cols[j].val) : BBVMod)
    by_cases hw : w = M.cols[j].val
    · subst w
      simp only [rowEntries, hj, List.map_cons, List.sum_cons, ite_true, Int.cast_add, ih]
    · cases hidx : M.columnIndex t w with
      | none => simp only [rowEntries, hidx, ite_eq_right hw, zero_add, ih]
      | some i =>
        have hij : i ≠ j := by
          intro he
          subst i
          exact hw (M.columnIndex_sound t _ _ hidx).symm
        simp only [rowEntries, hidx, List.map_cons, List.sum_cons, ite_eq_right hij, ite_eq_right hw,
          zero_add, ih]

private theorem BBVMinor.sparse_toMatrix (M : BBVMinor n k) (t : Array (Option (Fin k)))
    (h : ∀ j : Fin k, M.columnIndex t M.cols[j].val = some j) :
    (M.sparse t).toMatrix = M.integerMatrix.map (Int.castRingHom BBVMod) := by
  ext i j
  simp only [sparse, SparseSquare.toMatrix, Vector.getElem_ofFn, integerMatrix, Matrix.map_apply,
    SparseRow.getD_ofEntries]
  exact M.rowEntries_sum t _ j (h j)

/-- Use the first nonzero entry below the diagonal to select a pivot. -/
private def eliminateRow (j : Fin k) : ℕ → SparseSquare k BBVMod → SparseSquare k BBVMod
  | 0, A => A
  | fuel + 1, A =>
    match A[j].minEntry? with
    | none => A
    | some (i, x) =>
      if h : i < j then
        let p := A[i].getD i 0
        if p = 0 then A
        else eliminateRow j fuel (applySparse ⟨j, i, -x * p⁻¹, ne_of_gt h⟩ A)
      else A

private theorem det_eliminateRow (j : Fin k) (fuel : ℕ) (A : SparseSquare k BBVMod) :
    (eliminateRow j fuel A).toMatrix.det = A.toMatrix.det := by
  induction fuel generalizing A with
  | zero => rfl
  | succ fuel ih =>
    rw [eliminateRow]
    split
    · rfl
    · split
      · dsimp only
        split
        · rfl
        · rw [ih, toMatrix_applySparse, RowAddition.det_apply]
      · rfl

private def eliminateMinor (A : SparseSquare k BBVMod) : SparseSquare k BBVMod :=
  (List.finRange k).foldl (fun t j => eliminateRow j j.val t) A

private theorem det_eliminateMinor (A : SparseSquare k BBVMod) :
    (eliminateMinor A).toMatrix.det = A.toMatrix.det := by
  unfold eliminateMinor
  generalize List.finRange k = pivots
  induction pivots generalizing A with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, ih, det_eliminateRow]

/-- Verify indexing and the nonzero triangular determinant of the selected word minor. -/
def BBVMinor.check (M : BBVMinor n k) : Bool :=
  let t := M.columnTable
  (List.finRange k).all (fun j => M.columnIndex t M.cols[j].val == some j) &&
    (eliminateMinor (M.sparse t)).checkTriangularDet

theorem BBVMinor.rank_lower (M : BBVMinor n k) (h : M.check = true)
    {σ : Type*} (label : σ → AdmissibleIndex) (q : AdmissibleIndex → MvPolynomial σ ℚ)
    [Fintype (WeightedMonomial (presentationWeight ∘ label) n)] :
    k ≤ (restrictedRowsMatrix label n q (fun i : Fin k => M.rows[i])).rank := by
  classical
  have ht : ∀ j : Fin k, M.columnIndex M.columnTable M.cols[j].val = some j := by
    change ((List.finRange k).all _ && _) = true at h
    intro j
    exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 j (by simp))
  have hd : (M.integerMatrix.map (Int.castRingHom BBVMod)).det ≠ 0 := by
    have hc := (Bool.and_eq_true_iff.mp h).2
    have hh := SparseSquare.det_ne_zero_of_checkTriangularDet _ hc
    rw [det_eliminateMinor, M.sparse_toMatrix _ ht] at hh
    exact hh
  have hr := rank_lower_of_modular_minor M.integerMatrix id id (Int.castRingHom BBVMod)
    (by simpa using hd)
  have he : M.integerMatrix.map (Int.castRingHom ℚ) =
      (restrictedRowsMatrix label n q (fun i : Fin k => M.rows[i])).submatrix id
        (fun j => Sum.inl M.cols[j]) := rfl
  rw [he, Fintype.card_fin] at hr
  exact hr.trans (Matrix.rank_submatrix_le _ _ _)

/-- The numbers of retained word columns in the minors. -/
def bbvMinorSize (n : ℕ) : ℕ :=
  [0, 0, 3, 11, 35, 106, 322, 968, 2910][n]?.getD 0

private def decodeIndex (data : Json) : Except String AdmissibleIndex := do
  let indices ← (← data.getArr?).toList.mapM Json.getInt?
  let blocks := blocksOfSignedIndices indices
  if h : admissibleBlocksBool blocks = true then
    return ⟨blocks, (admissibleBlocksBool_eq_true blocks).mp h⟩
  else throw "Nonadmissible index in the minor"

private def decodeMinorColumn (n : ℕ) (data : Json) : Except String (RestrictedWordColumn n) := do
  let u ← decodeIndex data
  if h : signedWeight u.val = n then
    return ⟨u.val, List.mem_toFinset.mpr ((mem_admissibleColumns_iff _ _).mpr ⟨u.property, h⟩)⟩
  else throw "Incorrect word weight in the minor"

def decodeMinorRow (n : ℕ) (data : Json) : Except String (RestrictedRow n) := do
  let fields ← data.getArr?
  let some kind := fields[0]? | throw "Missing minor row kind"
  let some left := fields[1]? | throw "Missing left minor input"
  let u ← decodeIndex left
  let kind ← kind.getStr?
  if kind = "hoffman" then
    if h : 1 + presentationWeight u = n then return .hoffman u h
    else throw "Incorrect Hoffman row weight"
  else
    let some right := fields[2]? | throw "Missing right minor input"
    let v ← decodeIndex right
    if hw : presentationWeight u + presentationWeight v = n then
      if kind = "stuffle" then return .stuffle u v hw
      else if kind = "shuffle" then
        if hd : u.val.length = 1 ∨ v.val.length = 1 then return .shuffle u v hw hd
        else throw "Shuffle input does not have depth one"
      else throw "Unrecognized minor row kind"
    else throw "Incorrect product row weight"

private def bbvMinorJSON : Except String (Array Json) :=
  (Json.parse (include_str "ComparisonData/minors.json")).bind Json.getArr?

private def loadBBVMinor (n : ℕ) : Except String (BBVMinor n (bbvMinorSize n)) := do
  let minors ← bbvMinorJSON
  let some data := minors[n - 2]? | throw "Missing minor"
  let fields ← data.getArr?
  let some columns := fields[0]? | throw "Missing minor columns"
  let some rows := fields[1]? | throw "Missing minor rows"
  let cols ← (← columns.getArr?).mapM (decodeMinorColumn n)
  let rows ← (← rows.getArr?).mapM (decodeMinorRow n)
  if hc : cols.size = bbvMinorSize n then
    if hr : rows.size = bbvMinorSize n then return ⟨⟨rows, hr⟩, ⟨cols, hc⟩⟩
    else throw "Incorrect minor row count"
  else throw "Incorrect minor column count"

private def checkBBVMinor (n : ℕ) : Bool :=
  match loadBBVMinor n with
  | .ok M => M.check
  | .error _ => false

set_option maxHeartbeats 0 in
/-- The concrete word minors are triangularized by Lean's evaluator. -/
private theorem bbvMinorChecks : (List.range 7).all (fun i => checkBBVMinor (i + 2)) = true := by
  decide +native

theorem bbvMinor_exists (n : ℕ) (hn : 2 ≤ n) (h₈ : n ≤ 8) :
    ∃ M : BBVMinor n (bbvMinorSize n), M.check = true := by
  have h := List.all_eq_true.mp bbvMinorChecks (n - 2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn] at h
  unfold checkBBVMinor at h
  cases he : loadBBVMinor n with
  | ok M => exact ⟨M, by simpa only [he] using h⟩
  | error e => simp [he] at h

end Zlobin2
