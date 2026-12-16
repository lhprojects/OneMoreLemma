import OML.Zlobin2.WeightEightComparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Std.Data.TreeMap.Lemmas

namespace Zlobin2

/-- Add a multiple of one row to a different row. -/
structure RowAddition (n : ℕ) (R : Type*) where
  target : Fin n
  source : Fin n
  scalar : R
  different : target ≠ source

namespace RowAddition

variable {n : ℕ} {R : Type*} [CommRing R]

def apply (op : RowAddition n R) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  A.updateRow op.target (A op.target + op.scalar • A op.source)

@[simp] theorem det_apply (op : RowAddition n R) (A : Matrix (Fin n) (Fin n) R) :
    (op.apply A).det = A.det :=
  Matrix.det_updateRow_add_smul_self A op.different op.scalar

def replay (ops : List (RowAddition n R)) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  ops.foldl (fun matrix op => op.apply matrix) A

@[simp] theorem det_replay (ops : List (RowAddition n R)) (A : Matrix (Fin n) (Fin n) R) :
    (replay ops A).det = A.det := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih =>
    change (replay ops (op.apply A)).det = A.det
    rw [ih, det_apply]

/-- Check only the triangular part and the determinant of its diagonal. -/
def checkTriangular [DecidableEq R] (A : Matrix (Fin n) (Fin n) R) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j => if j < i then A i j == 0 else true)) &&
  decide (((List.finRange n).map (fun i => A i i)).prod ≠ 0)

theorem det_ne_zero_of_checkTriangular [DecidableEq R] (A : Matrix (Fin n) (Fin n) R)
    (h : checkTriangular A = true) : A.det ≠ 0 := by
  have ⟨hl, hd⟩ := Bool.and_eq_true_iff.mp h
  have htri : A.IsUpperTriangular := by
    intro i j hij
    have := List.all_eq_true.mp (List.all_eq_true.mp hl i (by simp)) j (by simp)
    have hij' : j < i := hij
    simpa [hij'] using this
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ((List.finRange n).map (fun i => A i i)).prod ≠ 0 := of_decide_eq_true hd
  simpa [List.finRange, List.map_ofFn, List.prod_ofFn, Function.comp_def] using hdiag

theorem det_ne_zero_of_replay [DecidableEq R] (A : Matrix (Fin n) (Fin n) R)
    (ops : List (RowAddition n R)) (h : checkTriangular (replay ops A) = true) :
    A.det ≠ 0 := by
  simpa using det_ne_zero_of_checkTriangular (replay ops A) h

end RowAddition

/-- Verified row additions reduce the modular minor to a triangular matrix with
nonzero determinant, which supplies the rational rank lower bound. -/
theorem rank_lower_of_modular_trace
    {m n R : Type*} [Fintype n] [CommRing R] [DecidableEq R]
    (k : ℕ) (A : Matrix m n ℤ) (rows : Fin k → m) (cols : Fin k → n)
    (reduce : ℤ →+* R) (ops : List (RowAddition k R))
    (h : RowAddition.checkTriangular
      (RowAddition.replay ops ((A.submatrix rows cols).map reduce)) = true) :
    k ≤ (A.map (Int.castRingHom ℚ)).rank := by
  simpa using rank_lower_of_modular_minor A rows cols reduce
    (RowAddition.det_ne_zero_of_replay _ ops h)

section SparseReplay

open Std

/-- A sparse row has an implicit zero at each unlisted column. -/
abbrev SparseRow (n : ℕ) (R : Type*) := TreeMap (Fin n) R

abbrev SparseSquare (n : ℕ) (R : Type*) := Vector (SparseRow n R) n

variable {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]

def SparseSquare.toMatrix (A : SparseSquare n R) : Matrix (Fin n) (Fin n) R :=
  fun i j => A[i.val].getD j 0

private def addSparseEntry (r : SparseRow n R) (j : Fin n) (v : R) : SparseRow n R :=
  let c := r.getD j 0 + v
  if c = 0 then r.erase j else r.insert j c

private theorem getD_addSparseEntry (r : SparseRow n R) (j k : Fin n) (v : R) :
    (addSparseEntry r j v).getD k 0 = r.getD k 0 + (if j = k then v else 0) := by
  by_cases h : j = k
  · subst k
    by_cases hz : r.getD j 0 + v = 0 <;> simp [addSparseEntry, hz]
  · have hc : compare j k ≠ .eq := by simpa using h
    by_cases hz : r.getD j 0 + v = 0 <;>
      simp [addSparseEntry, hz, TreeMap.getD_insert, TreeMap.getD_erase, h, hc]

private theorem getD_foldSparse (entries : List (Fin n × R)) (r : SparseRow n R)
    (j : Fin n) (c : R) :
    (entries.foldl (fun row entry => addSparseEntry row entry.1 (c * entry.2)) r).getD j 0 =
      r.getD j 0 + c * (entries.map (fun entry => if entry.1 = j then entry.2 else 0)).sum := by
  induction entries generalizing r with
  | nil => simp
  | cons a entries ih =>
    rw [List.foldl_cons, ih, getD_addSparseEntry, List.map_cons, List.sum_cons, mul_add, add_assoc]
    by_cases h : a.1 = j <;> simp [h]

/-- Repeated entries contribute additively to their column. -/
def SparseRow.ofEntries (entries : List (Fin n × R)) : SparseRow n R :=
  entries.foldl (fun row entry => addSparseEntry row entry.1 (1 * entry.2)) ∅

theorem SparseRow.getD_ofEntries (entries : List (Fin n × R)) (j : Fin n) :
    (SparseRow.ofEntries entries).getD j 0 =
      (entries.map (fun entry => if entry.1 = j then entry.2 else 0)).sum := by
  rw [SparseRow.ofEntries, getD_foldSparse]
  simp

omit [DecidableEq R] in
private theorem summed_entries_eq_getD (r : SparseRow n R) (j : Fin n) :
    (r.toList.map (fun entry => if entry.1 = j then entry.2 else 0)).sum = r.getD j 0 := by
  have hd : r.toList.Pairwise (fun a b => a.1 ≠ b.1) := by
    simpa using TreeMap.distinct_keys_toList (t := r)
  have he (v : R) : (j, v) ∈ r.toList ↔ r[j]? = some v :=
    TreeMap.mem_toList_iff_getElem?_eq_some
  rw [TreeMap.getD_eq_getD_getElem?]
  generalize r[j]? = opt at he ⊢
  generalize r.toList = xs at hd he ⊢
  induction xs with
  | nil =>
    cases opt with
    | none => rfl
    | some v => exact (by have := (he v).mpr rfl; simp at this)
  | cons a xs ih =>
    obtain ⟨k, v⟩ := a
    obtain ⟨hdh, hdt⟩ := List.pairwise_cons.mp hd
    by_cases hj : k = j
    · subst k
      have ho : opt = some v := (he v).mp (by simp)
      rw [ho]
      have hzero : (xs.map (fun entry => if entry.1 = j then entry.2 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hz
        simp [(hdh entry hm).symm]
      simp [hzero]
    · have htail (u : R) : (j, u) ∈ xs ↔ opt = some u := by
        simpa [List.mem_cons, Ne.symm hj] using he u
      simp [hj, ih hdt htail]

def applySparse (op : RowAddition n R) (A : SparseSquare n R) : SparseSquare n R :=
  A.set op.target.val
    (A[op.source.val].foldl (fun r j v => addSparseEntry r j (op.scalar * v)) A[op.target.val])
    op.target.isLt

theorem toMatrix_applySparse (op : RowAddition n R) (A : SparseSquare n R) :
    (applySparse op A).toMatrix = op.apply A.toMatrix := by
  ext i j
  by_cases h : i = op.target
  · subst i
    simp only [applySparse, SparseSquare.toMatrix, Vector.getElem_set_self, RowAddition.apply,
      Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [TreeMap.foldl_eq_foldl_toList, getD_foldSparse, summed_entries_eq_getD]
  · have hv : op.target.val ≠ i.val := fun he => h (Fin.ext he.symm)
    simp [applySparse, SparseSquare.toMatrix, Vector.getElem_set_ne _ _ hv,
      RowAddition.apply, Matrix.updateRow_ne h]

def replaySparse (ops : List (RowAddition n R)) (A : SparseSquare n R) : SparseSquare n R :=
  ops.foldl (fun matrix op => applySparse op matrix) A

theorem toMatrix_replaySparse (ops : List (RowAddition n R)) (A : SparseSquare n R) :
    (replaySparse ops A).toMatrix = RowAddition.replay ops A.toMatrix := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih =>
    change (replaySparse ops (applySparse op A)).toMatrix =
      RowAddition.replay ops (op.apply A.toMatrix)
    rw [ih, toMatrix_applySparse]

theorem det_ne_zero_of_sparse_trace (A : SparseSquare n R) (ops : List (RowAddition n R))
    (h : RowAddition.checkTriangular (replaySparse ops A).toMatrix = true) :
    A.toMatrix.det ≠ 0 := by
  rw [toMatrix_replaySparse] at h
  exact RowAddition.det_ne_zero_of_replay _ _ h

/-- Check upper triangularity by visiting the stored entries, since every
absent entry is zero. Checking the diagonal separately detects missing pivots. -/
def SparseSquare.checkTriangular (A : SparseSquare n R) : Bool :=
  (List.finRange n).all fun i =>
    A[i.val].getD i 0 != 0 &&
      A[i.val].toList.all fun entry => decide (i ≤ entry.1) || entry.2 == 0

theorem SparseSquare.det_ne_zero_of_check [IsDomain R] (A : SparseSquare n R)
    (h : A.checkTriangular = true) : A.toMatrix.det ≠ 0 := by
  have hr (i : Fin n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (by simp))
  have hdiag (i : Fin n) : A.toMatrix i i ≠ 0 := by
    simpa [SparseSquare.toMatrix] using (hr i).1
  have htri : A.toMatrix.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change A[i.val].getD j 0 = 0
    rw [TreeMap.getD_eq_getD_getElem?]
    cases he : A[i.val][j]? with
    | none => rfl
    | some x =>
      have hm : (j, x) ∈ A[i.val].toList := TreeMap.mem_toList_iff_getElem?_eq_some.mpr he
      have hv := List.all_eq_true.mp (hr i).2 (j, x) hm
      change (decide (i ≤ j) || x == 0) = true at hv
      simpa [_root_.not_le.mpr hij] using hv
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)

/-- Check the sparse lower triangle and the diagonal product over a general ring. -/
def SparseSquare.checkTriangularDet (A : SparseSquare n R) : Bool :=
  (List.finRange n).all (fun i =>
    A[i.val].toList.all fun entry => decide (i ≤ entry.1) || entry.2 == 0) &&
    decide (((List.finRange n).map (fun i => A[i.val].getD i 0)).prod ≠ 0)

theorem SparseSquare.det_ne_zero_of_checkTriangularDet (A : SparseSquare n R)
    (h : A.checkTriangularDet = true) : A.toMatrix.det ≠ 0 := by
  have hr := Bool.and_eq_true_iff.mp h
  have htri : A.toMatrix.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change A[i.val].getD j 0 = 0
    rw [TreeMap.getD_eq_getD_getElem?]
    cases he : A[i.val][j]? with
    | none => rfl
    | some x =>
      have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mpr he
      have hv := List.all_eq_true.mp (List.all_eq_true.mp hr.1 i (by simp)) (j, x) hm
      change (decide (i ≤ j) || x == 0) = true at hv
      simpa [_root_.not_le.mpr hij] using hv
  rw [Matrix.det_of_isUpperTriangular htri]
  have hd : ((List.finRange n).map (fun i => A[i.val].getD i 0)).prod ≠ 0 :=
    of_decide_eq_true hr.2
  simpa [List.finRange, List.map_ofFn, List.prod_ofFn, SparseSquare.toMatrix] using hd

theorem det_ne_zero_of_sparse_replay [IsDomain R]
    (A : SparseSquare n R) (ops : List (RowAddition n R))
    (h : (replaySparse ops A).checkTriangular = true) : A.toMatrix.det ≠ 0 := by
  have hdet := SparseSquare.det_ne_zero_of_check _ h
  rwa [toMatrix_replaySparse, RowAddition.det_replay] at hdet

/-- A replay for a scalar multiple of the reduced integer minor also verifies
the rank of the rational matrix before clearing denominators. -/
theorem rank_lower_of_scaled_sparse_replay {ι κ : Type*} [Fintype ι] [IsDomain R]
    (A : Matrix κ ι ℚ) (B : Matrix κ ι ℤ) (scale : ℚ) (hscale : scale ≠ 0)
    (hB : B.map (Int.castRingHom ℚ) = scale • A)
    (rows : Fin n → κ) (cols : Fin n → ι) (reduce : ℤ →+* R)
    (c : R) (S : SparseSquare n R) (ops : List (RowAddition n R))
    (hS : S.toMatrix = c • ((B.submatrix rows cols).map reduce))
    (h : (replaySparse ops S).checkTriangular = true) : n ≤ A.rank := by
  have hdet := det_ne_zero_of_sparse_replay S ops h
  rw [hS, Matrix.det_smul] at hdet
  have hminor : ((B.submatrix rows cols).map reduce).det ≠ 0 := by
    intro hz
    exact hdet (by rw [hz, mul_zero])
  have hrank := rank_lower_of_modular_minor B rows cols reduce hminor
  rw [hB, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hscale)] at hrank
  simpa using hrank

end SparseReplay

/-- If the columns span the degree component under consideration, each independent
row of relations lowers the dimension bound by one. -/
theorem finrank_bound_of_relation_matrix {m n V : Type*}
    [Fintype n] [Finite m] [AddCommGroup V] [Module ℚ V]
    (A : Matrix m n ℚ) (q : (n → ℚ) →ₗ[ℚ] V) (hq : Function.Surjective q)
    (hrel : ∀ i, q (A.row i) = 0) :
    Module.finrank ℚ V + A.rank ≤ Fintype.card n := by
  have hspan : Submodule.span ℚ (Set.range A.row) ≤ LinearMap.ker q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hrel i
  have hrank : A.rank ≤ Module.finrank ℚ (LinearMap.ker q) := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono hspan
  have hdim := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  omega

end Zlobin2
