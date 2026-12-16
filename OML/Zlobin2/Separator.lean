import OML.Zlobin2.Words
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Int.Basic

namespace Zlobin2

/-- An integer polynomial as a list of signed monomials, allowing repeated words. -/
private abbrev Polynomial := List (BinaryWord × ℤ)

private def scale (n : ℤ) (p : Polynomial) : Polynomial :=
  p.map fun (w, c) => (w, n * c)

private def concat (p q : Polynomial) : Polynomial :=
  p.flatMap fun (u, a) => q.map fun (v, b) => (u ++ v, a * b)

private def bracket (p q : Polynomial) : Polynomial :=
  concat p q ++ scale (-1) (concat q p)

private def replaceY (dy : Polynomial) : BinaryWord → Polynomial
  | [] => []
  | b :: w =>
    (if b then dy.map (fun (v, c) => (v ++ w, c)) else []) ++
      (replaceY dy w).map fun (v, c) => (b :: v, c)

private def derive (p q : Polynomial) : Polynomial :=
  q.flatMap fun (w, c) => scale c (replaceY (bracket [([true], 1)] p) w)

private def separator : Polynomial :=
  let x : Polynomial := [([false], 1)]
  let y : Polynomial := [([true], 1)]
  let m := bracket x y
  let u := bracket x m
  let v := bracket m y
  let a := u ++ v
  let b := scale 2 (bracket x (bracket x u)) ++ scale 4 (bracket x (bracket x v)) ++
    scale (-3) (bracket u m) ++ scale 4 (bracket x (bracket v y)) ++ bracket m v ++
    scale 2 (bracket (bracket v y) y)
  bracket b a ++ derive b a ++ scale (-1) (derive a b)

private inductive CoefficientTree where
  | zero
  | leaf (value : ℤ)
  | fork (left right : CoefficientTree)
  deriving DecidableEq

private def CoefficientTree.get : CoefficientTree → BinaryWord → ℤ
  | .leaf c, [] => c
  | .fork l r, b :: w => (if b then r else l).get w
  | _, _ => 0

private def CoefficientTree.addAt (t : CoefficientTree) (c : ℤ) : BinaryWord → CoefficientTree
  | [] => let v := t.get [] + c; if v = 0 then .zero else .leaf v
  | b :: w =>
    let l := match t with | .fork l _ => l | _ => .zero
    let r := match t with | .fork _ r => r | _ => .zero
    let l := if b then l else l.addAt c w
    let r := if b then r.addAt c w else r
    match l, r with | .zero, .zero => .zero | _, _ => .fork l r

private def coefficients : CoefficientTree :=
  separator.foldl (fun t (w, c) => t.addAt c w) .zero

private def CoefficientTree.ofCoefficients : ℕ → List ℤ → CoefficientTree
  | 0, c :: _ => if c = 0 then .zero else .leaf c
  | 0, [] => .zero
  | n + 1, cs =>
    match ofCoefficients n (cs.take (2 ^ n)), ofCoefficients n (cs.drop (2 ^ n)) with
    | .zero, .zero => .zero
    | l, r => .fork l r

/-- Coefficients in binary lexicographic order, validated against the bracket formula below. -/
private def coefficientTable : CoefficientTree :=
  CoefficientTree.ofCoefficients 8 [
    0, 0, 0, 0, 0, 4, -4, 0, 0, -10, 0, 7, 10, -4, -3, 0,
    0, 0, 40, -25, -40, 18, 4, 6, 0, 10, -22, -15, 15, 12, -3, 0,
    0, 10, -40, 15, 0, 13, 17, -15, 40, -40, 0, 36, -23, -27, 3, 7,
    -10, 0, 10, 0, 23, -18, 27, -25, -15, 15, -21, 15, 0, 7, -4, 0,
    0, -4, 0, 7, 40, -40, -18, 12, -40, 27, 40, -27, -10, 54, -33, -4,
    0, 22, -40, -18, 0, 0, 18, 18, 22, -27, 0, 13, 21, -40, 3, 4,
    4, -10, 18, 15, -17, -27, 0, 10, -4, 54, -18, -40, -27, 27, 25, -10,
    3, -30, 33, 0, -3, 22, -25, 0, 3, -10, -3, 10, 4, -4, 0, 0,
    0, 0, 4, -4, -10, 3, 10, -3, 0, 25, -22, 3, 0, -33, 30, -3,
    10, -25, -27, 27, 40, 18, -54, 4, -10, 0, 27, 17, -15, -18, 10, -4,
    -4, -3, 40, -21, -13, 0, 27, -22, -18, -18, 0, 0, 18, 40, -22, 0,
    4, 33, -54, 10, 27, -40, -27, 40, -12, 18, 40, -40, -7, 0, 4, 0,
    0, 4, -7, 0, -15, 21, -15, 15, 25, -27, 18, -23, 0, -10, 0, 10,
    -7, -3, 27, 23, -36, 0, 40, -40, 15, -17, -13, 0, -15, 40, -10, 0,
    0, 3, -12, -15, 15, 22, -10, 0, -6, -4, -18, 40, 25, -40, 0, 0,
    0, 3, 4, -10, -7, 0, 10, 0, 0, 4, -4, 0, 0, 0, 0, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coefficients_eq : coefficients = coefficientTable := by
  decide +kernel

/-- Extend the homogeneous degree-eight coefficient by zero at all other degrees. -/
def coefficient (w : BinaryWord) : ℤ :=
  if w.length = 8 then coefficients.get w else 0

def binaryWords : ℕ → List BinaryWord
  | 0 => [[]]
  | n + 1 => (binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·)

theorem mem_binaryWords (w : BinaryWord) : w ∈ binaryWords w.length := by
  induction w with
  | nil => simp [binaryWords]
  | cons b w ih => cases b <;> simp [binaryWords, List.mem_map, ih]

private theorem binaryWord_support_checks :
    (binaryWords 8).all (fun w =>
      (coefficientTable.get w.reverse == -coefficientTable.get w) &&
        (if (w.filter id).length < 2 then coefficientTable.get w == 0 else true)) = true := by
  decide +kernel

theorem coefficient_reverse (w : BinaryWord) : coefficient w.reverse = -coefficient w := by
  by_cases h : w.length = 8
  · have hm : w ∈ binaryWords 8 := by simpa only [h] using mem_binaryWords w
    have hc := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp binaryWord_support_checks w hm)).1
    simpa only [coefficient, List.length_reverse, h, ite_true, coefficients_eq] using beq_iff_eq.mp hc
  · simp [coefficient, h]

theorem coefficient_eq_zero_of_depth_lt_two (w : BinaryWord) (hw : (w.filter id).length < 2) :
    coefficient w = 0 := by
  by_cases h : w.length = 8
  · have hm : w ∈ binaryWords 8 := by simpa only [h] using mem_binaryWords w
    have hc := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp binaryWord_support_checks w hm)).2
    rw [ite_eq_left hw] at hc
    simpa only [coefficient, h, ite_true, coefficients_eq] using beq_iff_eq.mp hc
  · simp [coefficient, h]

private def increaseHead : List ℕ → Option (List ℕ)
  | [] => none
  | n :: u => some ((n + 1) :: u)

/-- Compositions of a weight, with each part represented by its predecessor. -/
def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (compositions n).map (0 :: ·) ++ (compositions n).filterMap increaseHead

theorem mem_compositions (u : List ℕ) : u ∈ compositions (blockWeight u) := by
  cases u with
  | nil => simp [blockWeight, compositions]
  | cons n u =>
    cases n with
    | zero =>
      have hw : blockWeight (0 :: u) = blockWeight u + 1 := by
        change 0 + 1 + blockWeight u = _
        omega
      rw [hw, compositions]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨u, mem_compositions u, rfl⟩)
    | succ n =>
      have hw : blockWeight ((n + 1) :: u) = blockWeight (n :: u) + 1 := by
        change n + 1 + 1 + blockWeight u = n + 1 + blockWeight u + 1
        omega
      rw [hw, compositions]
      exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨n :: u, mem_compositions (n :: u), rfl⟩)
termination_by blockWeight u
decreasing_by
  all_goals (simp_all only [blockWeight, List.map_cons, List.sum_cons]; omega)

theorem blockWeight_of_mem_compositions {n : ℕ} {u : List ℕ} (h : u ∈ compositions n) :
    blockWeight u = n := by
  induction n generalizing u with
  | zero =>
    have he : u = [] := by simpa [compositions] using h
    simp [he, blockWeight]
  | succ n ih =>
    rw [compositions] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      have hw := ih hv
      change 0 + 1 + blockWeight v = n + 1
      omega
    · obtain ⟨v, hv, he⟩ := List.mem_filterMap.mp h
      cases v with
      | nil => simp [increaseHead] at he
      | cons a v =>
        cases he
        have hw := ih hv
        change a + 1 + blockWeight v = n at hw
        change a + 1 + 1 + blockWeight v = n + 1
        omega

def coefficientSum (ws : List BinaryWord) : ℤ := (ws.map coefficient).sum

private def checkSum (coeffs : CoefficientTree) (ws : List BinaryWord) : ℤ :=
  (ws.map fun w => if w.length = 8 then coeffs.get w else 0).sum

private def shuffleCheck (coeffs : CoefficientTree) (i : ℕ) : Bool :=
  (binaryWords i).all fun u => (binaryWords (8 - i)).all fun v =>
    checkSum coeffs (shuffle u v) == 0

private def stuffleCheck (coeffs : CoefficientTree) (i : ℕ) : Bool :=
  (compositions i).all fun u => (compositions (8 - i)).all fun v =>
    checkSum coeffs ((products (some mergeSize) u v).map encodeBinary) == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem shuffle_checks :
    (List.range 7).all (fun i => shuffleCheck coefficients (i + 1)) = true := by
  rw [coefficients_eq]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem stuffle_checks :
    (List.range 7).all (fun i => stuffleCheck coefficients (i + 1)) = true := by
  rw [coefficients_eq]
  decide +kernel

theorem coefficient_62 : coefficient (encodeBinary [5, 1]) = 4 := by
  rw [coefficient, coefficients_eq]
  decide +kernel

private theorem sum_eq_zero_of_length (ws : List BinaryWord)
    (h : ∀ w ∈ ws, w.length ≠ 8) : coefficientSum ws = 0 := by
  simp only [coefficientSum]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons, coefficient, ite_eq_right (h w (by simp)),
      ih (fun v hv => h v (by simp [hv])), add_zero]

theorem sum_shuffle (u v : BinaryWord) (hu : u ≠ []) (hv : v ≠ []) :
    coefficientSum (shuffle u v) = 0 := by
  by_cases h : u.length + v.length = 8
  · have hu' : 0 < u.length := List.length_pos_iff.mpr hu
    have hv' : 0 < v.length := List.length_pos_iff.mpr hv
    have hc := List.all_eq_true.mp shuffle_checks (u.length - 1) (by simp; omega)
    simp only [Nat.sub_add_cancel hu', shuffleCheck] at hc
    have hm : v ∈ binaryWords (8 - u.length) := by
      convert mem_binaryWords v using 2; omega
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc u (mem_binaryWords u)) v hm)
  · exact sum_eq_zero_of_length _ (fun w hw => shuffle_length u v w hw ▸ h)

private theorem blockWeight_pos (u : List ℕ) (hu : u ≠ []) : 0 < blockWeight u := by
  cases u with
  | nil => contradiction
  | cons n u =>
    change 0 < n + 1 + blockWeight u
    omega

theorem sum_stuffle (u v : List ℕ) (hu : u ≠ []) (hv : v ≠ []) :
    coefficientSum ((products (some mergeSize) u v).map encodeBinary) = 0 := by
  by_cases h : blockWeight u + blockWeight v = 8
  · have hu' := blockWeight_pos u hu
    have hv' := blockWeight_pos v hv
    have hc := List.all_eq_true.mp stuffle_checks (blockWeight u - 1) (by simp; omega)
    simp only [Nat.sub_add_cancel hu', stuffleCheck] at hc
    have hm : v ∈ compositions (8 - blockWeight u) := by
      convert mem_compositions v using 2; omega
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc u (mem_compositions u)) v hm)
  · apply sum_eq_zero_of_length
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    simpa [stuffle_weight u v t ht] using h

end Zlobin2
