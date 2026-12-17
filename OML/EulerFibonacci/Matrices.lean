import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Lex
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The strict, half, and weak coefficient matrices -/

namespace EulerFibonacci

/-- Boolean parts encode one (`false`) and two (`true`).
Boolean letters encode the zero (`false`) and nonzero (`true`) pole. -/
abbrev BinaryWord := List Bool

def blockWeight : List Bool → ℕ
  | [] => 0
  | false :: s => 1 + blockWeight s
  | true :: s => 2 + blockWeight s

/-- The row word (q_s) formed by choosing (XV) in each two-letter block. -/
def rowWord : List Bool → BinaryWord
  | [] => []
  | false :: s => true :: rowWord s
  | true :: s => false :: true :: rowWord s

/-- The product (P_t), with multiplicity retained before reduction. -/
def blockWords : List Bool → List BinaryWord
  | [] => [[]]
  | false :: t => (blockWords t).map (true :: ·)
  | true :: t =>
    (blockWords t).map (fun q => false :: true :: q) ++
      (blockWords t).map (fun q => true :: false :: q)

/-- Expand each occurrence of `a` into either letter, retaining multiplicity. -/
private def expandWords (a : Bool) : BinaryWord → List BinaryWord
  | [] => [[]]
  | b :: q =>
    if b = a then
      (expandWords a q).map (false :: ·) ++ (expandWords a q).map (true :: ·)
    else (expandWords a q).map (b :: ·)

/-- `V → X+Y`, with the zero letter fixed. -/
def halfWords : BinaryWord → List BinaryWord := expandWords true

/-- `X → X+V`, with the nonzero letter fixed. -/
def weakWords : BinaryWord → List BinaryWord := expandWords false

def strictEntry (s t : List Bool) : ZMod 2 :=
  ((blockWords t).count (rowWord s) : ZMod 2)

def halfEntry (s t : List Bool) : ZMod 2 :=
  (((blockWords t).flatMap halfWords).count (rowWord s) : ZMod 2)

def weakEntry (s t : List Bool) : ZMod 2 :=
  ((((blockWords t).filter fun q => q.getLast? == some true).flatMap weakWords).count (rowWord s) :
    ZMod 2)

def BlockIndex (w : ℕ) := {s : List Bool // blockWeight s = w}

def strictMatrix (w : ℕ) : Matrix (BlockIndex w) (BlockIndex w) (ZMod 2) :=
  fun i j => strictEntry i.val j.val

def halfMatrix (w : ℕ) : Matrix (BlockIndex w) (BlockIndex w) (ZMod 2) :=
  fun i j => halfEntry i.val j.val

def weakMatrix (w : ℕ) : Matrix (BlockIndex w) (BlockIndex w) (ZMod 2) :=
  fun i j => weakEntry i.val j.val

private theorem count_prefix_map (r q : BinaryWord) (l : List BinaryWord) :
    (l.map (r ++ ·)).count (r ++ q) = l.count q := by
  induction l with
  | nil => simp
  | cons p l ih => simp [List.count_cons, ih]

private theorem count_map_incompatible_heads (a b : Bool) (p q : BinaryWord)
    (l : List BinaryWord) (h : a ≠ b) :
    (l.map ((a :: p) ++ ·)).count (b :: q) = 0 := by
  induction l with
  | nil => simp
  | cons r l ih => simpa [List.count_cons, h] using ih

private theorem expandWords_count_self (a : Bool) (q : BinaryWord) :
    (expandWords a q).count q = 1 := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    have same : ((expandWords a q).map (b :: ·)).count (b :: q) = 1 :=
      (count_prefix_map [b] q _).trans ih
    have other (c : Bool) (h : c ≠ b) :
        ((expandWords a q).map (c :: ·)).count (b :: q) = 0 :=
      count_map_incompatible_heads c b [] q _ h
    cases a <;> cases b <;> simp [expandWords, same, other]

/-- Every expansion has the same length and loses only occurrences of `a`. -/
private theorem expandWords_mem {a : Bool} {q r : BinaryWord} (h : r ∈ expandWords a q) :
    r.length = q.length ∧ r.count a ≤ q.count a ∧
      (r.count a = q.count a → r = q) := by
  induction q generalizing r with
  | nil =>
    have : r = [] := by simpa [expandWords] using h
    subst r
    simp
  | cons b q ih =>
    by_cases hab : b = a
    · subst b
      simp only [expandWords, ite_true, eq_self, List.mem_append] at h
      rcases h with hf | ht
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
        obtain ⟨hl, hc, he⟩ := ih hp
        cases a with
        | false =>
          simp only [List.length_cons, hl, List.count_cons_self, true_and]
          exact ⟨by omega, fun e => congrArg (false :: ·) (he (by omega))⟩
        | true =>
          simp only [List.length_cons, hl, List.count_cons_of_ne (by decide : false ≠ true),
            List.count_cons_self, true_and]
          exact ⟨by omega, fun e => by omega⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hl, hc, he⟩ := ih hp
        cases a with
        | false =>
          simp only [List.length_cons, hl, List.count_cons_of_ne (by decide : true ≠ false),
            List.count_cons_self, true_and]
          exact ⟨by omega, fun e => by omega⟩
        | true =>
          simp only [List.length_cons, hl, List.count_cons_self, true_and]
          exact ⟨by omega, fun e => congrArg (true :: ·) (he (by omega))⟩
    · have h' : r ∈ (expandWords a q).map (b :: ·) := by simpa [expandWords, hab] using h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h'
      obtain ⟨hl, hc, he⟩ := ih hp
      simp only [List.length_cons, hl, List.count_cons_of_ne hab, true_and]
      exact ⟨hc, fun e => congrArg (b :: ·) (he e)⟩

theorem length_of_mem_halfWords {p q : BinaryWord} (h : q ∈ halfWords p) :
    q.length = p.length := (expandWords_mem h).1

theorem length_of_mem_weakWords {p q : BinaryWord} (h : q ∈ weakWords p) :
    q.length = p.length := (expandWords_mem h).1

private theorem count_nil_map_cons (a : Bool) (l : List BinaryWord) :
    (l.map (a :: ·)).count [] = 0 := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ih]

private theorem count_map_cons (a b : Bool) (q : BinaryWord) (l : List BinaryWord) :
    (l.map (a :: ·)).count (b :: q) = if a = b then l.count q else 0 := by
  by_cases h : a = b
  · subst b
    simp only [eq_self, ite_true]
    exact count_prefix_map [a] q l
  · simpa [h] using count_map_incompatible_heads a b [] q l h

/-- The basis transposes of the two triangular letter substitutions are one another. -/
theorem halfWords_count_eq_weakWords_count (p q : BinaryWord) :
    (halfWords p).count q = (weakWords q).count p := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      cases b <;> simp [halfWords, weakWords, expandWords, count_nil_map_cons]
  | cons a p ih =>
    cases q with
    | nil => cases a <;> simp [halfWords, weakWords, expandWords, count_nil_map_cons]
    | cons b q =>
      have h := ih q
      unfold halfWords weakWords at h ⊢
      cases a <;> cases b <;> simp [expandWords, count_map_cons, h]

private theorem expandWords_count_of_same_grade (a : Bool) {q r : BinaryWord}
    (h : r.count a = q.count a) : (expandWords a q).count r = [q].count r := by
  by_cases he : r = q
  · subst r
    simpa using expandWords_count_self a q
  · have hn : r ∉ expandWords a q := fun hm => he ((expandWords_mem hm).2.2 h)
    simp [List.count_eq_zero.mpr hn, Ne.symm he]

theorem strictEntry_self (s : List Bool) : strictEntry s s = 1 := by
  induction s with
  | nil => decide
  | cons a s ih =>
    cases a with
    | false =>
      change (((blockWords s).map ([true] ++ ·)).count ([true] ++ rowWord s) : ZMod 2) = 1
      rwa [count_prefix_map]
    | true =>
      simp only [strictEntry, rowWord, blockWords, List.count_append]
      change
        (↑(((blockWords s).map ([false, true] ++ ·)).count ([false, true] ++ rowWord s) +
          ((blockWords s).map ((true :: [false]) ++ ·)).count
            (false :: true :: rowWord s)) : ZMod 2) = 1
      rw [count_prefix_map, count_map_incompatible_heads true false _ _ _ (by decide), add_zero]
      exact ih

theorem rowWord_le_of_mem_blockWords {t : List Bool} {q : BinaryWord}
    (hq : q ∈ blockWords t) : rowWord t ≤ q := by
  induction t generalizing q with
  | nil =>
    have : q = [] := by simpa [blockWords] using hq
    subst q
    exact le_rfl
  | cons a t ih =>
    cases a with
    | false =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact List.cons_le_cons true (ih hp)
    | true =>
      rcases List.mem_append.mp hq with hleft | hright
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hleft
        exact List.cons_le_cons false (List.cons_le_cons true (ih hp))
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hright
        exact le_of_lt (List.Lex.rel (by decide : false < true))

/-- The strict matrix vanishes above the diagonal in lexicographic row order. -/
theorem strictEntry_eq_zero_of_rowWord_lt {s t : List Bool} (h : rowWord s < rowWord t) :
    strictEntry s t = 0 := by
  have hn : rowWord s ∉ blockWords t := fun hm =>
    (not_lt_of_ge (rowWord_le_of_mem_blockWords hm)) h
  simp [strictEntry, List.count_eq_zero.mpr hn]

theorem rowWord_injective : Function.Injective rowWord := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons b t => cases b <;> simp [rowWord] at h
  | cons a s ih =>
    intro t h
    cases t with
    | nil => cases a <;> simp [rowWord] at h
    | cons b t =>
      cases a <;> cases b <;> simp [rowWord] at h ⊢
      all_goals exact ih h

theorem rowWord_length (s : List Bool) : (rowWord s).length = blockWeight s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [rowWord, blockWeight, ih] <;> omega

/-- The grading used for the diagonal blocks in all three matrices. -/
def twoCount (s : List Bool) : ℕ := s.count true

theorem rowWord_count_X (s : List Bool) : (rowWord s).count false = twoCount s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [rowWord, twoCount] at ih ⊢ <;> omega

theorem blockWords_degree {t : List Bool} {q : BinaryWord} (h : q ∈ blockWords t) :
    q.length = blockWeight t ∧ q.count false = twoCount t := by
  induction t generalizing q with
  | nil =>
    obtain rfl : q = [] := by simpa [blockWords] using h
    exact ⟨rfl, rfl⟩
  | cons a t ih =>
    cases a with
    | false =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hl, hc⟩ := ih hp
      simp [blockWeight, twoCount, hl, hc, Nat.add_comm]
    | true =>
      rcases List.mem_append.mp h with h₁ | h₂
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₁
        obtain ⟨hl, hc⟩ := ih hp
        simp [blockWeight, twoCount, hl, hc, Nat.add_comm]
        omega
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₂
        obtain ⟨hl, hc⟩ := ih hp
        simp [blockWeight, twoCount, hl, hc, Nat.add_comm]
        omega

private theorem binary_counts (q : BinaryWord) : q.count false + q.count true = q.length := by
  induction q with
  | nil => rfl
  | cons b q ih => cases b <;> simp <;> omega

private theorem count_expanded_of_same_grade (a : Bool) (l : List BinaryWord) (r : BinaryWord)
    (h : ∀ q ∈ l, r.count a = q.count a) :
    (l.flatMap (expandWords a)).count r = l.count r := by
  have he : l.flatMap (fun q => [q]) = l := by simp
  conv_rhs => rw [← he]
  rw [List.count_flatMap, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro q hq
  exact expandWords_count_of_same_grade a (h q hq)

private theorem rowWord_ends_V {s : List Bool} (hs : s ≠ []) :
    (rowWord s).getLast? = some true := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    cases s with
    | nil => cases a <;> rfl
    | cons b s =>
      have h := ih (by simp)
      cases b <;> cases a <;> simpa [rowWord] using h

theorem strictEntry_eq_zero_of_twoCount_ne {s t : List Bool}
    (h : twoCount s ≠ twoCount t) : strictEntry s t = 0 := by
  have hn : rowWord s ∉ blockWords t := fun hm => h ((rowWord_count_X s).symm.trans
    (blockWords_degree hm).2)
  simp [strictEntry, List.count_eq_zero.mpr hn]

/-- The substitution (V \mapsto X+Y) can only increase the number of zero letters. -/
theorem halfEntry_eq_zero_of_twoCount_lt {s t : List Bool}
    (h : twoCount s < twoCount t) : halfEntry s t = 0 := by
  have hn : rowWord s ∉ (blockWords t).flatMap halfWords := by
    intro hm
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨_, hc⟩ := blockWords_degree hq
    obtain ⟨hl, hle, _⟩ := expandWords_mem hr
    have hs := rowWord_count_X s
    have hsumr := binary_counts (rowWord s)
    have hsumq := binary_counts q
    omega
  simp [halfEntry, List.count_eq_zero.mpr hn]

/-- On a diagonal block the half matrix agrees with the strict matrix. -/
theorem halfEntry_eq_strictEntry {s t : List Bool} (hw : blockWeight s = blockWeight t)
    (h : twoCount s = twoCount t) : halfEntry s t = strictEntry s t := by
  unfold halfEntry strictEntry halfWords
  rw [count_expanded_of_same_grade]
  intro q hq
  obtain ⟨hl, hc⟩ := blockWords_degree hq
  have hs := rowWord_count_X s
  have hls := rowWord_length s
  have hsumr := binary_counts (rowWord s)
  have hsumq := binary_counts q
  omega

/-- The substitution (X \mapsto X+V) can only decrease the number of zero letters. -/
theorem weakEntry_eq_zero_of_twoCount_gt {s t : List Bool}
    (h : twoCount t < twoCount s) : weakEntry s t = 0 := by
  have hn : rowWord s ∉ ((blockWords t).filter fun q => q.getLast? == some true).flatMap
      weakWords := by
    intro hm
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hm
    have hc := (blockWords_degree (List.mem_filter.mp hq).1).2
    have hs := rowWord_count_X s
    have hle := (expandWords_mem hr).2.1
    omega
  simp [weakEntry, List.count_eq_zero.mpr hn]

/-- The projection before weak substitution preserves the diagonal coefficient
because a nonempty row ends in the nonzero letter. -/
theorem weakEntry_eq_strictEntry {s t : List Bool} (hs : s ≠ [])
    (h : twoCount s = twoCount t) : weakEntry s t = strictEntry s t := by
  unfold weakEntry strictEntry weakWords
  rw [count_expanded_of_same_grade, List.count_filter (by simp [rowWord_ends_V hs])]
  intro q hq
  exact (rowWord_count_X s).trans (h.trans (blockWords_degree (List.mem_filter.mp hq).1).2.symm)

private theorem indexRow_injective (w : ℕ) :
    Function.Injective (fun s : BlockIndex w => rowWord s.val) :=
  fun _ _ h => Subtype.ext (rowWord_injective h)

private def rowVector (w : ℕ) (s : BlockIndex w) (i : Fin w) : Bool :=
  (rowWord s.val)[i.val]'(by rw [rowWord_length, s.property]; exact i.isLt)

private theorem rowVector_injective (w : ℕ) : Function.Injective (rowVector w) := by
  intro s t h
  apply indexRow_injective w
  apply List.ext_getElem
  · rw [rowWord_length, rowWord_length, s.property, t.property]
  · intro i hs _
    exact congrFun h ⟨i, by simpa [rowWord_length, s.property] using hs⟩

instance (w : ℕ) : Finite (BlockIndex w) := Finite.of_injective _ (rowVector_injective w)

noncomputable instance (w : ℕ) : Fintype (BlockIndex w) := Fintype.ofFinite _

instance (w : ℕ) : LinearOrder (BlockIndex w) :=
  LinearOrder.lift' (fun s => rowWord s.val) (indexRow_injective w)

/-- The strict negative coefficient matrix has determinant one in every weight. -/
theorem strictMatrix_det (w : ℕ) : (strictMatrix w).det = 1 := by
  classical
  have ht : (strictMatrix w).IsLowerTriangular := fun _ _ h =>
    strictEntry_eq_zero_of_rowWord_lt h
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [strictMatrix, strictEntry_self]

private theorem det_eq_strict_of_blocks {w : ℕ} {G : Type*} [LinearOrder G]
    (M : Matrix (BlockIndex w) (BlockIndex w) (ZMod 2)) (grade : BlockIndex w → G)
    (hstrict : (strictMatrix w).BlockTriangular grade) (hM : M.BlockTriangular grade)
    (hdiag : ∀ i j, grade i = grade j → M i j = strictMatrix w i j) :
    M.det = 1 := by
  classical
  rw [← strictMatrix_det w, hM.det, hstrict.det]
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  ext i j
  exact hdiag i.val j.val (i.property.trans j.property.symm)

/-- The half-argument coefficient matrix has determinant one in every weight. -/
theorem halfMatrix_det (w : ℕ) : (halfMatrix w).det = 1 := by
  let grade : BlockIndex w → ℕᵒᵈ := fun i => OrderDual.toDual (twoCount i.val)
  apply det_eq_strict_of_blocks (halfMatrix w) grade
  · intro i j h
    exact strictEntry_eq_zero_of_twoCount_ne (ne_of_lt h)
  · intro i j h
    exact halfEntry_eq_zero_of_twoCount_lt h
  · intro i j h
    exact halfEntry_eq_strictEntry (i.property.trans j.property.symm)
      (congrArg OrderDual.ofDual h)

/-- The weak negative coefficient matrix has determinant one in positive weights.
Its projection onto words ending in the nonzero pole kills the empty word. -/
theorem weakMatrix_det {w : ℕ} (hw : 0 < w) : (weakMatrix w).det = 1 := by
  let grade : BlockIndex w → ℕ := fun i => twoCount i.val
  apply det_eq_strict_of_blocks (weakMatrix w) grade
  · intro i j h
    exact strictEntry_eq_zero_of_twoCount_ne (ne_of_gt h)
  · intro i j h
    exact weakEntry_eq_zero_of_twoCount_gt h
  · intro i j h
    have hne : i.val ≠ [] := by
      intro hi
      have hzero : 0 = w := by simpa [hi, blockWeight] using i.property
      omega
    exact weakEntry_eq_strictEntry hne h

/-- The manuscript's example with rows and columns `(1,1,1),(2,1),(1,2)`. -/
theorem weightThreeEntries :
    let indices := [[false, false, false], [true, false], [false, true]]
    indices.map (fun s => indices.map (strictEntry s)) = [[1,0,0],[0,1,0],[0,1,1]] ∧
    indices.map (fun s => indices.map (halfEntry s)) = [[1,0,0],[1,1,0],[1,1,1]] ∧
    indices.map (fun s => indices.map (weakEntry s)) = [[1,0,1],[0,1,0],[0,1,1]] := by
  decide

end EulerFibonacci
