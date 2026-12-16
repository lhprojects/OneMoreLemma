import OML.Zlobin2.Ideal

namespace Zlobin2

/-- All assignments of signs to a positive composition in predecessor notation. -/
def signedChoices : List ℕ → List (List Block)
  | [] => [[]]
  | n :: ns => (signedChoices ns).flatMap fun w => [(n, false) :: w, (n, true) :: w]

theorem mem_signedChoices (u : List Block) : u ∈ signedChoices (u.map Prod.fst) := by
  induction u with
  | nil => simp [signedChoices]
  | cons a u ih =>
    obtain ⟨n, s⟩ := a
    refine List.mem_flatMap.mpr ⟨u, ih, ?_⟩
    cases s <;> simp

theorem sizes_of_mem_signedChoices (ns : List ℕ) (u : List Block)
    (hu : u ∈ signedChoices ns) : u.map Prod.fst = ns := by
  induction ns generalizing u with
  | nil => simpa [signedChoices] using hu
  | cons n ns ih =>
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    rcases (by simpa using hu : u = (n, false) :: v ∨ u = (n, true) :: v) with rfl | rfl
    all_goals simp [ih _ hv]

def signedWeight (u : List Block) : ℕ := blockWeight (u.map Prod.fst)

theorem signedWeight_eq_length (u : List Block) : signedWeight u = (encode u).length := by
  rw [signedWeight, ← encodeBinary_length, ← erase_encodeFrom false u, List.length_map]

def admissibleBlocksBool : List Block → Bool
  | [] => false
  | b :: _ => b != (0, false)

@[simp] theorem admissibleBlocksBool_eq_true (u : List Block) :
    admissibleBlocksBool u = true ↔ AdmissibleBlocks u := by
  cases u with
  | nil => simp [admissibleBlocksBool, AdmissibleBlocks]
  | cons a u => simp [admissibleBlocksBool, AdmissibleBlocks]

/-- Word columns of the restricted presentation, in a fixed order for each weight. -/
def admissibleColumns (n : ℕ) : List (List Block) :=
  ((compositions n).flatMap signedChoices).filter admissibleBlocksBool

theorem mem_admissibleColumns (u : List Block) (h : AdmissibleBlocks u) :
    u ∈ admissibleColumns (signedWeight u) := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨u.map Prod.fst, mem_compositions _, mem_signedChoices u⟩,
    (admissibleBlocksBool_eq_true u).mpr h⟩

theorem mem_admissibleColumns_iff (u : List Block) (n : ℕ) :
    u ∈ admissibleColumns n ↔ AdmissibleBlocks u ∧ signedWeight u = n := by
  constructor
  · intro h
    obtain ⟨h, ha⟩ := List.mem_filter.mp h
    obtain ⟨ns, hs, hu⟩ := List.mem_flatMap.mp h
    exact ⟨(admissibleBlocksBool_eq_true u).mp ha,
      (congrArg blockWeight (sizes_of_mem_signedChoices ns u hu)).trans
        (blockWeight_of_mem_compositions hs)⟩
  · rintro ⟨h, rfl⟩
    exact mem_admissibleColumns u h

/-- All ordered nonempty admissible pairs of the given total weight. -/
def orderedComparisonPairs (n : ℕ) : List (List Block × List Block) :=
  (List.range n).flatMap fun i =>
    (admissibleColumns i).flatMap fun u => (admissibleColumns (n - i)).map (u, ·)

theorem mem_orderedComparisonPairs (u v : List Block)
    (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) :
    (u, v) ∈ orderedComparisonPairs (signedWeight u + signedWeight v) := by
  have hn : 0 < signedWeight v := by
    rw [signedWeight_eq_length]
    exact List.length_pos_iff.mpr ((encode_ne_nil false v).mpr hv.ne_nil)
  apply List.mem_flatMap.mpr
  refine ⟨signedWeight u, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨u, mem_admissibleColumns u hu, List.mem_map.mpr ⟨v, ?_, rfl⟩⟩
  simpa using mem_admissibleColumns v hv

def hasDepthOne (pair : List Block × List Block) : Bool :=
  pair.1.length == 1 || pair.2.length == 1

/-- Use one representative for each unordered pair of words when counting rows. -/
def comparisonPairs (n : ℕ) : List (List Block × List Block) :=
  (List.range (n / 2 + 1)).flatMap fun i =>
    let us := admissibleColumns i
    if i = n - i then
      us.zipIdx.flatMap fun (u, j) => (us.drop j).map (u, ·)
    else us.flatMap fun u => (admissibleColumns (n - i)).map (u, ·)

def presentationCounts (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let pairs := comparisonPairs n
  ((admissibleColumns n).length, pairs.length, (pairs.filter hasDepthOne).length,
    (admissibleColumns (n - 1)).length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem presentationCounts_through_eight :
    (List.range 7).map (fun i => presentationCounts (i + 2)) =
      [(4, 1, 1, 1), (12, 4, 4, 4), (36, 22, 19, 12), (108, 84, 64, 36),
        (324, 330, 207, 108), (972, 1188, 636, 324), (2916, 4230, 1931, 972)] := by
  decide +kernel

end Zlobin2
