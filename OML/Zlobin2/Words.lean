import Mathlib.Data.List.Basic

/-! Word products as lists of output words. Repeated outputs retain multiplicity. -/

namespace Zlobin2

def mergedTerms (merge : Option (α → α → α)) (a b : α) (ws : List (List α)) :
    List (List α) :=
  match merge with | none => [] | some f => ws.map (f a b :: ·)

private def interleaveStep (merge : Option (α → α → α)) (a : α) (u : List α)
    (left : List α → List (List α)) : List α → List (List α)
  | [] => [a :: u]
  | b :: v =>
      (left (b :: v)).map (a :: ·) ++ (interleaveStep merge a u left v).map (b :: ·) ++
      mergedTerms merge a b (left v)

/-- Interleave two words, optionally adding the branch that merges their heads. -/
def products (merge : Option (α → α → α)) : List α → List α → List (List α)
  | [], v => [v]
  | a :: u, v => interleaveStep merge a u (products merge u) v
termination_by structural u _ => u

theorem products_nil_right (m : Option (α → α → α)) (a : α) (u : List α) :
    products m (a :: u) [] = [a :: u] := rfl

theorem products_cons (m : Option (α → α → α)) (a : α) (u : List α) (b : α) (v : List α) :
    products m (a :: u) (b :: v) =
      (products m u (b :: v)).map (a :: ·) ++
      (products m (a :: u) v).map (b :: ·) ++
      mergedTerms m a b (products m u v) := rfl

abbrev shuffle (u v : List α) := products none u v

theorem map_products (f : α → β) (m : Option (α → α → α))
    (n : Option (β → β → β))
    (compat : ∀ a b, (m.map (fun g => f (g a b))) = n.map (fun g => g (f a) (f b)))
    (u v : List α) :
    (products m u v).map (List.map f) = products n (u.map f) (v.map f) := by
  cases u with
  | nil => simp [products]
  | cons a u =>
    cases v with
    | nil => simp [products_nil_right]
    | cons b v =>
      have left := map_products f m n compat u (b :: v)
      have right := map_products f m n compat (a :: u) v
      have both := map_products f m n compat u v
      have left' := congrArg (List.map (f a :: ·)) left
      have right' := congrArg (List.map (f b :: ·)) right
      have h := compat a b
      cases m with
      | none =>
        cases n with
        | none =>
          simpa only [List.map_cons, products_cons, mergedTerms, List.append_nil, List.map_append,
            List.map_map, Function.comp_def] using congrArg₂ (· ++ ·) left' right'
        | some g => simp at h
      | some g =>
        cases n with
        | none => simp at h
        | some k =>
          have both' := congrArg (List.map (f (g a b) :: ·)) both
          simp only [Option.map_some, Option.some.injEq] at h
          rw [h] at both'
          simpa only [List.map_cons, products_cons, mergedTerms, List.map_append,
            List.map_map, Function.comp_def, h] using
            congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) left' right') both'
termination_by u.length + v.length

/-- A sign is represented by its negativity bit. -/
inductive Letter where
  | zero
  | sign (negative : Bool)
  deriving DecidableEq

abbrev Word := List Letter
abbrev BinaryWord := List Bool

def eraseSign : Letter → Bool
  | .zero => false
  | .sign _ => true

/-- The natural number in a block is the exponent minus one. -/
abbrev Block := ℕ × Bool

def mergeSize (a b : ℕ) : ℕ := a + b + 1

def mergeBlock (a b : Block) : Block :=
  (mergeSize a.1 b.1, a.2 ^^ b.2)

abbrev stuffle (a b : List Block) := products (some mergeBlock) a b

def encodeFrom (negative : Bool) : List Block → Word
  | [] => []
  | (n, sign) :: tail =>
      List.replicate n .zero ++
        .sign (negative ^^ sign) :: encodeFrom (negative ^^ sign) tail

abbrev encode := encodeFrom false

/-- Parse blocks while remembering the previous cumulative sign and the pending zeros. -/
def decodeFrom (negative : Bool) (zeros : ℕ) : Word → Option (List Block)
  | [] => if zeros = 0 then some [] else none
  | .zero :: w => decodeFrom negative (zeros + 1) w
  | .sign s :: w => (decodeFrom s 0 w).map ((zeros, negative ^^ s) :: ·)

private theorem decode_replicate (negative : Bool) (n k : ℕ) (w : Word) :
    decodeFrom negative k (List.replicate n .zero ++ w) = decodeFrom negative (n + k) w := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, decodeFrom, ih]
    rw [show n + (k + 1) = n + 1 + k by omega]

theorem decode_encodeFrom (negative : Bool) (u : List Block) :
    decodeFrom negative 0 (encodeFrom negative u) = some u := by
  induction u generalizing negative with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨n, s⟩ := a
    simp only [encodeFrom, decode_replicate, Nat.add_zero, decodeFrom, ih, Option.map_some]
    cases negative <;> cases s <;> rfl

def encodeBinary : List ℕ → BinaryWord
  | [] => []
  | n :: tail => List.replicate n false ++ true :: encodeBinary tail

@[simp] theorem erase_encodeFrom (negative : Bool) (a : List Block) :
    (encodeFrom negative a).map eraseSign = encodeBinary (a.map Prod.fst) := by
  induction a generalizing negative with
  | nil => rfl
  | cons b a ih =>
    rcases b with ⟨n, sign⟩
    simp [encodeFrom, encodeBinary, List.map_replicate, eraseSign, ih]

theorem erase_shuffle (u v : Word) :
    (shuffle u v).map (List.map eraseSign) = shuffle (u.map eraseSign) (v.map eraseSign) :=
  map_products eraseSign none none (by intros; rfl) u v

theorem erase_stuffle (u v : List Block) :
    ((stuffle u v).map encode).map (List.map eraseSign) =
      (products (some mergeSize) (u.map Prod.fst) (v.map Prod.fst)).map encodeBinary := by
  rw [← map_products Prod.fst (some mergeBlock) (some mergeSize) (by intros; rfl) u v]
  simp [List.map_map, Function.comp_def]

/-- Every interleaving preserves additive weight if merging adds weights. -/
theorem products_weight (m : Option (α → α → α)) (weight : α → ℕ)
    (compat : ∀ f ∈ m, ∀ a b, weight (f a b) = weight a + weight b)
    (u v w : List α) (hw : w ∈ products m u v) :
    (w.map weight).sum = (u.map weight).sum + (v.map weight).sum := by
  cases u with
  | nil =>
    have he : w = v := by simpa [products] using hw
    simp [he]
  | cons a u =>
    cases v with
    | nil =>
      have he : w = a :: u := by simpa [products_nil_right] using hw
      simp [he]
    | cons b v =>
      have hw' : w ∈
          (products m u (b :: v)).map (a :: ·) ++
          (products m (a :: u) v).map (b :: ·) ++
          mergedTerms m a b (products m u v) := by
        rw [products_cons] at hw
        exact hw
      simp only [List.mem_append, List.mem_map] at hw'
      rcases hw' with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | h
      · have := products_weight m weight compat u (b :: v) t ht
        simp only [List.map_cons, List.sum_cons] at *
        omega
      · have := products_weight m weight compat (a :: u) v t ht
        simp only [List.map_cons, List.sum_cons] at *
        omega
      · cases m with
        | none => simp [mergedTerms] at h
        | some f =>
          change w ∈ (products (some f) u v).map (f a b :: ·) at h
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
          have := products_weight (some f) weight compat u v t ht
          simp only [List.map_cons, List.sum_cons, compat f (by simp : f ∈ some f)]
          omega
termination_by u.length + v.length

theorem shuffle_length (u v w : List α) (hw : w ∈ shuffle u v) :
    w.length = u.length + v.length := by
  simpa using products_weight none (fun _ : α => 1) (by simp) u v w hw

def blockWeight (u : List ℕ) : ℕ := (u.map (· + 1)).sum

@[simp] theorem encodeBinary_length (u : List ℕ) :
    (encodeBinary u).length = blockWeight u := by
  induction u with
  | nil => rfl
  | cons n u ih => simp [encodeBinary, blockWeight, ih]; omega

theorem stuffle_weight (u v w : List ℕ) (hw : w ∈ products (some mergeSize) u v) :
    blockWeight w = blockWeight u + blockWeight v :=
  products_weight (some mergeSize) (· + 1) (by
    simp only [Option.mem_some_iff]
    rintro f rfl a b
    simp only [mergeSize]
    omega) u v w hw

/-- Nonempty words whose final letter carries a sign. -/
inductive EndsInSign : Word → Prop where
  | last (s : Bool) : EndsInSign [.sign s]
  | cons (x : Letter) {w : Word} : EndsInSign w → EndsInSign (x :: w)

theorem EndsInSign.prepend (xs : Word) {w : Word} (h : EndsInSign w) :
    EndsInSign (xs ++ w) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact .cons x ih

theorem encodeFrom_ends (negative : Bool) (u : List Block) (h : u ≠ []) :
    EndsInSign (encodeFrom negative u) := by
  induction u generalizing negative with
  | nil => contradiction
  | cons a u ih =>
    obtain ⟨n, s⟩ := a
    refine EndsInSign.prepend _ ?_
    cases u with
    | nil => exact .last _
    | cons b u => exact .cons _ (ih _ (by simp))

theorem EndsInSign.exists_encodeFrom {w : Word} (h : EndsInSign w) (negative : Bool) :
    ∃ u : List Block, u ≠ [] ∧ encodeFrom negative u = w := by
  induction h generalizing negative with
  | last s =>
    refine ⟨[(0, negative ^^ s)], by simp, ?_⟩
    cases negative <;> cases s <;> rfl
  | cons a h ih =>
    cases a with
    | zero =>
      obtain ⟨u, hu, rfl⟩ := ih negative
      cases u with
      | nil => contradiction
      | cons a u =>
        obtain ⟨n, s⟩ := a
        exact ⟨(n + 1, s) :: u, by simp, rfl⟩
    | sign s =>
      obtain ⟨u, _, rfl⟩ := ih s
      refine ⟨(0, negative ^^ s) :: u, by simp, ?_⟩
      cases negative <;> cases s <;> rfl

def AdmissibleWord (w : Word) : Prop :=
  EndsInSign w ∧ w.head? ≠ some (.sign false)

end Zlobin2
