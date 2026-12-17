import OML.EulerFibonacci.WordAlgebra
import OML.PolylogDepth.RatiosShuffle

/-! # The primitive coproduct and its duality with the word shuffle -/

namespace EulerFibonacci

noncomputable section

open PolylogDepth.Ratios.Shuffle

variable {α : Type*}

/-- A concrete model for the tensor-product word basis. -/
abbrev PairWordAlgebra (α : Type*) :=
  MonoidAlgebra (ZMod 2) (FreeMonoid α × FreeMonoid α)

def pairWord (u v : List α) : FreeMonoid α × FreeMonoid α :=
  (FreeMonoid.ofList u, FreeMonoid.ofList v)

def pairMonomial (u v : List α) : PairWordAlgebra α :=
  MonoidAlgebra.of _ _ (pairWord u v)

@[simp] theorem pairMonomial_nil : pairMonomial ([] : List α) [] = 1 := by
  change MonoidAlgebra.of _ _ 1 = _
  rw [map_one]

theorem pairMonomial_mul (u₁ v₁ u₂ v₂ : List α) :
    pairMonomial u₁ v₁ * pairMonomial u₂ v₂ = pairMonomial (u₁ ++ u₂) (v₁ ++ v₂) :=
  (map_mul (MonoidAlgebra.of _ _) (pairWord u₁ v₁) (pairWord u₂ v₂)).symm

def pairPolynomial (l : List (List α × List α)) : PairWordAlgebra α :=
  (l.map fun (u, v) => pairMonomial u v).sum

@[simp] theorem pairPolynomial_nil : pairPolynomial ([] : List (List α × List α)) = 0 := rfl

theorem pairPolynomial_append (l r : List (List α × List α)) :
    pairPolynomial (l ++ r) = pairPolynomial l + pairPolynomial r := by
  simp [pairPolynomial]

theorem pairPolynomial_prepend_left (a : α) (l : List (List α × List α)) :
    pairPolynomial (l.map fun (u, v) => (a :: u, v)) = pairMonomial [a] [] * pairPolynomial l := by
  induction l with
  | nil => simp
  | cons uv l ih =>
    obtain ⟨u, v⟩ := uv
    simp only [pairPolynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ← ih, pairMonomial_mul]
    rfl

theorem pairPolynomial_prepend_right (a : α) (l : List (List α × List α)) :
    pairPolynomial (l.map fun (u, v) => (u, a :: v)) = pairMonomial [] [a] * pairPolynomial l := by
  induction l with
  | nil => simp
  | cons uv l ih =>
    obtain ⟨u, v⟩ := uv
    simp only [pairPolynomial, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ← ih, pairMonomial_mul]
    rfl

/-- Assign every position of the input word to either the left or the right factor. -/
def complementarySubwords : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: w =>
    (complementarySubwords w).map (fun (u, v) => (a :: u, v)) ++
      (complementarySubwords w).map (fun (u, v) => (u, a :: v))

/-- A letter maps to the sum of its copies in the first and second tensor factors. -/
def wordCoproduct : WordAlgebra α →ₐ[ZMod 2] PairWordAlgebra α :=
  MonoidAlgebra.lift _ _ _ (FreeMonoid.lift fun a => pairMonomial [a] [] + pairMonomial [] [a])

@[simp] theorem wordCoproduct_letter (a : α) :
    wordCoproduct (wordMonomial [a]) = pairMonomial [a] [] + pairMonomial [] [a] := by
  simp only [wordCoproduct, wordMonomial, MonoidAlgebra.lift_of,
    FreeMonoid.ofList_singleton, FreeMonoid.lift_eval_of]

theorem wordCoproduct_wordMonomial (w : List α) :
    wordCoproduct (wordMonomial w) = pairPolynomial (complementarySubwords w) := by
  induction w with
  | nil => simp [complementarySubwords, pairPolynomial]
  | cons a w ih =>
    change wordCoproduct (wordMonomial ([a] ++ w)) = _
    rw [wordMonomial_append, map_mul, wordCoproduct_letter, ih, complementarySubwords,
      pairPolynomial_append, pairPolynomial_prepend_left, pairPolynomial_prepend_right, add_mul]

private theorem count_cons_list {α : Type*} [DecidableEq α] (a : α) (u : List α) (l : List (List α)) :
    ((l.map (a :: ·)).count u) =
      if u.head? = some a then l.count u.tail else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    cases u with
    | nil => simp [ih]
    | cons b u =>
      by_cases h : a = b
      · subst b
        simp [List.count_cons, ih]
      · simp [ih, h, Ne.symm h]

private theorem count_cons_left [DecidableEq α] (a : α) (u v : List α)
    (l : List (List α × List α)) :
    (l.map (fun (p, q) => (a :: p, q))).count (u, v) =
      if u.head? = some a then l.count (u.tail, v) else 0 := by
  induction l with
  | nil => simp
  | cons pq l ih =>
    obtain ⟨p, q⟩ := pq
    cases u with
    | nil => simp [ih]
    | cons b u =>
      by_cases h : a = b
      · subst b
        simp [List.count_cons, ih]
      · simp [ih, h, Ne.symm h]

private theorem count_cons_right [DecidableEq α] (a : α) (u v : List α)
    (l : List (List α × List α)) :
    (l.map (fun (p, q) => (p, a :: q))).count (u, v) =
      if v.head? = some a then l.count (u, v.tail) else 0 := by
  induction l with
  | nil => simp
  | cons pq l ih =>
    obtain ⟨p, q⟩ := pq
    cases v with
    | nil => simp [ih]
    | cons b v =>
      by_cases h : a = b
      · subst b
        simp [List.count_cons, ih]
      · simp [ih, h, Ne.symm h]

/-- Selecting complementary subwords and shuffling are transposes, even before
reducing the word multiplicities modulo two. -/
theorem complementarySubwords_count [DecidableEq α] (w u v : List α) :
    (complementarySubwords w).count (u, v) = (shuffles u v).count w := by
  have hnil (u : List α) : shuffles u [] = [u] := by cases u <;> simp [shuffles]
  induction w generalizing u v with
  | nil =>
    cases u <;> cases v <;> simp [complementarySubwords, shuffles, count_cons_list]
  | cons a w ih =>
    cases u <;> cases v <;>
      simp [complementarySubwords, shuffles, count_cons_left, count_cons_right, count_cons_list, ih,
        List.count_cons, hnil]
    all_goals grind

theorem pairPolynomial_coeff [DecidableEq α] (l : List (List α × List α)) (u v : List α) :
    (pairPolynomial l).coeff (pairWord u v) = (l.count (u, v) : ZMod 2) := by
  induction l with
  | nil => simp
  | cons pq l ih =>
    obtain ⟨p, q⟩ := pq
    change (pairMonomial p q + pairPolynomial l).coeff _ = _
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    by_cases h : (p, q) = (u, v)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [pairMonomial, MonoidAlgebra.of, add_comm]
    · have h' : pairWord p q ≠ pairWord u v := by
        simpa [pairWord, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] using h
      simp [pairMonomial, MonoidAlgebra.of, h', h]

/-- The coefficient of `u ⊗ v` in the primitive coproduct counts shuffles
of `u` and `v` that give the input word. -/
theorem wordCoproduct_coeff [DecidableEq α] (w u v : List α) :
    (wordCoproduct (wordMonomial w)).coeff (pairWord u v) = ((shuffles u v).count w : ZMod 2) := by
  rw [wordCoproduct_wordMonomial, pairPolynomial_coeff, complementarySubwords_count]

end

end EulerFibonacci
