import OML.Zlobin2.Separator
import OML.Zlobin2.DifferentialProducts
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

namespace Zlobin2

section Coproduct

variable {α : Type*} [DecidableEq α]

/-- The tensor coefficient of a concatenation monomial. Each head goes to
one factor, or splits between the factors if its two parts merge to that head.
The empty monomial has only the unit tensor coefficient. -/
def monomialCoproduct (merge : Option (α → α → α)) :
    List α → List α → List α → ℕ
  | [], u, v => if u = [] ∧ v = [] then 1 else 0
  | c :: w, u, v =>
      (match u with
        | [] => 0
        | a :: u' => if c = a then monomialCoproduct merge w u' v else 0) +
      (match v with
        | [] => 0
        | b :: v' => if c = b then monomialCoproduct merge w u v' else 0) +
      (match merge, u, v with
        | some f, a :: u', b :: v' =>
          if c = f a b then monomialCoproduct merge w u' v' else 0
        | _, _, _ => 0)

theorem monomialCoproduct_nil (merge : Option (α → α → α)) (u v : List α) :
    monomialCoproduct merge [] u v = if u = [] ∧ v = [] then 1 else 0 := rfl

theorem monomialCoproduct_cons (merge : Option (α → α → α)) (c : α) (w u v : List α) :
    monomialCoproduct merge (c :: w) u v =
      (match u with
        | [] => 0
        | a :: u' => if c = a then monomialCoproduct merge w u' v else 0) +
      (match v with
        | [] => 0
        | b :: v' => if c = b then monomialCoproduct merge w u v' else 0) +
      (match merge, u, v with
        | some f, a :: u', b :: v' => if c = f a b then monomialCoproduct merge w u' v' else 0
        | _, _, _ => 0) := rfl

private theorem count_prepend_cons (a c : α) (w : List α) (ws : List (List α)) :
    (ws.map (a :: ·)).count (c :: w) = if c = a then ws.count w else 0 := by
  induction ws with
  | nil => simp
  | cons u ws ih =>
    by_cases h : c = a
    · subst c
      simp [ih, List.count_cons]
    · have h' : a ≠ c := Ne.symm h
      simp [ih, h, h']

omit [DecidableEq α] in
private theorem product_nil (merge : Option (α → α → α)) (u : List α) :
    products merge u [] = [u] := by cases u <;> rfl

/-- The coproduct of a monomial is dual to the list product, including
multiplicities. At merge none this is the primitive-letter shuffle
coproduct. At merge some mergeSize it is the one-color harmonic coproduct. -/
theorem monomialCoproduct_eq_count (merge : Option (α → α → α)) (w u v : List α) :
    monomialCoproduct merge w u v = (products merge u v).count w := by
  induction w generalizing u v with
  | nil =>
    by_cases hu : u = []
    · subst u
      cases v with
      | nil => rfl
      | cons b v => rfl
    · have h : ¬(u = [] ∧ v = []) := fun h => hu h.1
      have hcount : (products merge u v).count [] = 0 :=
        List.count_eq_zero.mpr (empty_not_mem_products merge u v hu)
      change (if u = [] ∧ v = [] then 1 else 0) = _
      exact (ite_eq_right h).trans hcount.symm
  | cons c w ih =>
    cases u with
    | nil =>
      cases v with
      | nil => cases merge <;> rfl
      | cons b v =>
        calc
          _ = if c = b then monomialCoproduct merge w [] v else 0 := by
            cases merge with
            | none =>
              change 0 + (if c = b then monomialCoproduct none w [] v else 0) + 0 = _
              rw [zero_add, add_zero]
            | some f =>
              change 0 + (if c = b then monomialCoproduct (some f) w [] v else 0) + 0 = _
              rw [zero_add, add_zero]
          _ = if c = b then ([v] : List (List α)).count w else 0 :=
            congrArg (fun n => if c = b then n else 0) (ih [] v)
          _ = _ := (count_prepend_cons b c w [v]).symm
    | cons a u =>
      cases v with
      | nil =>
        calc
          _ = if c = a then monomialCoproduct merge w u [] else 0 := by
            cases merge <;> change (if c = a then monomialCoproduct _ w u [] else 0) + 0 + 0 = _
            all_goals rw [add_zero, add_zero]
          _ = if c = a then ([u] : List (List α)).count w else 0 := by
            rw [ih u [], product_nil]
          _ = _ := by
            rw [product_nil]
            exact (count_prepend_cons a c w [u]).symm
      | cons b v =>
        rw [products_cons, List.count_append, List.count_append, count_prepend_cons,
          count_prepend_cons]
        cases merge with
        | none =>
          change (if c = a then monomialCoproduct none w u (b :: v) else 0) +
            (if c = b then monomialCoproduct none w (a :: u) v else 0) + 0 = _
          simp only [mergedTerms, List.count_nil, add_zero]
          rw [ih u (b :: v), ih (a :: u) v]
        | some f =>
          change (if c = a then monomialCoproduct (some f) w u (b :: v) else 0) +
            (if c = b then monomialCoproduct (some f) w (a :: u) v else 0) +
            (if c = f a b then monomialCoproduct (some f) w u v else 0) = _
          simp only [mergedTerms, count_prepend_cons]
          rw [ih u (b :: v), ih (a :: u) v, ih u v]

/-- Coefficients of the linear extension of the coproduct, computed in the
dual basis by summing the values of the interleavings. -/
def dualCoproduct (merge : Option (α → α → α)) (f : List α → ℤ) (u v : List α) : ℤ :=
  ((products merge u v).map f).sum

/-- On each input monomial, the dual-basis definition agrees with the
letter-by-letter tensor expansion. -/
theorem dualCoproduct_monomial (merge : Option (α → α → α)) (w u v : List α) :
    dualCoproduct merge (fun z => if z = w then 1 else 0) u v =
      (monomialCoproduct merge w u v : ℤ) := by
  rw [monomialCoproduct_eq_count]
  unfold dualCoproduct
  generalize products merge u v = ws
  induction ws with
  | nil => rfl
  | cons a ws ih => by_cases h : a = w <;> simp [h, ih, add_comm]

/-- The coefficient form of Δ f = f ⊗ 1 + 1 ⊗ f. -/
def PrimitiveCoproduct (merge : Option (α → α → α)) (f : List α → ℤ) : Prop :=
  ∀ u v, dualCoproduct merge f u v = (if v = [] then f u else 0) + (if u = [] then f v else 0)

omit [DecidableEq α] in
theorem primitiveCoproduct_iff (merge : Option (α → α → α)) (f : List α → ℤ) :
    PrimitiveCoproduct merge f ↔ f [] = 0 ∧
      ∀ u v, u ≠ [] → v ≠ [] → dualCoproduct merge f u v = 0 := by
  constructor
  · intro h
    have he := h [] []
    simp [dualCoproduct, products.eq_1] at he
    refine ⟨by linarith, ?_⟩
    intro u v hu hv
    simpa [hu, hv] using h u v
  · rintro ⟨hnil, h⟩ u v
    cases u with
    | nil => cases v <;> simp [dualCoproduct, products.eq_1, hnil]
    | cons a u =>
      cases v with
      | nil => simp [dualCoproduct, products_nil_right]
      | cons b v => simpa using h (a :: u) (b :: v) (by simp) (by simp)

end Coproduct

theorem separator_primitive_shuffle :
    PrimitiveCoproduct (none : Option (Bool → Bool → Bool)) coefficient := by
  apply (primitiveCoproduct_iff _ _).mpr
  exact ⟨rfl, sum_shuffle⟩

/-- The harmonic projection of the binary Ihara separator has primitive
uncorrected coproduct. The pairing uses block weights in predecessor
notation, so the merge of indices i,j has predecessor i+j+1. -/
theorem separator_primitive_harmonic :
    PrimitiveCoproduct (some mergeSize) (coefficient ∘ encodeBinary) := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  simpa only [dualCoproduct, coefficientSum, List.map_map] using sum_stuffle u v hu hv

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- The coefficient responsible for Racinet's weight-eight correction vanishes. -/
theorem separator_correction_zero : coefficient (encodeBinary [7]) = 0 := by
  decide +kernel

end Zlobin2
