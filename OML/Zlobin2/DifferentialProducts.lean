import OML.Zlobin2.Words
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Zlobin2

open Polynomial

theorem empty_not_mem_products (merge : Option (α → α → α)) (u v : List α) (h : u ≠ []) :
    [] ∉ products merge u v := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases v with
    | nil => simp [products_nil_right]
    | cons b v => cases merge <;> simp [products_cons, mergedTerms]

section PolynomialCharacter

variable {α K : Type*} [DecidableEq α] [CommRing K] [Algebra ℚ K]

/-- Divide by the factorial using the rational algebra structure. -/
noncomputable def factorialScale (K : Type*) [CommRing K] [Algebra ℚ K] (n : ℕ) : K :=
  algebraMap ℚ K (↑n.factorial)⁻¹

@[simp] theorem factorialScale_zero : factorialScale K 0 = 1 := by simp [factorialScale]

theorem factorialScale_succ (n : ℕ) :
    factorialScale K (n + 1) * (↑(n + 1) : K) = factorialScale K n := by
  rw [factorialScale, factorialScale, ← map_natCast (algebraMap ℚ K), ← map_mul]
  congr 1
  have hn : (↑n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (↑(n + 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast [Nat.factorial_succ]
  field_simp

/-- Apply the word value after deleting exactly `n` leading copies of the distinguished
letter. A deletion that encounters a different letter gives zero. -/
def deletedValue (b : α) (χ : List α → K) : ℕ → List α → K
  | 0, w => χ w
  | _ + 1, [] => 0
  | n + 1, a :: w => if a = b then deletedValue b χ n w else 0

omit [Algebra ℚ K] in
theorem deletedValue_eq_zero (b : α) (χ : List α → K) (n : ℕ) (w : List α)
    (h : w.length < n) : deletedValue b χ n w = 0 := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      have hw : w.length < n := by simpa using h
      simp [deletedValue, ih w hw]

/-- The finite exponential of leading-letter deletion. -/
noncomputable def polynomialExtension (b : α) (χ : List α → K) (w : List α) : K[X] :=
  ∑ n ∈ Finset.range (w.length + 1), monomial n (factorialScale K n * deletedValue b χ n w)

@[simp] theorem polynomialExtension_coeff (b : α) (χ : List α → K) (w : List α) (n : ℕ) :
    (polynomialExtension b χ w).coeff n = factorialScale K n * deletedValue b χ n w := by
  rw [polynomialExtension, finsetSum_coeff]
  by_cases h : n < w.length + 1
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h)]
    · simp
    · intro m hm hmn
      simp [coeff_monomial, hmn]
  · have hn : w.length < n := by omega
    rw [deletedValue_eq_zero b χ n w hn, mul_zero]
    apply Finset.sum_eq_zero
    intro m hm
    have hmn : m ≠ n := fun e => h (e ▸ Finset.mem_range.mp hm)
    simp [coeff_monomial, hmn]

@[simp] theorem polynomialExtension_eval_zero (b : α) (χ : List α → K) (w : List α) :
    (polynomialExtension b χ w).eval 0 = χ w := by
  rw [← coeff_zero_eq_eval_zero, polynomialExtension_coeff, factorialScale_zero, one_mul]
  rfl

theorem polynomialExtension_of_head_ne (b a : α) (χ : List α → K) (w : List α) (h : a ≠ b) :
    polynomialExtension b χ (a :: w) = C (χ (a :: w)) := by
  ext n
  cases n <;> simp [deletedValue, h]

@[simp] theorem polynomialExtension_nil (b : α) (χ : List α → K) :
    polynomialExtension b χ [] = C (χ []) := by
  ext n
  cases n <;> simp [deletedValue]

theorem polynomialExtension_parameter (b : α) (χ : List α → K)
    (hunit : χ [] = 1) (hb : χ [b] = 0) : polynomialExtension b χ [b] = X := by
  ext n
  cases n with
  | zero => simp [deletedValue, hb, coeff_X]
  | succ n => cases n <;> simp [deletedValue, hunit, factorialScale, coeff_X]

theorem polynomialExtension_derivative (b : α) (χ : List α → K) (a : α) (w : List α) :
    (polynomialExtension b χ (a :: w)).derivative =
      if a = b then polynomialExtension b χ w else 0 := by
  ext n
  rw [coeff_derivative, polynomialExtension_coeff, deletedValue]
  by_cases h : a = b
  · simp only [h, ite_true, polynomialExtension_coeff]
    rw [mul_right_comm, ← Nat.cast_succ, factorialScale_succ]
  · simp [h]

omit [Algebra ℚ K] in
private theorem derivative_sum (p : List K[X]) :
    p.sum.derivative = (p.map derivative).sum := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]

private theorem sum_delete_derivative (b : α) (χ : List α → K) (a : α) (ws : List (List α)) :
    ((ws.map fun w => polynomialExtension b χ (a :: w)).sum).derivative =
      if a = b then (ws.map (polynomialExtension b χ)).sum else 0 := by
  rw [derivative_sum, List.map_map]
  induction ws with
  | nil => by_cases h : a = b <;> simp [h]
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply,
      polynomialExtension_derivative, ih]
    by_cases h : a = b <;> simp [h]

omit [Algebra ℚ K] in
private theorem eq_of_derivative_eval_zero [IsAddTorsionFree K] (p q : K[X])
    (hd : p.derivative = q.derivative) (hc : p.eval 0 = q.eval 0) : p = q := by
  have h : (p - q).derivative = 0 := by rw [derivative_sub, hd, sub_self]
  have hz : (p - q).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, eval_sub, hc, sub_self]
  exact sub_eq_zero.mp (by rw [eq_C_of_derivative_eq_zero h, hz, map_zero])

/-- The leading-letter deletion rule and the constant term determine a multiplicative
polynomial extension for either recursive product. The merge branch cannot produce the
distinguished letter. -/
theorem polynomialExtension_product_on [IsAddTorsionFree K] (b : α) (χ : List α → K)
    (merge : Option (α → α → α)) (hm : ∀ f ∈ merge, ∀ a c, f a c ≠ b)
    (domain : List α → Prop) (tail : ∀ a w, domain (a :: w) → domain w)
    (hunit : χ [] = 1)
    (hmul : ∀ u v, domain u → domain v → ((products merge u v).map χ).sum = χ u * χ v)
    (u v : List α) (hu : domain u) (hv : domain v) :
    ((products merge u v).map (polynomialExtension b χ)).sum =
      polynomialExtension b χ u * polynomialExtension b χ v := by
  cases u with
  | nil => simp [products.eq_1, hunit]
  | cons a u =>
    cases v with
    | nil => simp [products_nil_right, hunit]
    | cons c v =>
      apply eq_of_derivative_eval_zero
      · have hl := polynomialExtension_product_on b χ merge hm domain tail hunit hmul
          u (c :: v) (tail a u hu) hv
        have hr := polynomialExtension_product_on b χ merge hm domain tail hunit hmul
          (a :: u) v hu (tail c v hv)
        rw [products_cons, List.map_append, List.map_append, List.sum_append, List.sum_append,
          derivative_add, derivative_add, derivative_mul]
        simp only [List.map_map, Function.comp_def, sum_delete_derivative,
          polynomialExtension_derivative, hl, hr]
        have hmerged : ((mergedTerms merge a c (products merge u v)).map
            (polynomialExtension b χ)).sum.derivative = 0 := by
          cases merge with
          | none => simp [mergedTerms]
          | some f =>
            simp only [mergedTerms, List.map_map, Function.comp_def, sum_delete_derivative]
            rw [ite_eq_right (hm f (by simp) a c)]
        rw [hmerged, add_zero]
        by_cases ha : a = b <;> by_cases hc : c = b <;> simp [ha, hc]
      · rw [eval_mul, polynomialExtension_eval_zero, polynomialExtension_eval_zero,
          ← hmul _ _ hu hv]
        simpa [List.map_map, Function.comp_def] using
          (List.sum_map_hom (products merge (a :: u) (c :: v))
            (polynomialExtension b χ) (evalRingHom (0 : K))).symm
termination_by u.length + v.length

theorem polynomialExtension_product [IsAddTorsionFree K] (b : α) (χ : List α → K)
    (merge : Option (α → α → α)) (hm : ∀ f ∈ merge, ∀ a c, f a c ≠ b)
    (hunit : χ [] = 1)
    (hmul : ∀ u v, ((products merge u v).map χ).sum = χ u * χ v)
    (u v : List α) :
    ((products merge u v).map (polynomialExtension b χ)).sum =
      polynomialExtension b χ u * polynomialExtension b χ v :=
  polynomialExtension_product_on b χ merge hm (fun _ => True) (by simp) hunit
    (fun u v _ _ => hmul u v) u v trivial trivial

end PolynomialCharacter

section Uniqueness

variable {α R : Type*} [DecidableEq α] [Ring R] [IsAddTorsionFree R]

/-- Number of consecutive distinguished letters at the beginning of a word. -/
def leadingCopies (b : α) : List α → ℕ
  | [] => 0
  | a :: w => if a = b then leadingCopies b w + 1 else 0

/-- Inserting a distinguished singleton gives the fully leading term with its
insertion multiplicity. Every different term has no more leading letters than the input. -/
theorem singleton_products_leading (b : α) (merge : Option (α → α → α))
    (hm : ∀ f ∈ merge, ∀ a c, f a c ≠ b) (w : List α) :
    ∃ rest, products merge [b] w = List.replicate (leadingCopies b w + 1) (b :: w) ++ rest ∧
      ∀ t ∈ rest, leadingCopies b t ≤ leadingCopies b w := by
  induction w with
  | nil =>
    exact ⟨[], by simp [products_nil_right, leadingCopies], by simp⟩
  | cons a w ih =>
    have merged (t) (ht : t ∈ mergedTerms merge b a (products merge [] w)) :
        leadingCopies b t = 0 := by
      cases merge with
      | none => simp [mergedTerms] at ht
      | some f =>
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
        simp [leadingCopies, hm f (by simp)]
    by_cases h : a = b
    · subst a
      obtain ⟨rest, hr, hrest⟩ := ih
      refine ⟨rest.map (b :: ·) ++ mergedTerms merge b b (products merge [] w), ?_, ?_⟩
      · simp [products_cons, products.eq_1, hr, leadingCopies, List.map_append,
          List.map_replicate, List.replicate_succ, List.append_assoc]
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
          simpa [leadingCopies] using Nat.succ_le_succ (hrest _ hv)
        · rw [merged t ht]; exact Nat.zero_le _
    · refine ⟨(products merge [b] w).map (a :: ·) ++
        mergedTerms merge b a (products merge [] w), ?_, ?_⟩
      · simp [products_cons, products.eq_1, leadingCopies, h]
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
          simp [leadingCopies, h]
        · rw [merged t ht]; exact Nat.zero_le _

/-- Uniqueness of the multiplicative extension on any word domain closed under
leading deletion and multiplication by the distinguished singleton. -/
theorem multiplicativeExtension_unique (b : α) (merge : Option (α → α → α))
    (hm : ∀ f ∈ merge, ∀ a c, f a c ≠ b) (dom : List α → Prop)
    (tail : ∀ w, dom (b :: w) → dom w)
    (closed : ∀ w, dom w → ∀ t ∈ products merge [b] w, dom t)
    (F G : List α → R)
    (prodF : ∀ w, dom w → ((products merge [b] w).map F).sum = F [b] * F w)
    (prodG : ∀ w, dom w → ((products merge [b] w).map G).sum = G [b] * G w)
    (unitEq : F [b] = G [b])
    (base : ∀ w, dom w → leadingCopies b w = 0 → F w = G w)
    (w : List α) (hw : dom w) : F w = G w := by
  suffices H : ∀ n (w : List α), leadingCopies b w < n → dom w → F w = G w by
    exact H _ w (Nat.lt_succ_self _) hw
  intro n
  induction n with
  | zero => intro w hn; omega
  | succ n ih =>
    intro w hbound hw
    by_cases hn : leadingCopies b w = 0
    · exact base w hw hn
    cases w with
    | nil => exact base [] hw rfl
    | cons a w =>
      have ha : a = b := by
        by_contra he
        simp [leadingCopies, he] at hn
      subst a
      have hb : leadingCopies b w < n := by
        simp [leadingCopies] at hbound
        omega
      have htail := tail w hw
      have he := (prodF w htail).trans
        ((congrArg₂ (· * ·) unitEq (ih w hb htail)).trans (prodG w htail).symm)
      obtain ⟨rest, hprod, hrest⟩ := singleton_products_leading b merge hm w
      have hrestEq : rest.map F = rest.map G := by
        apply List.map_congr_left
        intro t ht
        have hdom := closed w htail t (hprod ▸ List.mem_append_right _ ht)
        exact ih t ((hrest t ht).trans_lt hb) hdom
      rw [hprod, List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_replicate, List.map_replicate, List.sum_replicate, List.sum_replicate, hrestEq] at he
      exact (smul_right_inj (Nat.succ_ne_zero (leadingCopies b w))).mp (add_right_cancel he)

end Uniqueness

end Zlobin2
