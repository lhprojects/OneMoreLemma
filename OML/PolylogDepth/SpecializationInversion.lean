module

public import OML.PolylogDepth.SpecializationPaths
public import OML.PolylogDepth.AbsoluteComposition

/-!
# Composition and inversion of the regularized path series

Associativity follows by removing the first letter in the cut formula.
The shuffle identity proves the signed reversal rule for the inverse.
In the alternating sum, the first letter of an interleaving determines
which adjacent pair of cuts cancels, including with repeated letters.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Action Absolute Finset
open scoped Classical

theorem concat_nil (f g : Series) : concat f g [] = f [] * g [] := by
  simp [concat]

theorem concat_cons (f g : Series) (a : Option Pole) (w : Word) :
    concat f g (a :: w) =
      f [] * g (a :: w) + concat (fun u => f (a :: u)) g w := by
  rw [← cuts_concat, Angular.cuts, cuts_concat]

theorem concat_assoc (f g h : Series) : concat (concat f g) h = concat f (concat g h) := by
  funext w
  induction w generalizing f with
  | nil => simp only [concat_nil, mul_assoc]
  | cons a w ih =>
    let F : Series := fun u => f (a :: u)
    let G : Series := fun u => g (a :: u)
    have he : concat (fun u => concat f g (a :: u)) h w =
        f [] * concat G h w + concat (concat F g) h w := by
      simp only [concat, F, G, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change concat f g (a :: w.take i) * h (w.drop i) =
        f [] * (g (a :: w.take i) * h (w.drop i)) + concat F g (w.take i) * h (w.drop i)
      rw [concat_cons, add_mul, mul_assoc]
    rw [concat_cons, concat_nil, he, ih F, concat_cons, concat_cons g h, mul_add, mul_assoc,
      add_assoc]

private def leftFirst (f : Series) : Word → Word → ℂ
  | [], _ => 0
  | a :: u, v => ((shuffles u v).map fun w => f (a :: w)).sum

private def rightFirst (f : Series) : Word → Word → ℂ
  | _, [] => 0
  | u, a :: v => ((shuffles u v).map fun w => f (a :: w)).sum

private theorem split_first (f : Series) (u v : Word) (h : u ≠ [] ∨ v ≠ []) :
    ((shuffles u v).map f).sum = leftFirst f u v + rightFirst f u v := by
  cases u with
  | nil =>
    cases v with
    | nil => simp at h
    | cons a v => simp [shuffles, leftFirst, rightFirst]
  | cons a u =>
    cases v with
    | nil =>
      cases u <;> simp [shuffles, leftFirst, rightFirst]
    | cons b v => simp [shuffles, leftFirst, rightFirst, Function.comp_def]

private def boundary (f : Series) (w : Word) (i : ℕ) :=
  (-1 : ℂ)^i * leftFirst f (w.take i).reverse (w.drop i)

private theorem adjacent (f : Series) (w : Word) {i : ℕ} (hi : i < w.length) :
    (-1 : ℂ)^i * rightFirst f (w.take i).reverse (w.drop i) = -boundary f w (i+1) := by
  rw [boundary, List.take_succ_eq_append_getElem hi, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.drop_eq_getElem_cons hi, rightFirst, leftFirst, pow_succ]
  ring

private theorem reversal_term {f : Series} (hf : GroupLike f) (w : Word) {i : ℕ}
    (hi : i < w.length) :
    reversal f (w.take i) * f (w.drop i) = boundary f w i - boundary f w (i+1) := by
  have hn : w.drop i ≠ [] := fun h => hi.not_ge (List.drop_eq_nil_iff.mp h)
  rw [reversal, List.length_take, min_eq_left hi.le, mul_assoc, ← hf.2,
    split_first _ _ _ (Or.inr hn), mul_add, adjacent _ _ hi, sub_eq_add_neg]
  rfl

theorem reversal_inverse {f : Series} (hf : GroupLike f) :
    concat (reversal f) f = basis [] := by
  funext w
  by_cases hw : w = []
  · subst w
    simp [reversal, concat_nil, hf.1, basis]
  have hend : reversal f (w.take w.length) * f (w.drop w.length) = boundary f w w.length := by
    have hu : w.reverse ≠ [] := by simpa using hw
    rw [boundary, List.take_length, List.drop_length, reversal, mul_assoc, ← hf.2,
      split_first _ _ _ (Or.inl hu), rightFirst, add_zero]
  rw [concat, sum_range_succ, hend, sum_congr rfl
    (fun i hi => reversal_term hf w (mem_range.mp hi)), sum_range_sub', sub_add_cancel]
  simp [basis, hw, boundary, leftFirst]

/-- The signed reversal is also a right inverse. -/
theorem reversal_right_inverse {u : Series} (hu : GroupLike u) :
    concat u (reversal u) = basis [] := by
  have cancel (f g : Series) (h : concat f u = concat g u) :
      f = g := by
    funext w
    induction w generalizing f g with
    | nil => simpa [concat_nil, hu.1] using congrFun h []
    | cons a w ih =>
      have he : f [] = g [] := by simpa [concat_nil, hu.1] using congrFun h []
      apply ih (fun v => f (a :: v)) (fun v => g (a :: v))
      funext v
      exact add_left_cancel (by simpa only [concat_cons, he] using congrFun h (a :: v) :
        g [] * u (a :: v) + _ = _)
  apply cancel
  rw [concat_assoc, reversal_inverse hu, concat_unit, unit_concat]

/-- Every transport used to conjugate a small loop has the required
inverse on the full alphabet, with forbidden words extended by zero. -/
theorem coefficient_inverse (p : PathData) :
    concat (reversal (coefficient p)) (coefficient p) = basis [] :=
  reversal_inverse (group_like p)

theorem coefficient_transport (p : PathData) : Transport (coefficient p) := by
  refine ⟨p, ?_⟩
  intro w hw
  have hp : p.allows w := by_contra fun h => hw (coefficient_zero h)
  exact ⟨hp, has_coefficient hp⟩

end PolylogDepth.Specialization
