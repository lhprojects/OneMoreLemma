import Mathlib.Algebra.BigOperators.Ring.List
import OML.EulerFibonacci.ShuffleDeletion

/-! # The complete deletion shuffle identity -/

namespace EulerFibonacci

noncomputable section

open PolylogDepth.Ratios.Shuffle

private def sumOn {α R : Type*} [AddMonoid R] (l : List α) (f : α → R) : R := (l.map f).sum

private theorem sumOn_flatMap {α β R : Type*} [AddMonoid R]
    (l : List α) (f : α → List β) (g : β → R) :
    sumOn (l.flatMap f) g = sumOn l (fun x => sumOn (f x) g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumOn, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem sumOn_comm {α β R : Type*} [AddCommMonoid R]
    (l : List α) (r : List β) (f : α → β → R) :
    sumOn l (fun a => sumOn r (f a)) = sumOn r (fun b => sumOn l (f · b)) := by
  induction l with
  | nil => simp [sumOn]
  | cons a l ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.sum_map_add, ih]

private def wordFunctional (f : MovingWord → ZMod 2) :
    WordAlgebra MovingLetter →ₗ[ZMod 2] ZMod 2 :=
  (MonoidAlgebra.basis (FreeMonoid MovingLetter) (ZMod 2)).constr (ZMod 2)
    (fun m => f (FreeMonoid.toList m))

private theorem wordFunctional_eval (f : MovingWord → ZMod 2) (l : List MovingWord) :
    wordFunctional f (wordPolynomial l) = sumOn l f := by
  induction l with
  | nil => simp [sumOn]
  | cons u l ih =>
    change wordFunctional f (wordMonomial u + wordPolynomial l) = f u + sumOn l f
    rw [map_add, ih]
    change wordFunctional f (MonoidAlgebra.basis _ _ (FreeMonoid.ofList u)) + _ = _
    rw [wordFunctional, Module.Basis.constr_basis]
    rfl

private theorem sumOn_eq_modTwo_of_count_eq {l r : List MovingWord}
    (h : ∀ u, (l.count u : ZMod 2) = (r.count u : ZMod 2)) (f : MovingWord → ZMod 2) :
    sumOn l f = sumOn r f := by
  have he : wordPolynomial l = wordPolynomial r := by
    ext m
    let u : MovingWord := FreeMonoid.toList m
    change (wordPolynomial l).coeff (FreeMonoid.ofList u) =
      (wordPolynomial r).coeff (FreeMonoid.ofList u)
    exact (wordPolynomial_coeff l u).trans ((h u).trans (wordPolynomial_coeff r u).symm)
  rw [← wordFunctional_eval, ← wordFunctional_eval, he]

private def deletionCoeff (cs : List DeletionPoint) (w : MovingWord) : ZMod 2 :=
  completeDeletions cs w

private theorem deletionCoeff_cons (c : DeletionPoint) (cs : List DeletionPoint) (w : MovingWord) :
    deletionCoeff (c :: cs) w = sumOn (squaredDeletions c w) (deletionCoeff cs) := by
  simp [deletionCoeff, sumOn, completeDeletions, Nat.cast_list_sum, List.map_map, Function.comp_def]
  rfl

/-- Complete deletion is a shuffle homomorphism in coefficient form. The
complementary subwords of the output string account for its shuffle
multiplicities, and coefficients on both sides are taken modulo two. -/
theorem completeDeletion_shuffle_coeff (cs : List DeletionPoint) (u v : MovingWord) :
    ((shuffles u v).map (fun w => (completeDeletions cs w : ZMod 2))).sum =
      ((complementarySubwords cs).map fun (p, q) =>
        (completeDeletions p u : ZMod 2) * (completeDeletions q v : ZMod 2)).sum := by
  change sumOn (shuffles u v) (deletionCoeff cs) =
    sumOn (complementarySubwords cs) (fun (p, q) => deletionCoeff p u * deletionCoeff q v)
  induction cs generalizing u v with
  | nil =>
    cases u <;> cases v <;>
      simp [deletionCoeff, sumOn, complementarySubwords, shuffles, completeDeletions, List.map_map,
        Function.comp_def]
  | cons c cs ih =>
    simp only [complementarySubwords, sumOn, List.map_append, List.sum_append, List.map_map,
      Function.comp_def] at ⊢
    change sumOn (shuffles u v) (deletionCoeff (c :: cs)) =
      sumOn (complementarySubwords cs) (fun (p, q) => deletionCoeff (c :: p) u * deletionCoeff q v) +
      sumOn (complementarySubwords cs) (fun (p, q) => deletionCoeff p u * deletionCoeff (c :: q) v)
    have hleft : sumOn (shuffles u v) (deletionCoeff (c :: cs)) =
        sumOn ((shuffles u v).flatMap (squaredDeletions c)) (deletionCoeff cs) := by
      rw [sumOn_flatMap]
      unfold sumOn
      congr 1
      apply List.map_congr_left
      intro q _
      exact deletionCoeff_cons c cs q
    rw [hleft]
    simp_rw [deletionCoeff_cons]
    have hc (w : MovingWord) :
        (((shuffles u v).flatMap (squaredDeletions c)).count w : ZMod 2) =
          ((((squaredDeletions c u).flatMap (shuffles · v)) ++
            ((squaredDeletions c v).flatMap (shuffles u ·))).count w : ZMod 2) := by
      rw [List.count_append]
      exact shuffle_singleDeletion_coeff c u v w
    rw [sumOn_eq_modTwo_of_count_eq hc, sumOn, List.map_append, List.sum_append]
    change sumOn ((squaredDeletions c u).flatMap (shuffles · v)) (deletionCoeff cs) +
      sumOn ((squaredDeletions c v).flatMap (shuffles u ·)) (deletionCoeff cs) = _
    rw [sumOn_flatMap, sumOn_flatMap]
    simp_rw [ih]
    rw [sumOn_comm (squaredDeletions c u), sumOn_comm (squaredDeletions c v)]
    congr 1
    · unfold sumOn
      congr 1
      apply List.map_congr_left
      rintro ⟨p, q⟩ _
      exact List.sum_map_mul_right (squaredDeletions c u) (deletionCoeff p) (deletionCoeff q v)
    · unfold sumOn
      congr 1
      apply List.map_congr_left
      rintro ⟨p, q⟩ _
      exact List.sum_map_mul_left (squaredDeletions c v) (deletionCoeff q) (deletionCoeff p u)

end

end EulerFibonacci
