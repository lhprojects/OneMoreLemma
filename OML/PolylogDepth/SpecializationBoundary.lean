module

public import OML.PolylogDepth.Specialization
public import Mathlib.Tactic.DeriveFintype

/-!
# Boundary edges and the open condition on generalized polylogarithms

[Rudenko, §4.1 and (4.1)](https://arxiv.org/pdf/2012.05599v2#page=36)
orders vertices around the polygon. A diagonal separates any two faces
of a dissection. We only need this pairwise property, so the argument
also applies to a selection of faces that does not cover the polygon.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Specialization

open Finset
open scoped Classical

/-- Four vertices in their polygon order. Alternation is unnecessary for
the nonvanishing proof. The parity of the first vertex sets the orientation. -/
structure Quad (m : ℕ) where
  a : Fin m
  b : Fin m
  c : Fin m
  d : Fin m
  ab : a < b
  bc : b < c
  cd : c < d
  deriving Fintype

namespace Quad

variable {m : ℕ} {K : Type*} [Field K]

def contains (q : Quad m) (x : Fin m) : Prop :=
  x = q.a ∨ x = q.b ∨ x = q.c ∨ x = q.d

/-- The diagonal from i to j puts q in the closed interval [i,j]
and r on the complementary closed arc. Its ends may be shared. -/
def cut (q r : Quad m) : Prop :=
  ∃ i j : Fin m, i ≤ q.a ∧ q.d ≤ j ∧ ∀ x, r.contains x → x ≤ i ∨ j ≤ x

def separated (q r : Quad m) : Prop := cut q r ∨ cut r q

private theorem cut_first {q r : Quad m} (h : cut q r) (ha : q.a = r.a)
    (hb : q.b = r.b) : False := by
  obtain ⟨i, j, hi, hj, hr⟩ := h
  have := hr r.b (.inr (.inl rfl))
  have := q.ab
  have := q.bc
  have := q.cd
  omega

private theorem contains_pair {q r : Quad m} (ha : r.contains q.a)
    (hb : r.contains q.b) (h : q.a.val + q.b.val ≤ r.a.val + r.b.val) :
    q.a = r.a ∧ q.b = r.b := by
  have := q.ab
  have := r.ab
  have := r.bc
  have := r.cd
  unfold contains at ha hb
  omega

/-- Minimizing the sum of the first two indices exposes an edge.
A second face containing both endpoints would have to start with
the same edge, contradicting separation by a diagonal. -/
theorem boundary (S : Finset (Quad m)) (hne : S.Nonempty)
    (hs : Set.Pairwise (↑S : Set (Quad m)) separated) :
    ∃ q ∈ S, ∀ r ∈ S, r ≠ q → ¬(r.contains q.a ∧ r.contains q.b) := by
  obtain ⟨q, hq, hmin⟩ := exists_min_image S (fun q => q.a.val + q.b.val) hne
  refine ⟨q, hq, ?_⟩
  rintro r hr hne ⟨ha, hb⟩
  obtain ⟨ha', hb'⟩ := contains_pair ha hb (hmin r hr)
  rcases hs hq hr hne.symm with h | h
  · exact cut_first h ha' hb'
  · exact cut_first h ha'.symm hb'.symm

section CrossRatio

variable {R : Type*} [CommRing R]

def left (q : Quad m) (v : Fin m → R) : R :=
  (v q.a - v q.b) * (v q.c - v q.d)

def right (q : Quad m) (v : Fin m → R) : R :=
  (v q.a - v q.d) * (v q.c - v q.b)

def num (q : Quad m) (v : Fin m → R) : R :=
  if q.a.val % 2 = 0 then q.left v else q.right v

def den (q : Quad m) (v : Fin m → R) : R :=
  if q.a.val % 2 = 0 then q.right v else q.left v

end CrossRatio

def cr (q : Quad m) (v : Fin m → K) : K := q.num v / q.den v

section Collapse
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Identifying the boundary edge's endpoints in the free coordinates. -/
def collapse (q : Quad m) (v : Fin m → R) (i : Fin m) : R :=
  if i = q.b then v q.a else v i

private theorem collapse_self (q : Quad m) {v : Fin m → R} (hv : Function.Injective v) :
    q.left (q.collapse v) = 0 ∧ q.right (q.collapse v) ≠ 0 := by
  have := q.ab
  have := q.bc
  have := q.cd
  simp only [left, right, collapse, ite_true, ite_eq_right q.ab.ne,
    ite_eq_right q.bc.ne', ite_eq_right (show q.d ≠ q.b by omega), sub_self, zero_mul,
    true_and]
  exact mul_ne_zero (sub_ne_zero.mpr (hv.ne (by omega))) (sub_ne_zero.mpr (hv.ne (by omega)))

private theorem collapse_other {q r : Quad m} {v : Fin m → R} (hv : Function.Injective v)
    (h : ¬(r.contains q.a ∧ r.contains q.b)) :
    r.num (q.collapse v) ≠ 0 ∧ r.den (q.collapse v) ≠ 0 := by
  have hh (i j : Fin m) (hi : r.contains i) (hj : r.contains j) (hn : i ≠ j) :
      q.collapse v i - q.collapse v j ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    unfold collapse
    split_ifs with h₁ h₂ h₂
    · exact fun _ => hn (h₁.trans h₂.symm)
    · exact fun he => h ⟨(hv he).symm ▸ hj, h₁ ▸ hi⟩
    · exact fun he => h ⟨hv he ▸ hi, h₂ ▸ hj⟩
    · exact hv.ne hn
  have ha : r.contains r.a := .inl rfl
  have hb : r.contains r.b := .inr (.inl rfl)
  have hc : r.contains r.c := .inr (.inr (.inl rfl))
  have hd : r.contains r.d := .inr (.inr (.inr rfl))
  have hl : r.left (q.collapse v) ≠ 0 :=
    mul_ne_zero (hh _ _ ha hb r.ab.ne) (hh _ _ hc hd r.cd.ne)
  have hr : r.right (q.collapse v) ≠ 0 :=
    mul_ne_zero (hh _ _ ha hd (r.ab.trans (r.bc.trans r.cd)).ne) (hh _ _ hc hb r.bc.ne')
  unfold num den
  split <;> exact ⟨by assumption, by assumption⟩

end Collapse

open MvPolynomial

/-- This difference tests whether a product of cross-ratios equals one. -/
def test (S : Finset (Quad m)) : MvPolynomial (Fin m) K :=
  (∏ q ∈ S, q.num X) - ∏ q ∈ S, q.den X

def denominators (S : Finset (Quad m)) : MvPolynomial (Fin m) K :=
  ∏ q ∈ S, q.den X

theorem denominators_ne (S : Finset (Quad m)) : denominators (K := K) S ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro q _
  unfold den right left
  split
  · exact mul_ne_zero (sub_ne_zero.mpr (X_injective.ne (q.ab.trans (q.bc.trans q.cd)).ne))
      (sub_ne_zero.mpr (X_injective.ne q.bc.ne'))
  · exact mul_ne_zero (sub_ne_zero.mpr (X_injective.ne q.ab.ne))
      (sub_ne_zero.mpr (X_injective.ne q.cd.ne))

variable {L : Type*} [Field L]

theorem eval_test {R : Type*} [CommRing R] (S : Finset (Quad m)) (f : K →+* R) (v : Fin m → R) :
    eval₂ f v (test S) = (∏ q ∈ S, q.num v) - ∏ q ∈ S, q.den v := by
  simp only [test, eval₂_sub, eval₂_prod, num, den, apply_ite (eval₂ f v), left, right,
    eval₂_mul, eval₂_X]

theorem eval_denominators (S : Finset (Quad m)) (f : K →+* L) (v : Fin m → L) :
    eval₂ f v (denominators S) = ∏ q ∈ S, q.den v := by
  simp only [denominators, eval₂_prod, den, apply_ite (eval₂ f v), left, right, eval₂_mul,
    eval₂_sub, eval₂_X]

/-- At the collapsed coordinates precisely one product vanishes. -/
theorem test_ne (S : Finset (Quad m)) (hne : S.Nonempty)
    (hs : Set.Pairwise (↑S : Set (Quad m)) separated) : test (K := K) S ≠ 0 := by
  obtain ⟨q, hq, hu⟩ := boundary S hne hs
  let v : Fin m → MvPolynomial (Fin m) K := X
  have hv : Function.Injective v := X_injective
  let w := q.collapse v
  obtain ⟨hl, hr⟩ := collapse_self q hv
  have hother (r) (hrs : r ∈ S) (hrq : r ≠ q) := collapse_other hv (hu r hrs hrq)
  intro h
  have he := eval_test S C w
  rw [h, eval₂_zero, eq_comm, sub_eq_zero] at he
  by_cases hp : q.a.val % 2 = 0
  · have hn : q.num w = 0 := by rw [num, ite_eq_left hp]; exact hl
    have hd : q.den w ≠ 0 := by rw [den, ite_eq_left hp]; exact hr
    rw [prod_eq_zero hq hn] at he
    exact (prod_ne_zero_iff.mpr fun r hr => by
      by_cases he : r = q
      · subst r; exact hd
      · exact (hother r hr he).2) he.symm
  · have hd : q.den w = 0 := by rw [den, ite_eq_right hp]; exact hl
    have hn : q.num w ≠ 0 := by rw [num, ite_eq_right hp]; exact hr
    symm at he
    rw [prod_eq_zero hq hd] at he
    exact (prod_ne_zero_iff.mpr fun r hr => by
      by_cases he : r = q
      · subst r; exact hn
      · exact (hother r hr he).1) he.symm

theorem product_ne_one (S : Finset (Quad m)) (f : K →+* L) (v : Fin m → L)
    (ht : eval₂ f v (test S) ≠ 0) (hd : eval₂ f v (denominators S) ≠ 0) :
    ∏ q ∈ S, q.cr v ≠ 1 := by
  rw [eval_test] at ht
  rw [eval_denominators] at hd
  simp only [cr, prod_div_distrib]
  exact fun h => ht (sub_eq_zero.mpr ((div_eq_one_iff_eq hd).mp h))

/-- Cross-ratios of a nonempty selection have product different from
one in the rational function field in the independent vertex coordinates. -/
theorem free_product_ne_one (K : Type*) [Field K] (S : Finset (Quad m)) (hne : S.Nonempty)
    (hs : Set.Pairwise (↑S : Set (Quad m)) separated) :
    let A := MvPolynomial (Fin m) K
    let ι := algebraMap A (FractionRing A)
    ∏ q ∈ S, q.cr (ι ∘ X) ≠ 1 := by
  intro A ι
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  apply product_ne_one S (ι.comp C)
  · rw [← eval₂_comp_left, eval₂_eta]
    exact (map_ne_zero_iff ι hi).mpr (test_ne S hne hs)
  · rw [← eval₂_comp_left, eval₂_eta]
    exact (map_ne_zero_iff ι hi).mpr (denominators_ne S)

/-- The nonempty selections of faces whose interiors are separated. -/
def selections (m : ℕ) : Finset (Finset (Quad m)) :=
  univ.filter fun S => S.Nonempty ∧ Set.Pairwise (↑S : Set (Quad m)) separated

/-- All denominator and nonidentity conditions for the fixed polygon. -/
def conditions (m : ℕ) (K : Type*) [Field K] : Finset (MvPolynomial (Fin m) K) :=
  (selections m).image test ∪ (selections m).image denominators

theorem conditions_ne (P : MvPolynomial (Fin m) K)
    (hP : P ∈ conditions m K) : P ≠ 0 := by
  rcases mem_union.mp hP with ht | hd
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp ht
    obtain ⟨hne, hs⟩ := (mem_filter.mp hS).2
    exact test_ne S hne hs
  · obtain ⟨S, _, rfl⟩ := mem_image.mp hd
    exact denominators_ne S

variable {n : ℕ}

/-- The block data retained from the quasi-shuffles and mergers in
[Rudenko, (4.3) and Definition 4.5](https://arxiv.org/pdf/2012.05599v2#page=37).
Each selected face occurs in just one block. -/
def Blocks (v : Fin m → L) (B : Finset (Fin n)) (a : Fin n → L) : Prop :=
  ∃ D : Fin n → Finset (Quad m), (∀ i ∈ B, (D i).Nonempty) ∧
    Set.PairwiseDisjoint (↑B : Set (Fin n)) D ∧
    Set.Pairwise (↑(B.biUnion D) : Set (Quad m)) separated ∧
    ∀ i ∈ B, a i = ∏ q ∈ D i, q.cr v

/-- A nonempty consecutive run takes the product over the union of
its blocks, so a single open condition works for every possible run. -/
theorem Blocks.consecutive {v : Fin m → L} {B : Finset (Fin n)} {a : Fin n → L}
    (h : Blocks v B a) (f : K →+* L)
    (hv : ∀ P ∈ conditions m K, eval₂ f v P ≠ 0) : Consecutive B a := by
  obtain ⟨D, hn, hd, hs, ha⟩ := h
  intro i hi j hij
  let T := B.filter fun k => k.val < j.val ∧ ¬k < i
  have ht : T ⊆ B := filter_subset _ _
  have hiT : i ∈ T := mem_filter.mpr ⟨hi, hij, lt_irrefl i⟩
  let S := T.biUnion D
  have hS : S ∈ selections m := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, hs.mono ?_⟩
    · obtain ⟨q, hq⟩ := hn i hi
      exact ⟨q, mem_biUnion.mpr ⟨i, hiT, hq⟩⟩
    · intro q hq
      obtain ⟨k, hk, hq⟩ := mem_biUnion.mp hq
      exact mem_biUnion.mpr ⟨k, ht hk, hq⟩
  have he : ∏ k ∈ T, a k = ∏ q ∈ S, q.cr v := by
    rw [show S = T.biUnion D from rfl, prod_biUnion (fun x hx y hy => hd (ht hx) (ht hy))]
    exact prod_congr rfl fun k hk => ha k (ht hk)
  change ∏ k ∈ T, a k ≠ 1
  rw [he]
  exact product_ne_one S f v (hv _ (mem_union_left _ (mem_image_of_mem test hS)))
    (hv _ (mem_union_right _ (mem_image_of_mem denominators hS)))

end Quad
end PolylogDepth.Specialization
