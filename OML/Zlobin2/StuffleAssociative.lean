import OML.Zlobin2.ShuffleAlgebra
import Mathlib.Data.Multiset.Bind

namespace Zlobin2

private def mergeProduct (merge : α → α → α) (u v : List α) : Multiset (List α) :=
  products (some merge) u v

private theorem mergeProduct_cons (merge : α → α → α) (a b : α) (u v : List α) :
    mergeProduct merge (a :: u) (b :: v) =
      (mergeProduct merge u (b :: v)).map (a :: ·) +
      (mergeProduct merge (a :: u) v).map (b :: ·) +
      (mergeProduct merge u v).map (merge a b :: ·) := by
  simp [mergeProduct, products_cons, mergedTerms, Multiset.coe_add]

@[simp] private theorem mergeProduct_nil_left (merge : α → α → α) (u : List α) :
    mergeProduct merge [] u = {u} := rfl

@[simp] private theorem mergeProduct_nil_right (merge : α → α → α) (u : List α) :
    mergeProduct merge u [] = {u} := by
  cases u <;> rfl

private theorem mergeProduct_comm (merge : α → α → α) (hc : ∀ a b, merge a b = merge b a)
    (u v : List α) : mergeProduct merge u v = mergeProduct merge v u :=
  Multiset.coe_eq_coe.mpr (products_perm_comm (some merge) (by simpa) u v)

private def mergeTriple (merge : α → α → α) (u v w : List α) : Multiset (List α) :=
  (mergeProduct merge u v).bind (mergeProduct merge · w)

@[simp] private theorem bind_singleton_id (s : Multiset α) :
    (s.bind fun x => ({x} : Multiset α)) = s := by
  have h := Multiset.bind_singleton (s := s) (id : α → α)
  simpa only [id, Multiset.map_id'] using h

private theorem mergeProduct_bind_cons (merge : α → α → α)
    (s : Multiset (List α)) (a b : α) (v : List α) :
    (s.map (a :: ·)).bind (mergeProduct merge · (b :: v)) =
      (s.bind (mergeProduct merge · (b :: v))).map (a :: ·) +
      ((s.map (a :: ·)).bind (mergeProduct merge · v)).map (b :: ·) +
      (s.bind (mergeProduct merge · v)).map (merge a b :: ·) := by
  simp only [Multiset.bind_map, Multiset.map_bind]
  simp only [mergeProduct_cons, Multiset.bind_add]

/-- In a product of three nonempty inputs the first output comes from one of
the seven nonempty subsets of heads, each contributing once. -/
private theorem mergeTriple_cons (merge : α → α → α)
    (a b c : α) (u v w : List α) :
    mergeTriple merge (a :: u) (b :: v) (c :: w) =
      (mergeTriple merge u (b :: v) (c :: w)).map (a :: ·) +
      (mergeTriple merge (a :: u) v (c :: w)).map (b :: ·) +
      (mergeTriple merge (a :: u) (b :: v) w).map (c :: ·) +
      (mergeTriple merge u v (c :: w)).map (merge a b :: ·) +
      (mergeTriple merge u (b :: v) w).map (merge a c :: ·) +
      (mergeTriple merge (a :: u) v w).map (merge b c :: ·) +
      (mergeTriple merge u v w).map (merge (merge a b) c :: ·) := by
  simp only [mergeTriple, mergeProduct_cons merge a b u v, Multiset.add_bind,
    mergeProduct_bind_cons, Multiset.map_add]
  ac_rfl

private theorem mergeTriple_reverse (merge : α → α → α)
    (hc : ∀ a b, merge a b = merge b a)
    (ha : ∀ a b c, merge (merge a b) c = merge a (merge b c))
    (u v w : List α) : mergeTriple merge u v w = mergeTriple merge w v u := by
  cases u with
  | nil => simp [mergeTriple, mergeProduct_comm merge hc v w]
  | cons a u =>
    cases v with
    | nil => simp [mergeTriple, mergeProduct_comm merge hc (a :: u) w]
    | cons b v =>
      cases w with
      | nil =>
        simp [mergeTriple, mergeProduct_comm merge hc (a :: u) (b :: v)]
      | cons c w =>
        rw [mergeTriple_cons, mergeTriple_cons merge c b a,
          mergeTriple_reverse merge hc ha u (b :: v) (c :: w),
          mergeTriple_reverse merge hc ha (a :: u) v (c :: w),
          mergeTriple_reverse merge hc ha (a :: u) (b :: v) w,
          mergeTriple_reverse merge hc ha u v (c :: w),
          mergeTriple_reverse merge hc ha u (b :: v) w,
          mergeTriple_reverse merge hc ha (a :: u) v w,
          mergeTriple_reverse merge hc ha u v w]
        have hmerged : merge (merge a b) c = merge (merge c b) a := by
          rw [hc (merge a b) c, ha c b a, hc a b]
        rw [hmerged, hc a b, hc a c, hc b c]
        ac_rfl
termination_by u.length + v.length + w.length

/-- Associativity with multiplicities for word products with a commutative,
associative merge. -/
theorem products_merge_perm_assoc (merge : α → α → α)
    (hc : ∀ a b, merge a b = merge b a)
    (ha : ∀ a b c, merge (merge a b) c = merge a (merge b c))
    (u v w : List α) :
    ((products (some merge) u v).flatMap (products (some merge) · w)).Perm
      ((products (some merge) v w).flatMap (products (some merge) u ·)) := by
  apply Multiset.coe_eq_coe.mp
  change ((products (some merge) u v).flatMap (products (some merge) · w) :
    Multiset (List α)) = _
  rw [← Multiset.coe_bind, ← Multiset.coe_bind]
  change mergeTriple merge u v w =
    (mergeProduct merge v w).bind (mergeProduct merge u ·)
  rw [mergeTriple_reverse merge hc ha u v w, mergeTriple, mergeProduct_comm merge hc w v]
  exact Multiset.bind_congr fun t _ => mergeProduct_comm merge hc t u

theorem mergeBlock_comm (a b : Block) : mergeBlock a b = mergeBlock b a := by
  simp [mergeBlock, mergeSize, Nat.add_comm, Bool.xor_comm]

theorem mergeBlock_assoc (a b c : Block) : mergeBlock (mergeBlock a b) c =
    mergeBlock a (mergeBlock b c) := by
  simp only [mergeBlock, mergeSize, Prod.mk.injEq, Bool.xor_assoc, and_true]
  omega

theorem stuffle_perm_assoc (u v w : List Block) :
    ((stuffle u v).flatMap (stuffle · w)).Perm ((stuffle v w).flatMap (stuffle u ·)) :=
  products_merge_perm_assoc mergeBlock mergeBlock_comm mergeBlock_assoc u v w

end Zlobin2
