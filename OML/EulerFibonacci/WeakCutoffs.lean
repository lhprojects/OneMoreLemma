import OML.EulerFibonacci.Values

/-! # Cutoff identities for merging adjacent indices in the weak row -/

namespace EulerFibonacci

noncomputable section

open Finset Filter Topology

private def tailBound (weak : Bool) (k : ℕ) : ℕ := k + if weak then 1 else 0

private abbrev BoundedChain (weak : Bool) (d n : ℕ) :=
  {k : Fin d → Fin n // ∀ i j, i < j → (k j).val < tailBound weak (k i).val}

/-- Partition a finite chain by its first entry, retaining precisely its
strict or weak bound on the remaining entries. -/
private def chainHeadEquiv (weak : Bool) (d n : ℕ) :
    BoundedChain weak (d + 1) n ≃ Σ k : Fin n, BoundedChain weak d (tailBound weak k) where
  toFun k := ⟨k.1 0, ⟨fun i => ⟨k.1 i.succ, k.2 0 i.succ (by simp [Fin.lt_def])⟩,
    fun i j h => k.2 _ _ (Fin.succ_lt_succ_iff.mpr h)⟩⟩
  invFun v := ⟨Fin.cons v.1 (fun i => ⟨v.2.1 i, by
      have hh : (v.2.1 i).val < tailBound weak v.1.val := (v.2.1 i).isLt
      have hk : tailBound weak v.1.val ≤ n := by
        have h := v.1.isLt
        cases weak <;> simp [tailBound]
      exact hh.trans_le hk⟩), by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ h).elim
      | succ j => exact (v.2.1 j).isLt
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
      | succ j => exact v.2.2 i j (Fin.succ_lt_succ_iff.mp h)⟩
  left_inv k := Subtype.ext (funext fun i => by cases i using Fin.cases <;> rfl)
  right_inv v := by
    cases v
    rfl

private def chainPartial (weak : Bool) (n : ℕ) (s : List (ℕ+ × ℝ)) : ℝ :=
  ∑ k : BoundedChain weak s.length n,
    ∏ i : Fin s.length, s[i].2 ^ ((k.1 i).val + 1) / (((k.1 i).val + 1 : ℝ) ^ (s[i].1 : ℕ))

private theorem chainPartial_nil (weak : Bool) (n : ℕ) :
    chainPartial weak n [] = 1 := by
  let : Unique (BoundedChain weak 0 n) :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      uniq := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
  simp [chainPartial]

private theorem chainPartial_cons (weak : Bool) (a : ℕ+ × ℝ)
    (t : List (ℕ+ × ℝ)) (n : ℕ) :
    chainPartial weak n (a :: t) =
      ∑ k : Fin n, (a.2 ^ (k.val + 1) / ((k.val + 1 : ℝ) ^ (a.1 : ℕ))) *
        chainPartial weak (tailBound weak k) t := by
  unfold chainPartial
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  apply Fintype.sum_equiv (chainHeadEquiv weak t.length n)
  intro k
  exact Fin.prod_univ_succ (fun i : Fin (t.length + 1) =>
    (a :: t)[i].2 ^ ((k.1 i).val + 1) / (((k.1 i).val + 1 : ℝ) ^ ((a :: t)[i].1 : ℕ)))

private theorem strictPartialSum_eq_chain (z : ℝ) (s : List ℕ+) (n : ℕ) :
    strictPartialSum z s n = chainPartial false n (outerArgument z s) := by
  unfold strictPartialSum PolylogDepth.signedHarmonic chainPartial
  let d := (outerArgument z s).length
  let e : {k : Fin d → Fin n // StrictAnti k} ≃ BoundedChain false d n :=
    Equiv.subtypeEquivRight (by intro k; rfl)
  exact Fintype.sum_equiv e _ _ (fun k => rfl)

private theorem weakPartialSum_eq_chain (z : ℝ) (s : List ℕ+) (n : ℕ) :
    weakPartialSum z s n = chainPartial true n (outerArgument z s) := by
  unfold weakPartialSum chainPartial
  let d := (outerArgument z s).length
  let e : {k : Fin d → Fin n // Antitone k} ≃ BoundedChain true d n :=
    Equiv.subtypeEquivRight (by
      intro k
      constructor
      · intro h i j hij
        exact Nat.lt_succ_of_le (h hij.le)
      · intro h i j hij
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Nat.le_of_lt_succ (h i j hlt)
        · exact le_rfl)
  exact Fintype.sum_equiv e _ _ (fun k => rfl)

private theorem outerArgument_one (t : List ℕ+) :
    outerArgument 1 t = t.map (fun p => (p, 1)) := by
  cases t <;> simp [outerArgument]

private theorem strictPartialSum_cons (z : ℝ) (a : ℕ+) (t : List ℕ+) (n : ℕ) :
    strictPartialSum z (a :: t) n =
      ∑ k : Fin n, (z ^ (k.val + 1) / ((k.val + 1 : ℝ) ^ (a : ℕ))) *
        strictPartialSum 1 t k := by
  rw [strictPartialSum_eq_chain, outerArgument, chainPartial_cons]
  apply Finset.sum_congr rfl
  intro k _
  rw [strictPartialSum_eq_chain, outerArgument_one]
  rfl

private theorem weakPartialSum_cons (z : ℝ) (a : ℕ+) (t : List ℕ+) (n : ℕ) :
    weakPartialSum z (a :: t) n =
      ∑ k : Fin n, (z ^ (k.val + 1) / ((k.val + 1 : ℝ) ^ (a : ℕ))) *
        weakPartialSum 1 t (k.val + 1) := by
  rw [weakPartialSum_eq_chain, outerArgument, chainPartial_cons]
  apply Finset.sum_congr rfl
  intro k _
  rw [weakPartialSum_eq_chain, outerArgument_one]
  rfl

private theorem weakPartialSum_nil (z : ℝ) (n : ℕ) : weakPartialSum z [] n = 1 := by
  rw [weakPartialSum_eq_chain, outerArgument, chainPartial_nil]

private theorem strictPartialSum_nil (z : ℝ) (n : ℕ) : strictPartialSum z [] n = 1 := by
  rw [strictPartialSum_eq_chain, outerArgument, chainPartial_nil]

private theorem weakPartialSum_succ (b : ℕ+) (t : List ℕ+) (n : ℕ) :
    weakPartialSum 1 (b :: t) (n + 1) =
      weakPartialSum 1 (b :: t) n +
        (1 / ((n + 1 : ℝ) ^ (b : ℕ))) * weakPartialSum 1 t (n + 1) := by
  rw [weakPartialSum_cons, Fin.sum_univ_castSucc, weakPartialSum_cons]
  simp

/-- List all comma-mergings in a nonempty composition. The accumulator
is the first part of the current list. -/
def coarsenFrom (a : ℕ+) : List ℕ+ → List (List ℕ+)
  | [] => [[a]]
  | b :: t => (coarsenFrom b t).map (a :: ·) ++ coarsenFrom (a + b) t

private theorem sum_list_map_sum {ι α : Type*} [Fintype ι] (l : List α) (f : α → ι → ℝ) :
    (l.map (fun x => ∑ i, f x i)).sum = ∑ i, (l.map (fun x => f x i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

/-- The weak sum is the sum of the strict sums over all coarsenings,
at each cutoff and for every real outer argument. -/
theorem weakPartialSum_eq_sum_coarsen (z : ℝ) (a : ℕ+) (t : List ℕ+) (n : ℕ) :
    weakPartialSum z (a :: t) n =
      ((coarsenFrom a t).map fun s => strictPartialSum z s n).sum := by
  induction t generalizing a z n with
  | nil => simp [weakPartialSum_cons, strictPartialSum_cons, weakPartialSum_nil,
      strictPartialSum_nil, coarsenFrom]
  | cons b t ih =>
    rw [coarsenFrom, List.map_append, List.sum_append, ← ih (a := a + b) (z := z) (n := n)]
    have hsplit :
        weakPartialSum z (a :: b :: t) n =
          (∑ k : Fin n, (z ^ (k.val + 1) / ((k.val + 1 : ℝ) ^ (a : ℕ))) *
            weakPartialSum 1 (b :: t) k) + weakPartialSum z ((a + b) :: t) n := by
      rw [weakPartialSum_cons, weakPartialSum_cons, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [weakPartialSum_succ, mul_add]
      congr 1
      simp only [PNat.add_coe, pow_add, div_eq_mul_inv, one_mul, mul_inv_rev]
      ring
    rw [hsplit]
    congr 1
    simp only [List.map_map, Function.comp_def, strictPartialSum_cons]
    rw [sum_list_map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih (a := b) (z := 1) (n := k), List.sum_map_mul_left]

end

end EulerFibonacci
