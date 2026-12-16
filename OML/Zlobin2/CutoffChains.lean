import OML.Zlobin2.OuterCutoff

namespace Zlobin2

open Filter
open scoped BigOperators

/-- The strict positive index chains of depth `d` with first entry at most `N`. -/
def chainsThrough : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, N => (List.range N).flatMap fun j => (chainsThrough d j).map ((j + 1) :: ·)

theorem mem_chainsThrough_iff (d N : ℕ) (ns : List ℕ) :
    ns ∈ chainsThrough d N ↔ ns.length = d ∧ ns.Pairwise (· > ·) ∧
      ∀ n ∈ ns, 0 < n ∧ n ≤ N := by
  induction d generalizing N ns with
  | zero => cases ns <;> simp [chainsThrough]
  | succ d ih =>
    cases ns with
    | nil => simp [chainsThrough, List.mem_flatMap, List.mem_map]
    | cons n ns =>
      constructor
      · intro h
        obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp h
        obtain ⟨v, hv, he⟩ := List.mem_map.mp hj'
        injection he with hjn hvn
        subst n
        subst ns
        obtain ⟨hlen, hp, hn⟩ := (ih j v).mp hv
        have hj := List.mem_range.mp hj
        refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
        · intro k hk
          have := (hn k hk).2
          omega
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · have := hn k hk
            omega
      · rintro ⟨hlen, hp, hb⟩
        have hhead := hb n (by simp)
        obtain ⟨hj, hp'⟩ := List.pairwise_cons.mp hp
        apply List.mem_flatMap.mpr
        refine ⟨n - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨ns, ?_, ?_⟩⟩
        · apply (ih (n - 1) ns).mpr
          refine ⟨by simpa using hlen, hp', ?_⟩
          intro k hk
          have hlt := hj k hk
          have hk' := hb k (by simp [hk])
          omega
        · congr 1
          omega

theorem chainsThrough_nodup (d N : ℕ) : (chainsThrough d N).Nodup := by
  induction d generalizing N with
  | zero => simp [chainsThrough]
  | succ d ih =>
    rw [chainsThrough, List.nodup_flatMap]
    refine ⟨fun j _ => (ih j).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply List.nodup_range.imp
    intro j k hne
    apply List.disjoint_left.mpr
    intro w hj hk
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hj
    obtain ⟨v, _, h⟩ := List.mem_map.mp hk
    exact hne (by have := (List.cons.inj h).1; omega)

/-- Product of the signed factors for a fixed choice of the summation indices. -/
noncomputable def chainSummand (u : List Block) (ns : List ℕ) : ℝ :=
  (u.zipWith indexFactor ns).prod

private theorem chain_sum_prefix (b : Block) (j : ℕ) (u : List Block) (xs : List (List ℕ)) :
    ((xs.map ((j + 1) :: ·)).map (chainSummand (b :: u))).sum =
      indexFactor b (j + 1) * (xs.map (chainSummand u)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rfl

private theorem sum_flatMap_chain (b : Block) (u : List Block) (js : List ℕ) :
    ((js.flatMap fun j => (chainsThrough u.length j).map ((j + 1) :: ·)).map
      (chainSummand (b :: u))).sum =
      (js.map fun j => indexFactor b (j + 1) *
        ((chainsThrough u.length j).map (chainSummand u)).sum).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih, chain_sum_prefix]

private theorem sum_range_list (N : ℕ) (f : ℕ → ℝ) :
    ((List.range N).map f).sum = ∑ n ∈ Finset.range N, f n := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The recursive cutoff equals the signed series summed over its finite index
chains. The membership and no-duplicates lemmas verify the domain exactly. -/
theorem outerCutoff_eq_chainSum (u : List Block) (N : ℕ) :
    outerCutoff N u = ((chainsThrough u.length N).map (chainSummand u)).sum := by
  induction u generalizing N with
  | nil => simp [chainsThrough, chainSummand]
  | cons b u ih =>
    rw [outerCutoff_cons, List.length_cons, chainsThrough, sum_flatMap_chain, sum_range_list]
    simp_rw [← ih]

private theorem norm_chainSummand (u : List Block) (ns : List ℕ) :
    ‖chainSummand u ns‖ = chainSummand (u.map fun b => (b.1, false)) ns := by
  induction u generalizing ns with
  | nil => simp [chainSummand]
  | cons b u ih =>
    cases ns with
    | nil => simp [chainSummand]
    | cons n ns =>
      change ‖indexFactor b n * chainSummand u ns‖ =
        indexFactor (b.1, false) n * chainSummand (u.map fun b => (b.1, false)) ns
      rw [norm_mul, ih, norm_indexFactor]
      simp [indexFactor, signValue]

/-- The finite sums of absolute values equal the cutoff sums with positive
signs. In particular these sums converge whenever the first exponent is at
least two. -/
theorem tendsto_absolute_chainSum (b : Block) (u : List Block) (hb : 0 < b.1) :
    Tendsto (fun N => ((chainsThrough (b :: u).length N).map fun ns => ‖chainSummand (b :: u) ns‖).sum)
      atTop (nhds (outerCutoffValue ((b :: u).map fun c => (c.1, false)))) := by
  let v := (b :: u).map (fun c => (c.1, false))
  have hv : AdmissibleBlocks v := by simp [v, AdmissibleBlocks, hb.ne']
  have h := tendsto_outerCutoffValue v (.inr hv)
  simp_rw [norm_chainSummand]
  simpa only [outerCutoff_eq_chainSum, v, List.length_map] using h

end Zlobin2
