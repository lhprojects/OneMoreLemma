import OML.Zlobin2.Words
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Zlobin2

/-- The ordered positive pairs in the depth-two sum. -/
abbrev OrderedPairs := {p : ℕ × ℕ // 0 < p.2 ∧ p.2 < p.1}

noncomputable def signValue (negative : Bool) : ℝ := if negative then -1 else 1

noncomputable def depthTwoSummand (a b : Block) (p : ℕ × ℕ) : ℝ :=
  (signValue a.2 ^ p.1 * signValue b.2 ^ p.2) /
    ((p.1 : ℝ) ^ (a.1 + 1) * (p.2 : ℝ) ^ (b.1 + 1))

noncomputable def summand62 (s t : Bool) (p : ℕ × ℕ) : ℝ :=
  (signValue s ^ p.1 * signValue t ^ p.2) / ((p.1 : ℝ) ^ 6 * (p.2 : ℝ) ^ 2)

noncomputable def value62 (s t : Bool) : ℝ :=
  ∑' p : OrderedPairs, summand62 s t p.val

/-- The nonempty positive chains are indexed by their lists of strictly decreasing entries. -/
private def indexChains (d : ℕ) :=
  {ns : List ℕ // ns.length = d ∧ ns.Pairwise (· > ·) ∧ ∀ n ∈ ns, 0 < n}

/-- The series for a signed block sequence, using ordered pairs at depth two. -/
noncomputable def blockValue (u : List Block) : ℝ :=
  match u with
  | [] => 1
  | [a, b] => ∑' p : OrderedPairs, depthTwoSummand a b p.val
  | _ => ∑' ns : indexChains u.length, (u.zipWith (fun b n =>
      signValue b.2 ^ n / (n : ℝ) ^ (b.1 + 1)) ns.val).prod

@[simp] theorem blockValue_62 (s t : Bool) : blockValue [(5, s), (1, t)] = value62 s t := rfl

theorem summable62 (s t : Bool) :
    Summable (fun p : OrderedPairs => ‖summand62 s t p.val‖) := by
  let majorant : ℕ × ℕ → ℝ := fun p => ((p.1 : ℝ) ^ 6)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹
  have ha := Real.summable_nat_pow_inv (p := 6) |>.mpr (by decide)
  have hb := Real.summable_nat_pow_inv (p := 2) |>.mpr (by decide)
  have hmaj : Summable majorant := by
    refine (summable_prod_of_nonneg (f := majorant) (fun p => by dsimp [majorant]; positivity)).mpr
      ⟨?_, ?_⟩
    · intro n
      change Summable (fun y : ℕ => ((n : ℝ) ^ 6)⁻¹ * ((y : ℝ) ^ 2)⁻¹)
      exact hb.mul_left (((n : ℝ) ^ 6)⁻¹)
    · change Summable (fun n : ℕ => ∑' y : ℕ, ((n : ℝ) ^ 6)⁻¹ * ((y : ℝ) ^ 2)⁻¹)
      simp_rw [tsum_mul_left]
      exact ha.mul_right (∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹)
  have hr := hmaj.comp_injective (i := fun p : OrderedPairs => p.val) Subtype.val_injective
  convert hr using 1
  funext p
  cases s <;> cases t <;>
    simp [summand62, majorant, signValue, div_eq_mul_inv, mul_comm]

private theorem summable_summand62 (s t : Bool) :
    Summable (fun p : OrderedPairs => summand62 s t p.val) :=
  (summable62 s t).of_norm_bounded (fun _ => le_rfl)

/-- The strict positive pairs with outer index at most `N`. -/
noncomputable def orderedPairsThrough (N : ℕ) : Finset OrderedPairs :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).preimage Subtype.val
    Subtype.val_injective.injOn

@[simp] theorem mem_orderedPairsThrough (N : ℕ) (p : OrderedPairs) :
    p ∈ orderedPairsThrough N ↔ p.val.1 ≤ N := by
  have hp := p.property.2
  simp only [orderedPairsThrough, Finset.mem_preimage, Finset.mem_product, Finset.mem_range]
  omega

/-- The absolutely convergent value agrees with the increasing outer cutoff
used to specify evaluation in the manuscript. -/
theorem tendsto_value62_outer_cutoff (s t : Bool) :
    Filter.Tendsto (fun N => ∑ p ∈ orderedPairsThrough N, summand62 s t p.val)
      Filter.atTop (nhds (value62 s t)) := by
  have hmono : Monotone orderedPairsThrough := by
    intro a b hab p hp
    exact (mem_orderedPairsThrough _ _).mpr ((mem_orderedPairsThrough _ _).mp hp |>.trans hab)
  have hcofinal := hmono.tendsto_atTop_finset fun p => ⟨p.val.1, by simp⟩
  have hsum : HasSum (fun p : OrderedPairs => summand62 s t p.val) (value62 s t) :=
    (summable_summand62 s t).hasSum
  exact hsum.comp hcofinal

private def evenPairs : Set OrderedPairs := {p | Even p.val.1 ∧ Even p.val.2}

private def doublePair : OrderedPairs ≃ evenPairs where
  toFun p := ⟨⟨(2 * p.val.1, 2 * p.val.2), by have := p.property; dsimp at *; omega⟩,
    ⟨by dsimp; exact ⟨p.val.1, by omega⟩, by dsimp; exact ⟨p.val.2, by omega⟩⟩⟩
  invFun p := ⟨(p.val.val.1 / 2, p.val.val.2 / 2), by
    rcases p.property with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have := p.val.property
    dsimp at *
    omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    rcases p.property with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> dsimp at * <;> omega

private theorem parity_filter (p : OrderedPairs) :
    summand62 false false p.val + summand62 false true p.val +
      summand62 true false p.val + summand62 true true p.val =
    evenPairs.indicator (fun p : OrderedPairs => 4 * summand62 false false p.val) p := by
  by_cases hm : Even p.val.1 <;> by_cases hn : Even p.val.2
  · rw [Set.indicator_of_mem (show p ∈ evenPairs from ⟨hm, hn⟩)]
    simp [summand62, signValue, hm.neg_one_pow, hn.neg_one_pow]; ring
  · rw [Set.indicator_of_notMem (show p ∉ evenPairs from fun h => hn h.2)]
    simp [summand62, signValue, hm.neg_one_pow, (Nat.not_even_iff_odd.mp hn).neg_one_pow]
    ring
  · rw [Set.indicator_of_notMem (show p ∉ evenPairs from fun h => hm h.1)]
    simp [summand62, signValue, (Nat.not_even_iff_odd.mp hm).neg_one_pow, hn.neg_one_pow]
    ring
  · rw [Set.indicator_of_notMem (show p ∉ evenPairs from fun h => hm h.1)]
    simp [summand62, signValue, (Nat.not_even_iff_odd.mp hm).neg_one_pow,
      (Nat.not_even_iff_odd.mp hn).neg_one_pow]
    ring

private theorem double_summand (p : OrderedPairs) :
    4 * summand62 false false (doublePair p).val.val =
      (1 / 64 : ℝ) * summand62 false false p.val := by
  have hp := p.property
  have h₁ : (p.val.1 : ℝ) ≠ 0 := by
    exact_mod_cast (show p.val.1 ≠ 0 by omega)
  have h₂ : (p.val.2 : ℝ) ≠ 0 := by
    exact_mod_cast (show p.val.2 ≠ 0 by omega)
  change 4 * summand62 false false (2 * p.val.1, 2 * p.val.2) = _
  simp [summand62, signValue, Nat.cast_mul]
  field_simp [h₁, h₂]; ring

theorem distribution_series :
    value62 false false - 64 * (value62 false false + value62 false true +
      value62 true false + value62 true true) = 0 := by
  have ha := summable_summand62 false false
  have hb := summable_summand62 false true
  have hc := summable_summand62 true false
  have hd := summable_summand62 true true
  have h : value62 false false + value62 false true + value62 true false + value62 true true =
      (1 / 64 : ℝ) * value62 false false := by
    unfold value62
    rw [← ha.tsum_add hb, ← (ha.add hb).tsum_add hc, ← (ha.add hb |>.add hc).tsum_add hd]
    simp_rw [parity_filter]
    rw [← tsum_subtype, ← doublePair.tsum_eq, ← tsum_mul_left]
    exact tsum_congr double_summand
  rw [h]
  ring

end Zlobin2
