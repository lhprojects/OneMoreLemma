module

public import OML.MultiplePolylogarithms.Convergence
public import Mathlib.Analysis.Complex.AbelLimit

/-!
# Grouping the radial expansion by the largest summation variable

For the power series on the truncated path, `q i` is the prefix product
`b / aᵢ`. We first separate off the first positive gap, then group the
series by the largest index for Abel's theorem. At the endpoint we use
ordinary convergence of the outer series only.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Finset Topology
variable {d : ℕ}

def height (m : Chain d) : ℕ :=
  if hd : 0 < d then index m ⟨0, hd⟩ else 0

@[simp] theorem height_succ (m : Chain (d+1)) : height m = index m 0 := rfl
@[simp] theorem height_zero (m : Chain 0) : height m = 0 := rfl

def tail (m : Chain (d+1)) : Chain d :=
  ⟨fun i => m.val i.succ, fun _ _ h => m.2 (Fin.succ_lt_succ_iff.mpr h)⟩

theorem lt_height (m : Chain d) (i : Fin d) : m.val i < height m := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => exact Nat.lt_succ_of_le (m.2.antitone (Fin.zero_le i))

/-- The parameter h stores the positive first gap minus one. -/
def prepend (h : ℕ) (m : Chain d) : Chain (d+1) :=
  ⟨Fin.cons (height m + h) m.val, by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (lt_height m j).trans_le (Nat.le_add_right _ _)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j =>
        simp only [Fin.cons_succ]
        exact m.2 (Fin.succ_lt_succ_iff.mp hij)⟩

@[simp] theorem index_prepend (h : ℕ) (m : Chain d) (i : Fin d) :
    index (prepend h m) i.succ = index m i := by simp [index, prepend]

@[simp] theorem height_prepend (h : ℕ) (m : Chain d) :
    height (prepend h m) = height m + h + 1 := by simp [index, prepend]

theorem gap_tail (m : Chain (d+1)) (i : Fin d) : gap m i.succ = gap (tail m) i := by
  simp only [gap, Fin.val_succ, Nat.succ_lt_succ_iff]
  split <;> rfl

theorem tail_prepend (h : ℕ) (m : Chain d) : tail (prepend h m) = m := by
  ext i
  simp [tail, prepend]

@[simp] theorem gap_prepend (h : ℕ) (m : Chain d) (i : Fin d) :
    gap (prepend h m) i.succ = gap m i := by rw [gap_tail, tail_prepend]

@[simp] theorem gap_first (h : ℕ) (m : Chain d) : gap (prepend h m) 0 = h + 1 := by
  cases d with
  | zero => simp [gap, prepend, index]
  | succ d =>
    change gap _ (0 : Fin (d+1)).castSucc = _
    rw [gap_castSucc, index_prepend]
    simp [prepend, index]
    omega

/-- Bijection for multiplying a series by a geometric series before integration. -/
def splitGap (d : ℕ) : ℕ × Chain d ≃ Chain (d+1) where
  toFun p := prepend p.1 p.2
  invFun m := (gap m 0 - 1, tail m)
  left_inv p := by simp [tail_prepend]
  right_inv m := by
    apply gap_injective
    funext i
    cases i using Fin.cases with
    | zero => exact (gap_first _ _).trans (Nat.sub_add_cancel (gap_pos m 0))
    | succ i => exact (gap_prepend _ _ _).trans (gap_tail m i).symm

/-- The summand without the radial factor. -/
def coeff (s : Fin d → ℕ) (q : Fin d → ℂ) (m : Chain d) : ℂ :=
  (∏ i, q i ^ gap m i) / ∏ i, (index m i : ℂ) ^ s i

def series (s : Fin d → ℕ) (q : Fin d → ℂ) (r : ℝ) : ℂ :=
  ∑' m, coeff s q m * (r : ℂ) ^ height m

theorem coeff_prepend (s : Fin d → ℕ) (q : Fin d → ℂ) (k h : ℕ) (c : ℂ) (m : Chain d) :
    coeff (Fin.cons k s) (Fin.cons c q) (prepend h m) =
      c ^ (h+1) / (↑(height m + h + 1) : ℂ) ^ k * coeff s q m := by
  unfold coeff
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i =>
    (index (prepend h m) i : ℂ) ^ (Fin.cons k s : Fin (d+1) → ℕ) i)]
  simp only [Fin.cons_zero, Fin.cons_succ, gap_first, gap_prepend,
    ← height_succ, height_prepend, index_prepend]
  rw [div_mul_div_comm]

theorem coeff_eq_term (s : Fin d → ℕ) (z : Fin d → ℂ) (m : Chain d) :
    coeff s (prefixProduct z) m = term s z m := by rw [coeff, term, numerator_eq]

theorem coeff_bound (s : Fin d → ℕ) {q : Fin d → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) (m : Chain d) :
    ‖coeff s q m‖ ≤ 1 := by
  rw [coeff, norm_div, norm_prod, norm_prod]
  simp only [norm_pow, Complex.norm_natCast]
  exact (div_le_self (by positivity) (one_le_prod₀ fun i _ =>
    one_le_pow₀ (index_one_le m i))).trans
      (prod_le_one₀ (fun _ _ => by positivity) (fun i _ => pow_le_one₀ (norm_nonneg _) (hq i)))

theorem summable_heights (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun m : Chain d => r ^ height m := by
  induction d with
  | zero =>
    classical
    exact (hasSum_fintype _).summable
  | succ d ih =>
    apply (splitGap d).summable_iff.mp
    have hg : Summable (fun n : ℕ => r ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n => r ^ n) 1).2 (summable_geometric_of_lt_one hr hr')
    apply (hg.mul_of_nonneg ih (fun _ => by positivity) (fun _ => by positivity)).congr
    intro p
    change r ^ (p.1+1) * r ^ height p.2 = r ^ height (prepend p.1 p.2)
    rw [height_prepend, ← pow_add, add_comm, add_assoc]

theorem summable_series (s : Fin d → ℕ) {q : Fin d → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun m => coeff s q m * (r : ℂ) ^ height m := by
  refine (summable_heights d hr hr').of_norm_bounded fun m => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_left (by positivity) (coeff_bound s hq m)

private def outer (s : Fin (d+1) → ℕ) (z : Fin (d+1) → ℂ) (n : ℕ) :=
  partialSum s z (n+1) - partialSum s z n

private theorem empty_cutoff (d : ℕ) : cutoff (d+1) 0 = ∅ := by
  ext m
  simp [index]

private theorem outer_limit {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    (hc : Converges s z) :
    Tendsto (fun n => ∑ i ∈ range n, outer s z i) atTop (𝓝 (Li s z)) := by
  simp only [outer, sum_range_sub, show partialSum s z 0 = 0 by
    rw [partialSum, empty_cutoff, sum_empty], sub_zero]
  exact tendsto_nhds_limUnder hc

private theorem grouped (s : Fin (d+1) → ℕ) (z : Fin (d+1) → ℂ) (r : ℝ) (N : ℕ) :
    (∑ i ∈ range N, outer s z i * (r : ℂ) ^ i) * (r : ℂ) =
      ∑ m ∈ cutoff (d+1) N, coeff s (prefixProduct z) m * (r : ℂ) ^ height m := by
  classical
  induction N with
  | zero => simp [empty_cutoff]
  | succ n ih =>
    have hsub : cutoff (d+1) n ⊆ cutoff (d+1) (n+1) := fun _ h =>
      mem_cutoff_first.mpr ((mem_cutoff_first.mp h).trans (Nat.le_succ n))
    rw [sum_range_succ, add_mul, ih, add_comm, ← eq_sub_iff_add_eq,
      ← sum_sdiff_eq_sub hsub, outer, partialSum, partialSum, ← sum_sdiff_eq_sub hsub,
      mul_assoc, ← pow_succ, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have : height m = n+1 := by
      obtain ⟨hl,hu⟩ := Finset.mem_sdiff.mp hm
      rw [mem_cutoff_first] at hl hu
      rw [height_succ]; omega
    rw [coeff_eq_term, this]

/-- Abel's theorem for the ordinary outer cutoff. The coefficients at
the endpoint are required to converge only in the order of the paper. -/
theorem abel {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ} (hz : radial z)
    (hc : Converges s z) :
    Tendsto (series s (prefixProduct z)) (𝓝[<] 1) (𝓝 (Li s z)) := by
  have ht := tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (outer_limit hc))
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have h := ht.mul hr
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr1 hr0
  have h0 : 0 < r := hr0
  have h1 : r < 1 := hr1
  have hd : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hs := (summable_powerSeries_of_norm_lt_one (outer_limit hc).cauchySeq hd).hasSum
  have hg := summable_series s hz h0.le h1
  exact tendsto_nhds_unique ((hs.tendsto_sum_nat.mul_const (r : ℂ)).congr
    (grouped s z r)) (hg.hasSum.comp (tendsto_cutoff (d+1)))

end PolylogDepth.Radial
