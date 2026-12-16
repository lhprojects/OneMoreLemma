import OML.Zlobin2.OuterCutoff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit

namespace Zlobin2

open Filter
open scoped BigOperators Topology

/-- The power series weighted by the outer index. The index of the `n`th
summand is `n + 1`; the empty word has value one. -/
noncomputable def outerPowerSeries (t : ℝ) : List Block → ℝ
  | [] => 1
  | b :: u => ∑' n, (indexFactor b (n + 1) * outerCutoff n u) * t ^ (n + 1)

private theorem harmonic_le_nat (N : ℕ) : (harmonic N : ℝ) ≤ N := by
  rw [harmonic_real_eq]
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ j + 1 by omega))
    _ = _ := by simp

theorem summable_cutoff_mul_geom (u : List Block) (t : ℝ) (ht : ‖t‖ < 1) :
    Summable (fun n => outerCutoff n u * t ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) u.length
    (show ‖‖t‖‖ < 1 by simpa using ht)
  apply h.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right ((norm_outerCutoff_le_harmonic n u).trans
    (pow_le_pow_left₀ (by rw [harmonic_real_eq]; positivity) (harmonic_le_nat n) _)) (by positivity)

private theorem abel_increment_series (S : ℕ → ℝ) (t : ℝ)
    (hs : Summable (fun n => S n * t ^ n)) :
    (∑' n, (S (n + 1) - S n) * t ^ (n + 1)) + S 0 =
      (1 - t) * ∑' n, S n * t ^ n := by
  let F (n : ℕ) := S n * t ^ n
  have hshift := (summable_nat_add_iff (f := F) 1).2 hs
  have hm : Summable (fun n => t * F n) := hs.mul_left t
  have he (n : ℕ) : (S (n + 1) - S n) * t ^ (n + 1) = F (n + 1) - t * F n := by
    simp only [F, pow_succ t n]
    ring
  have hrest := hs.tsum_eq_zero_add
  change (∑' n, F n) = F 0 + ∑' n, F (n + 1) at hrest
  have hzero : F 0 = S 0 := by simp [F]
  rw [hzero] at hrest
  simp_rw [he]
  rw [hshift.tsum_sub hm, hs.tsum_mul_left]
  change (∑' n, F (n + 1)) - t * (∑' n, F n) + S 0 = (1 - t) * ∑' n, F n
  linear_combination -hrest

/-- The second equality of the Abel series formula. Absolute convergence inside
`|t| < 1` follows from the polynomial bound on all finite cutoffs. -/
theorem outerPowerSeries_eq_abel (u : List Block) (t : ℝ) (ht : ‖t‖ < 1) :
    outerPowerSeries t u = (1 - t) * ∑' n, t ^ n * outerCutoff n u := by
  cases u with
  | nil =>
    simp only [outerPowerSeries, outerCutoff_nil, mul_one]
    rw [tsum_geometric_of_norm_lt_one ht]
    have hne : 1 - t ≠ 0 := by
      intro h
      have he : t = 1 := by linarith
      simp [he] at ht
    exact (mul_inv_cancel₀ hne).symm
  | cons b u =>
    have h := abel_increment_series (fun N => outerCutoff N (b :: u)) t
      (summable_cutoff_mul_geom _ _ ht)
    simp only [outerCutoff_succ_cons, add_sub_cancel_left, outerCutoff_zero_cons, add_zero] at h
    simpa only [outerPowerSeries, mul_comm (t ^ _) (outerCutoff _ _)] using h

/-- Abel means of a converging sequence approach its limit. -/
theorem tendsto_abel_mean (S : ℕ → ℝ) (L : ℝ) (hS : Tendsto S atTop (nhds L)) :
    Tendsto (fun t : ℝ => (1 - t) * ∑' n, S n * t ^ n) (𝓝[<] (1 : ℝ)) (nhds L) := by
  have hdiff : Tendsto (fun N => ∑ n ∈ Finset.range N, (S (n + 1) - S n)) atTop
      (nhds (L - S 0)) := by simpa only [Finset.sum_range_sub] using hS.sub_const (S 0)
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hdiff
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (nhds 1) := nhdsWithin_le_nhds
  have hlim := (ha.mul hi).add_const (S 0)
  rw [mul_one, sub_add_cancel] at hlim
  apply hlim.congr'
  have hnear : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hnear] with t ht
  have hsmall : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto S hS).exists_norm_le
  have hs : Summable (fun n => S n * t ^ n) := by
    apply ((summable_geometric_of_norm_lt_one (x := ‖t‖) (by simpa using hsmall)).mul_left C).of_norm_bounded
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC (S n) (Set.mem_range_self n)) (by positivity)
  rw [← tsum_mul_right]
  simpa only [pow_succ, mul_assoc] using abel_increment_series S t hs

/-- The outer-index power series converges to the same value as the finite
outer cutoffs as the parameter increases to one. -/
theorem tendsto_outerPowerSeries (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    Tendsto (fun t => outerPowerSeries t u) (𝓝[<] (1 : ℝ)) (nhds (outerCutoffValue u)) := by
  cases u with
  | nil => simp [outerPowerSeries]
  | cons b u =>
    have hl := tendsto_outerCutoffValue (b :: u) hu
    simp_rw [outerCutoff_cons] at hl
    have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
    have hi : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (nhds 1) := nhdsWithin_le_nhds
    have h := ha.mul hi
    rw [mul_one] at h
    convert h using 1
    funext t
    simp only [outerPowerSeries, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring

@[simp] theorem outerCutoff_harmonic (N : ℕ) :
    outerCutoff N [(0, false)] = (harmonic N : ℝ) := by
  rw [outerCutoff_cons, harmonic_real_eq]
  simp [indexFactor, signValue]

theorem outerPowerSeries_harmonic (t : ℝ) (ht : ‖t‖ < 1) :
    outerPowerSeries t [(0, false)] = -Real.log (1 - t) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |t| < 1 from ht)
  simpa [outerPowerSeries, indexFactor, signValue, div_eq_mul_inv, mul_comm] using hs.tsum_eq

private theorem summable_cutoff_list_mul_geom (xs : List (List Block)) (t : ℝ) (ht : ‖t‖ < 1) :
    Summable (fun n => ((xs.map (outerCutoff n)).sum) * t ^ n) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons, add_mul] using (summable_cutoff_mul_geom x t ht).add ih

theorem sum_outerPowerSeries_eq_abel (xs : List (List Block)) (t : ℝ) (ht : ‖t‖ < 1) :
    (xs.map (outerPowerSeries t)).sum = (1 - t) * ∑' n, (xs.map (outerCutoff n)).sum * t ^ n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, outerPowerSeries_eq_abel x t ht, ih, add_mul]
    rw [(summable_cutoff_mul_geom x t ht).tsum_add (summable_cutoff_list_mul_geom xs t ht), mul_add]
    congr 2
    apply tsum_congr
    intro n
    exact mul_comm _ _

/-- At an interior parameter, the stuffle expansion has the Abel mean of the
products of its two finite cutoffs. -/
theorem stuffle_outerPowerSeries_eq_abel (u v : List Block) (t : ℝ) (ht : ‖t‖ < 1) :
    ((stuffle u v).map (outerPowerSeries t)).sum =
      (1 - t) * ∑' n, outerCutoff n u * outerCutoff n v * t ^ n := by
  rw [sum_outerPowerSeries_eq_abel _ _ ht]
  simp_rw [outerCutoff_stuffle]

/-- After subtracting the common divergent term, the stuffle side of the
mixed comparison tends to zero as the parameter increases to one. -/
theorem tendsto_harmonic_stuffle_remainder (u : List Block) (hu : AdmissibleBlocks u) :
    Tendsto (fun t => ((stuffle [(0, false)] u).map (outerPowerSeries t)).sum -
        (-Real.log (1 - t)) * outerCutoffValue u) (𝓝[<] (1 : ℝ)) (nhds 0) := by
  have h := tendsto_abel_mean _ 0 (tendsto_harmonic_mul_cutoff_error u (.inr hu))
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hsmall : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  rw [stuffle_outerPowerSeries_eq_abel _ _ _ hsmall, ← outerPowerSeries_harmonic t hsmall,
    outerPowerSeries_eq_abel _ _ hsmall]
  let g (n : ℕ) := (harmonic n : ℝ) * outerCutoff n u * t ^ n
  have hg : Summable g := by
    have hs := summable_cutoff_list_mul_geom (stuffle [(0, false)] u) t hsmall
    simpa only [outerCutoff_stuffle, outerCutoff_harmonic] using hs
  have hh : Summable (fun n => (harmonic n : ℝ) * outerCutoffValue u * t ^ n) := by
    have hs := (summable_cutoff_mul_geom [(0, false)] t hsmall).mul_left (outerCutoffValue u)
    simp only [outerCutoff_harmonic] at hs
    convert hs using 2
    ring
  trans (1 - t) * ∑' n, (g n - ((harmonic n : ℝ) * outerCutoffValue u * t ^ n))
  · congr 1
    apply tsum_congr
    intro n
    dsimp only [g]
    ring
  · rw [hg.tsum_sub hh, mul_sub]
    simp only [g, outerCutoff_harmonic]
    congr 1
    rw [mul_assoc, ← tsum_mul_right]
    apply congrArg (fun x : ℝ => (1 - t) * x)
    apply tsum_congr
    intro n
    ring

/-- Derivative series for a nonempty signed block sequence. -/
noncomputable def outerPowerDerivative (b : Block) (u : List Block) (t : ℝ) : ℝ :=
  ∑' n, (indexFactor b (n + 1) * outerCutoff n u) * (((n : ℝ) + 1) * t ^ n)

private theorem norm_outerPowerDerivativeTerm_le (b : Block) (u : List Block)
    (n : ℕ) {y r : ℝ} (hy : ‖y‖ ≤ r) :
    ‖(indexFactor b (n + 1) * outerCutoff n u) * (((n : ℝ) + 1) * y ^ n)‖ ≤
      (n : ℝ) ^ u.length * r ^ n := by
  have hb (n : ℕ) : ‖indexFactor b (n + 1)‖ * ((n : ℝ) + 1) ≤ 1 := by
    rw [norm_indexFactor, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    rw [Nat.cast_add, Nat.cast_one]
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) + 1 by
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith)
        (show 1 ≤ b.1 + 1 by omega) : ((n : ℝ) + 1) ^ 1 ≤ _)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  rw [mul_mul_mul_comm]
  have hcut : ‖outerCutoff n u‖ ≤ (n : ℝ) ^ u.length :=
    (norm_outerCutoff_le_harmonic n u).trans
      (pow_le_pow_left₀ (by rw [harmonic_real_eq]; positivity) (harmonic_le_nat n) _)
  exact (mul_le_of_le_one_left (by positivity) (hb n)).trans
    (mul_le_mul hcut (pow_le_pow_left₀ (norm_nonneg y) hy _) (by positivity) (by positivity))

/-- Inside the unit interval the series may be differentiated term by term,
using uniform geometric control of the differentiated coefficients locally. -/
theorem hasDerivAt_outerPowerSeries (b : Block) (u : List Block) (t : ℝ) (ht : ‖t‖ < 1) :
    HasDerivAt (fun z => outerPowerSeries z (b :: u))
      (∑' n, (indexFactor b (n + 1) * outerCutoff n u) * (((n : ℝ) + 1) * t ^ n)) t := by
  obtain ⟨r, hr, hr1⟩ := exists_between ht
  have hr0 : 0 < r := (norm_nonneg t).trans_lt hr
  have hbase := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) u.length
    (show ‖r‖ < 1 by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  change HasDerivAt (fun z => ∑' n, (indexFactor b (n + 1) * outerCutoff n u) * z ^ (n + 1)) _ t
  refine hasDerivAt_tsum_of_isPreconnected hbase (t := Set.Ioo (-r) r) isOpen_Ioo
    isPreconnected_Ioo
    (g := fun n y => (indexFactor b (n + 1) * outerCutoff n u) * y ^ (n + 1))
    (g' := fun n y => (indexFactor b (n + 1) * outerCutoff n u) * (((n : ℝ) + 1) * y ^ n))
    ?_ ?_ (y₀ := 0) ⟨by linarith, hr0⟩ ?_ ?_
  · intro n y _
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      (hasDerivAt_pow (n + 1) y).const_mul (indexFactor b (n + 1) * outerCutoff n u)
  · intro n y hy
    apply norm_outerPowerDerivativeTerm_le
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  · simp
  · rw [Real.norm_eq_abs, abs_lt] at hr
    exact hr

theorem continuousAt_outerPowerDerivative (b : Block) (u : List Block) (t : ℝ)
    (ht : ‖t‖ < 1) : ContinuousAt (outerPowerDerivative b u) t := by
  obtain ⟨r, hr, hr1⟩ := exists_between ht
  have hr0 : 0 < r := (norm_nonneg t).trans_lt hr
  have hbase := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) u.length
    (show ‖r‖ < 1 by simpa [Real.norm_of_nonneg hr0.le] using hr1)
  have hc : ContinuousOn (outerPowerDerivative b u) (Set.Ioo (-r) r) := by
    unfold outerPowerDerivative
    refine continuousOn_tsum (fun n => ?_) hbase ?_
    · fun_prop
    intro n y hy
    apply norm_outerPowerDerivativeTerm_le
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  rw [Real.norm_eq_abs, abs_lt] at hr
  exact (hc t hr).continuousAt (Ioo_mem_nhds hr.1 hr.2)

private theorem indexFactor_succ_mul_index (m : ℕ) (s : Bool) (n : ℕ) :
    indexFactor (m + 1, s) (n + 1) * ((n : ℝ) + 1) = indexFactor (m, s) (n + 1) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [indexFactor]
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp, pow_succ _ (m + 1)]
  field_simp [hn.ne']

/-- Removing an initial zero letter lowers the first exponent by one. -/
theorem hasDerivAt_outerPowerSeries_zero (m : ℕ) (s : Bool) (u : List Block)
    (t : ℝ) (ht : ‖t‖ < 1) (hne : t ≠ 0) :
    HasDerivAt (fun z => outerPowerSeries z ((m + 1, s) :: u))
      (outerPowerSeries t ((m, s) :: u) / t) t := by
  have h := hasDerivAt_outerPowerSeries (m + 1, s) u t ht
  convert h using 1
  simp only [outerPowerSeries, ← tsum_div_const]
  apply tsum_congr
  intro n
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hne]
  rw [← indexFactor_succ_mul_index m s n]
  ring

/-- Removing the first sign letter multiplies the next series sign by the
removed sign, since integral words store cumulative signs. -/
def twistFirstSign (s : Bool) : List Block → List Block
  | [] => []
  | (m, t) :: u => (m, s ^^ t) :: u

private theorem signValue_xor (s t : Bool) : signValue (s ^^ t) = signValue s * signValue t := by
  cases s <;> cases t <;> norm_num [signValue]

theorem outerPowerSeries_twistFirstSign (s : Bool) (u : List Block) (t : ℝ) :
    outerPowerSeries (signValue s * t) u = outerPowerSeries t (twistFirstSign s u) := by
  cases u with
  | nil => rfl
  | cons b u =>
    obtain ⟨m, q⟩ := b
    simp only [outerPowerSeries, twistFirstSign]
    apply tsum_congr
    intro n
    simp only [indexFactor, signValue_xor, mul_pow]
    ring

/-- Removing the first sign letter gives its integral kernel and the tail with
the corresponding change of first series sign. -/
theorem hasDerivAt_outerPowerSeries_sign (s : Bool) (u : List Block) (t : ℝ) (ht : ‖t‖ < 1) :
    HasDerivAt (fun z => outerPowerSeries z ((0, s) :: u))
      ((signValue s / (1 - signValue s * t)) * outerPowerSeries t (twistFirstSign s u)) t := by
  have h := hasDerivAt_outerPowerSeries (0, s) u t ht
  have hn : ‖signValue s * t‖ < 1 := by
    rw [norm_mul]
    cases s <;> simpa [signValue] using ht
  have hne : 1 - signValue s * t ≠ 0 := by
    intro hz
    have he : signValue s * t = 1 := by linarith
    simp [he] at hn
  convert h using 1
  rw [← outerPowerSeries_twistFirstSign, outerPowerSeries_eq_abel _ _ hn, ← mul_assoc,
    div_mul_cancel₀ _ hne, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [indexFactor, zero_add, pow_one, mul_pow, Nat.cast_add, Nat.cast_one]
  rw [pow_succ (signValue s) n]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

end Zlobin2
