import OML.Zlobin2.Distribution
import OML.Zlobin2.DifferentialProducts
import OML.Zlobin2.ShuffleAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Zlobin2

open scoped BigOperators
open Filter

/-- The factor for a signed block at a single summation index. -/
noncomputable def indexFactor (b : Block) (n : ℕ) : ℝ :=
  signValue b.2 ^ n / (n : ℝ) ^ (b.1 + 1)

/-- Signed strict sums with outer index at most `N`. At the next cutoff, all new
chains start at `N + 1` and their remaining indices are at most `N`. -/
noncomputable def outerCutoff : ℕ → List Block → ℝ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 1
  | N + 1, b :: u => outerCutoff N (b :: u) + indexFactor b (N + 1) * outerCutoff N u

@[simp] theorem outerCutoff_nil (N : ℕ) : outerCutoff N [] = 1 := by cases N <;> rfl

@[simp] theorem outerCutoff_zero_cons (b : Block) (u : List Block) :
    outerCutoff 0 (b :: u) = 0 := rfl

theorem outerCutoff_succ_cons (N : ℕ) (b : Block) (u : List Block) :
    outerCutoff (N + 1) (b :: u) = outerCutoff N (b :: u) +
      indexFactor b (N + 1) * outerCutoff N u := rfl

/-- The cutoff sum grouped by its outer index, with index `j + 1` in the `j`th term. -/
theorem outerCutoff_cons (N : ℕ) (b : Block) (u : List Block) :
    outerCutoff N (b :: u) = ∑ j ∈ Finset.range N, indexFactor b (j + 1) * outerCutoff j u := by
  induction N with
  | zero => simp
  | succ N ih => rw [outerCutoff_succ_cons, Finset.sum_range_succ, ih]

theorem indexFactor_merge (a b : Block) (n : ℕ) :
    indexFactor (mergeBlock a b) n = indexFactor a n * indexFactor b n := by
  have hsign : signValue (a.2 ^^ b.2) = signValue a.2 * signValue b.2 := by
    cases a with
    | mk x s => cases b with
      | mk y t => cases s <;> cases t <;> norm_num [signValue]
  have he : mergeSize a.1 b.1 + 1 = (a.1 + 1) + (b.1 + 1) := by unfold mergeSize; omega
  simp only [indexFactor, mergeBlock, hsign, he, mul_pow, pow_add]
  exact mul_div_mul_comm _ _ _ _

private theorem cutoffSum_prefix (N : ℕ) (b : Block) (us : List (List Block)) :
    (us.map fun u => outerCutoff (N + 1) (b :: u)).sum =
      (us.map fun u => outerCutoff N (b :: u)).sum +
        indexFactor b (N + 1) * (us.map (outerCutoff N)).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, outerCutoff_succ_cons N b u, ih]
    ring

/-- The signed stuffle product is multiplicative at the same finite outer cutoff,
including at inputs with a divergent first block. -/
theorem outerCutoff_stuffle (N : ℕ) (u v : List Block) :
    ((stuffle u v).map (outerCutoff N)).sum = outerCutoff N u * outerCutoff N v := by
  induction N generalizing u v with
  | zero =>
    cases u with
    | nil => simp [products]
    | cons a u =>
      rw [outerCutoff_zero_cons, zero_mul]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      cases w with
      | nil => exact False.elim (empty_not_mem_products (some mergeBlock) (a :: u) v (by simp) hw)
      | cons b w => rfl
  | succ N ih =>
    cases u with
    | nil => simp [products]
    | cons a u =>
      cases v with
      | nil => simp [products_nil_right]
      | cons b v =>
        have hprev := ih (a :: u) (b :: v)
        simp only [stuffle, products_cons, mergedTerms, List.map_append, List.map_map,
          List.sum_append, Function.comp_def] at hprev ⊢
        rw [cutoffSum_prefix, cutoffSum_prefix, cutoffSum_prefix, ih, ih, ih]
        rw [outerCutoff_succ_cons N a u, outerCutoff_succ_cons N b v, indexFactor_merge]
        linear_combination hprev

theorem norm_indexFactor (b : Block) (n : ℕ) :
    ‖indexFactor b n‖ = 1 / (n : ℝ) ^ (b.1 + 1) := by
  have h : ‖signValue b.2‖ = 1 := by cases b.2 <;> simp [signValue]
  rw [indexFactor, norm_div, norm_pow, h, one_pow, norm_pow, Real.norm_of_nonneg (by positivity)]

private theorem norm_indexFactor_succ_le (b : Block) (j : ℕ) :
    ‖indexFactor b (j + 1)‖ ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := by
  rw [norm_indexFactor, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [pow_one] using
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ j + 1 by omega))
      (show 1 ≤ b.1 + 1 by omega) : (((j + 1 : ℕ) : ℝ) ^ 1) ≤ _)

theorem harmonic_real_eq (N : ℕ) :
    (harmonic N : ℝ) = ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ))⁻¹ := by
  simp [harmonic, Rat.cast_sum]

private theorem harmonic_real_monotone : Monotone (fun N => (harmonic N : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

/-- Bound the absolute value of a nested truncated sum by the unrestricted
product of harmonic sums, uniformly in the signs and exponents. -/
theorem norm_outerCutoff_le_harmonic (N : ℕ) (u : List Block) :
    ‖outerCutoff N u‖ ≤ (harmonic N : ℝ) ^ u.length := by
  induction u generalizing N with
  | nil => simp
  | cons b u ih =>
    have hn (k : ℕ) : (0 : ℝ) ≤ harmonic k := by rw [harmonic_real_eq]; positivity
    rw [outerCutoff_cons, List.length_cons, pow_succ']
    calc
      _ ≤ ∑ j ∈ Finset.range N, ‖indexFactor b (j + 1) * outerCutoff j u‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ))⁻¹ * (harmonic N : ℝ) ^ u.length := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        refine mul_le_mul (norm_indexFactor_succ_le b j) ((ih j).trans ?_)
          (norm_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (hn _) (harmonic_real_monotone (Finset.mem_range.mp hj).le) _
      _ = _ := by rw [← Finset.sum_mul, ← harmonic_real_eq]

/-- The inner factor added by a new outer index has the increment bound used
in the summation-by-parts proof. -/
theorem norm_outerCutoff_increment (N : ℕ) (b : Block) (u : List Block) :
    ‖outerCutoff (N + 1) (b :: u) - outerCutoff N (b :: u)‖ ≤
      (((N + 1 : ℕ) : ℝ))⁻¹ * (harmonic N : ℝ) ^ u.length := by
  rw [outerCutoff_succ_cons, add_sub_cancel_left, norm_mul]
  exact mul_le_mul (norm_indexFactor_succ_le b N) (norm_outerCutoff_le_harmonic N u)
    (norm_nonneg _) (by positivity)

private theorem harmonic_power_le_eventually (d : ℕ) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (harmonic n : ℝ) ^ d ≤ 2 ^ d * (n : ℝ) ^ s := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have ho := isLittleO_log_rpow_rpow_atTop (d : ℝ) hs
  have hp := (ho.comp_tendsto hcast).eventuallyLE
  filter_upwards [hlog, hp] with n hl hp
  change 1 ≤ Real.log (n : ℝ) at hl
  change ‖Real.log (n : ℝ) ^ (d : ℝ)‖ ≤ ‖(n : ℝ) ^ s‖ at hp
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hp
  have hn : (0 : ℝ) ≤ harmonic n := by rw [harmonic_real_eq]; positivity
  have hbound : (harmonic n : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    (harmonic_le_one_add_log n).trans (by linarith)
  exact (pow_le_pow_left₀ hn hbound d).trans (by rw [mul_pow]; gcongr)

/-- A fixed power of the harmonic sum divided by the square of the outer index
is summable. This is the common majorant for the cutoff estimates. -/
theorem summable_harmonic_power_div_sq (d : ℕ) :
    Summable (fun n : ℕ => (harmonic n : ℝ) ^ d / (n : ℝ) ^ 2) := by
  apply summable_of_isBigO_nat (((Real.summable_one_div_nat_rpow (p := (3 / 2 : ℝ))).mpr
    (by norm_num)).mul_left (2 ^ d))
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [harmonic_power_le_eventually d (1 / 2) (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH : (0 : ℝ) ≤ harmonic n := by rw [harmonic_real_eq]; positivity
  have he : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity)]
  change (harmonic n : ℝ) ^ d / (n : ℝ) ^ 2 ≤ _
  calc
    _ ≤ (2 ^ d * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [he]
      field_simp [(Real.rpow_pos_of_pos hx _).ne']

/-- Bound an increment by a harmonic power divided by the square of the outer index. -/
theorem norm_outerCutoff_increment_le_of_positive_predecessor (b : Block) (u : List Block)
    (hb : 0 < b.1) (n : ℕ) :
    ‖indexFactor b (n + 1) * outerCutoff n u‖ ≤
      (harmonic (n + 1) : ℝ) ^ u.length / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hh (k : ℕ) : (0 : ℝ) ≤ harmonic k := by rw [harmonic_real_eq]; positivity
  rw [norm_mul, norm_indexFactor, ← mul_div_right_comm, one_mul]
  calc
    _ ≤ (harmonic (n + 1) : ℝ) ^ u.length / (((n + 1 : ℕ) : ℝ) ^ (b.1 + 1)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_outerCutoff_le_harmonic n u).trans
        (pow_le_pow_left₀ (hh _) (harmonic_real_monotone (Nat.le_succ n)) _)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (pow_nonneg (hh _) _) (by positivity)
      apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n + 1 by omega))
      omega

/-- For a first exponent at least two, the outer-index increments are
absolutely summable, with all remaining exponents positive. -/
theorem summable_norm_outerCutoff_increment (b : Block) (u : List Block) (hb : 0 < b.1) :
    Summable (fun n : ℕ => ‖indexFactor b (n + 1) * outerCutoff n u‖) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (harmonic n : ℝ) ^ u.length / (n : ℝ) ^ 2) 1).2
    (summable_harmonic_power_div_sq u.length)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_outerCutoff_increment_le_of_positive_predecessor b u hb) h

private noncomputable def alternatingAmplitude (u : List Block) (n : ℕ) : ℝ :=
  outerCutoff n u / ((n : ℝ) + 1)

private theorem norm_alternatingAmplitude_le_eventually (u : List Block) :
    ∀ᶠ n : ℕ in atTop, ‖alternatingAmplitude u n‖ ≤
      (2 : ℝ) ^ u.length * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  filter_upwards [harmonic_power_le_eventually u.length (1 / 2) (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [alternatingAmplitude, norm_div, Real.norm_of_nonneg hden]
  have he : (n : ℝ) ^ (-(1 / 2) : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) / n := by
    calc
      _ = (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_sub hx, show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring]
      _ = _ := by rw [Real.rpow_one]
  rw [he, ← mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_right ((norm_outerCutoff_le_harmonic n u).trans hn) (by positivity))
  exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)

private theorem tendsto_alternatingAmplitude_norm (u : List Block) :
    Tendsto (fun n => ‖alternatingAmplitude u n‖) atTop (nhds 0) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (norm_alternatingAmplitude_le_eventually u)
    (by simpa only [mul_zero] using hr.const_mul ((2 : ℝ) ^ u.length))

private theorem norm_alternatingAmplitude_diff (u : List Block) (n : ℕ) :
    ‖alternatingAmplitude u (n + 1) - alternatingAmplitude u n‖ ≤
      ((harmonic (n + 1) : ℝ) ^ u.length + (harmonic (n + 1) : ℝ) ^ u.length) /
        (((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hh (k : ℕ) : (0 : ℝ) ≤ harmonic k := by rw [harmonic_real_eq]; positivity
  have hp (d : ℕ) : (harmonic n : ℝ) ^ d ≤ (harmonic (n + 1) : ℝ) ^ d :=
    pow_le_pow_left₀ (hh _) (harmonic_real_monotone (Nat.le_succ n)) _
  have hl (d : ℕ) : (harmonic (n + 1) : ℝ) ^ d ≤ (harmonic (n + 1) : ℝ) ^ (d + 1) := by
    have h : (1 : ℝ) ≤ harmonic (n + 1) := by
      simpa [harmonic_succ] using harmonic_real_monotone (show 1 ≤ n + 1 by omega)
    exact pow_le_pow_right₀ h (Nat.le_succ d)
  have hinc : ‖outerCutoff (n + 1) u - outerCutoff n u‖ ≤
      (harmonic (n + 1) : ℝ) ^ u.length / ((n : ℝ) + 1) := by
    cases u with
    | nil => simp [h₁.le]
    | cons b v =>
      have h := norm_outerCutoff_increment n b v
      rw [Nat.cast_add, Nat.cast_one, inv_mul_eq_div] at h
      exact h.trans (div_le_div_of_nonneg_right ((hp _).trans (hl _)) h₁.le)
  have he : alternatingAmplitude u (n + 1) - alternatingAmplitude u n =
      (outerCutoff (n + 1) u - outerCutoff n u) / ((n : ℝ) + 2) -
        outerCutoff n u / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    simp only [alternatingAmplitude, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [h₁.ne', h₂.ne']
    ring
  rw [he, Nat.cast_add, Nat.cast_one, add_div]
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_div, Real.norm_of_nonneg h₂.le,
    Real.norm_of_nonneg (mul_nonneg h₁.le h₂.le)]
  refine add_le_add ?_ ?_
  · refine (div_le_div_of_nonneg_right hinc h₂.le).trans ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left (pow_nonneg (hh _) _) (by positivity)
    nlinarith only [h₁.le]
  · refine (div_le_div_of_nonneg_right ((norm_outerCutoff_le_harmonic n u).trans (hp _)) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (pow_nonneg (hh _) _) (by positivity)
    nlinarith only [h₁.le]

private theorem summable_norm_alternatingAmplitude_diff (u : List Block) :
    Summable (fun n => ‖alternatingAmplitude u (n + 1) - alternatingAmplitude u n‖) := by
  have h := summable_harmonic_power_div_sq u.length
  have hs := (summable_nat_add_iff 1).2 (h.add h)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by simpa only [add_div] using norm_alternatingAmplitude_diff u n) hs

private noncomputable def alternatingPrefix (n : ℕ) : ℝ := ((-1 : ℝ) ^ n - 1) / 2

private theorem norm_alternatingPrefix_le (n : ℕ) : ‖alternatingPrefix n‖ ≤ 1 := by
  by_cases hn : Even n
  · simp [alternatingPrefix, hn.neg_one_pow]
  · norm_num [alternatingPrefix, (Nat.not_even_iff_odd.mp hn).neg_one_pow]

private theorem alternatingPrefix_succ_sub (n : ℕ) :
    alternatingPrefix (n + 1) - alternatingPrefix n = (-1 : ℝ) ^ (n + 1) := by
  rw [alternatingPrefix, alternatingPrefix, pow_succ]
  ring

private theorem outerCutoff_summation_by_parts (N : ℕ) (u : List Block) :
    outerCutoff N ((0, true) :: u) = alternatingPrefix N * alternatingAmplitude u N -
      ∑ n ∈ Finset.range N, alternatingPrefix (n + 1) *
        (alternatingAmplitude u (n + 1) - alternatingAmplitude u n) := by
  rw [outerCutoff_cons]
  have h (n : ℕ) : indexFactor (0, true) (n + 1) * outerCutoff n u =
      (alternatingPrefix (n + 1) * alternatingAmplitude u (n + 1) -
        alternatingPrefix n * alternatingAmplitude u n) -
      alternatingPrefix (n + 1) * (alternatingAmplitude u (n + 1) - alternatingAmplitude u n) := by
    calc
      _ = ((-1 : ℝ) ^ (n + 1)) * alternatingAmplitude u n := by
        simp only [indexFactor, signValue, ite_true, zero_add, pow_one, Nat.cast_add,
          Nat.cast_one, alternatingAmplitude, div_mul_eq_mul_div, mul_div_assoc]
      _ = _ := by rw [← alternatingPrefix_succ_sub]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun n => alternatingPrefix n * alternatingAmplitude u n)]
  simp [alternatingPrefix]

/-- The alternating first sign makes the exponent-one cutoff sequence converge,
by summation by parts with the bounded alternating partial sums. -/
theorem tendsto_outerCutoff_alternating (u : List Block) :
    ∃ L : ℝ, Tendsto (fun N => outerCutoff N ((0, true) :: u)) atTop (nhds L) := by
  let g (n : ℕ) : ℝ := alternatingPrefix (n + 1) *
    (alternatingAmplitude u (n + 1) - alternatingAmplitude u n)
  have hs : Summable g := by
    apply (summable_norm_alternatingAmplitude_diff u).of_norm_bounded
    intro n
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_alternatingPrefix_le _)
  have he : Tendsto (fun n => alternatingPrefix n * alternatingAmplitude u n) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_alternatingAmplitude_norm u)
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_alternatingPrefix_le _)
  refine ⟨-(∑' n, g n), ?_⟩
  have h := he.sub hs.hasSum.tendsto_sum_nat
  simpa only [g, zero_sub, ← outerCutoff_summation_by_parts] using h

/-- Absolute summability of the increments gives the cutoff limit whenever the
first exponent is at least two. -/
theorem tendsto_outerCutoff_of_positive_predecessor (b : Block) (u : List Block) (hb : 0 < b.1) :
    Tendsto (fun N => outerCutoff N (b :: u)) atTop
      (nhds (∑' n, indexFactor b (n + 1) * outerCutoff n u)) := by
  simp_rw [outerCutoff_cons]
  exact ((summable_norm_outerCutoff_increment b u hb).of_norm_bounded
    (fun _ => le_rfl)).hasSum.tendsto_sum_nat

private theorem outerCutoff_converges (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    ∃ L : ℝ, Tendsto (fun N => outerCutoff N u) atTop (nhds L) := by
  cases u with
  | nil => exact ⟨1, by simpa only [outerCutoff_nil] using tendsto_const_nhds⟩
  | cons b u =>
    have h := hu.resolve_left (List.cons_ne_nil b u)
    cases b with
    | mk m s =>
      cases m with
      | zero =>
        cases s with
        | false => exact False.elim (h rfl)
        | true => exact tendsto_outerCutoff_alternating u
      | succ m => exact ⟨_, tendsto_outerCutoff_of_positive_predecessor (m + 1, s) u (by simp)⟩

/-- The value determined by the manuscript's outer cutoff. It is used on the
empty word and on admissible signed words. -/
noncomputable def outerCutoffValue (u : List Block) : ℝ :=
  limUnder atTop (fun N => outerCutoff N u)

theorem tendsto_outerCutoffValue (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    Tendsto (fun N => outerCutoff N u) atTop (nhds (outerCutoffValue u)) := by
  obtain ⟨L, hL⟩ := outerCutoff_converges u hu
  rw [outerCutoffValue, hL.limUnder_eq]
  exact hL

@[simp] theorem outerCutoffValue_nil : outerCutoffValue [] = 1 := by
  unfold outerCutoffValue
  exact (show Tendsto (fun N => outerCutoff N []) atTop (nhds 1) by simp).limUnder_eq

theorem tendsto_list_sum_atTop {α : Type*} (xs : List α) (f : ℕ → α → ℝ) (g : α → ℝ)
    (h : ∀ x ∈ xs, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    Tendsto (fun n => (xs.map (f n)).sum) atTop (nhds ((xs.map g).sum)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x (by simp)).add (ih (fun y hy => h y (by simp [hy])))

/-- For admissible inputs the cutoff limits inherit the finite stuffle identity. -/
theorem outerCutoffValue_stuffle (u v : List Block)
    (hu : AdmissibleBlocks u) (hv : AdmissibleBlocks v) :
    ((stuffle u v).map outerCutoffValue).sum = outerCutoffValue u * outerCutoffValue v := by
  have hl := tendsto_list_sum_atTop (stuffle u v) outerCutoff outerCutoffValue
    (fun t ht => tendsto_outerCutoffValue t (.inr (admissible_stuffle_word u v t hu hv ht)))
  have hr := (tendsto_outerCutoffValue u (.inr hu)).mul (tendsto_outerCutoffValue v (.inr hv))
  simp_rw [outerCutoff_stuffle] at hl
  exact tendsto_nhds_unique hl hr

private theorem mem_orderedPairs_new (N : ℕ) (p : OrderedPairs) :
    p ∈ orderedPairsThrough (N + 1) \ orderedPairsThrough N ↔ p.val.1 = N + 1 := by
  classical
  simp only [Finset.mem_sdiff, mem_orderedPairsThrough]
  omega

private theorem orderedPairs_increment_sum (a b : Block) (N : ℕ) :
    (∑ p ∈ orderedPairsThrough (N + 1) \ orderedPairsThrough N, depthTwoSummand a b p.val) =
      indexFactor a (N + 1) * outerCutoff N [b] := by
  classical
  rw [outerCutoff_cons, Finset.mul_sum]
  simp only [outerCutoff_nil, mul_one]
  symm
  apply Finset.sum_bij (fun j hj => (⟨(N + 1, j + 1), by
    have := Finset.mem_range.mp hj
    constructor <;> dsimp <;> omega⟩ : OrderedPairs))
  · intro j hj
    exact (mem_orderedPairs_new _ _).mpr rfl
  · intro j hj k hk he
    have := congrArg (fun p : OrderedPairs => p.val.2) he
    dsimp at this
    omega
  · intro p hp
    have hm := (mem_orderedPairs_new _ _).mp hp
    have hpos := p.property.1
    have hlt := p.property.2
    refine ⟨p.val.2 - 1, Finset.mem_range.mpr (by omega), Subtype.ext ?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro j hj
    change indexFactor a (N + 1) * indexFactor b (j + 1) = depthTwoSummand a b (N + 1, j + 1)
    simp only [indexFactor, depthTwoSummand]
    rw [mul_div_mul_comm]

/-- At depth two the recursive cutoff sums precisely the pairs with outer index
at most `N`, as in the direct absolute-summability argument. -/
theorem outerCutoff_eq_orderedPairs (a b : Block) (N : ℕ) :
    outerCutoff N [a, b] = ∑ p ∈ orderedPairsThrough N, depthTwoSummand a b p.val := by
  classical
  induction N with
  | zero =>
    rw [outerCutoff_zero_cons]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have h := (mem_orderedPairsThrough _ _).mp hp
    have hlt := p.property.2
    omega
  | succ N ih =>
    have hsub : orderedPairsThrough N ⊆ orderedPairsThrough (N + 1) := by
      intro p hp
      exact (mem_orderedPairsThrough _ _).mpr (((mem_orderedPairsThrough _ _).mp hp).trans (Nat.le_succ N))
    rw [outerCutoff_succ_cons, ih, ← orderedPairs_increment_sum, add_comm]
    exact Finset.sum_sdiff hsub

@[simp] theorem outerCutoffValue_62 (s t : Bool) :
    outerCutoffValue [(5, s), (1, t)] = value62 s t := by
  have h := tendsto_value62_outer_cutoff s t
  have he (N : ℕ) : outerCutoff N [(5, s), (1, t)] =
      ∑ p ∈ orderedPairsThrough N, summand62 s t p.val :=
    outerCutoff_eq_orderedPairs (5, s) (1, t) N
  simp_rw [← he] at h
  exact h.limUnder_eq

private theorem harmonic_power_div_sq_eventually (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (harmonic (n + 1) : ℝ) ^ d / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ d * (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have h := (tendsto_add_atTop_nat 1).eventually
    (harmonic_power_le_eventually d (1 / 2) (by norm_num))
  filter_upwards [h] with n hn
  change (harmonic (n + 1) : ℝ) ^ d ≤ 2 ^ d * (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) at hn
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  apply (div_le_div_of_nonneg_right hn (by positivity)).trans_eq
  rw [mul_div_assoc]
  apply congrArg (fun r : ℝ => (2 : ℝ) ^ d * r)
  calc
    _ = (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by
      exact congrArg (fun y : ℝ => (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / y)
        (Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2).symm
    _ = _ := by rw [← Real.rpow_sub hp]; norm_num

private theorem norm_series_tail_le_of_rpow_bound (f : ℕ → ℝ)
    (hf : Summable (fun n => ‖f n‖)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ C * (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))) :
    ∀ᶠ N : ℕ in atTop,
      ‖(∑' n, f n) - ∑ n ∈ Finset.range N, f n‖ ≤ (2 * C) * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (max 1 K)] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha : AntitoneOn (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) (Set.Ici (N : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono
      (fun _ hx => hNp.trans_le hx)
  have hsum : Summable (fun n : ℕ => (((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))) := by
    have h := (Real.summable_nat_rpow (p := (-(3 / 2) : ℝ))).mpr (by norm_num)
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).2 h
  have htail := AntitoneOn.tsum_comp_add_le_integral N ha
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hNp) (fun _ hx => Real.rpow_nonneg
      (hNp.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hNp] at htail
  have he : -(3 / 2 : ℝ) + 1 = -(1 / 2) := by norm_num
  rw [he] at htail
  have hs : Summable f := hf.of_norm_bounded (fun _ => le_rfl)
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  calc
    _ ≤ ∑' n : ℕ, ‖f (n + N)‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff N).2 hf)
    _ ≤ ∑' n : ℕ, C * (((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
      Summable.tsum_le_tsum (fun n => hK (n + N) (by omega)) ((summable_nat_add_iff N).2 hf)
        (hsum.mul_left C)
    _ ≤ _ := by
      rw [tsum_mul_left]
      calc
        _ ≤ C * (-(N : ℝ) ^ (-(1 / 2) : ℝ) / (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left htail hC
        _ = _ := by ring

private theorem outerCutoff_tail_of_positive_predecessor (b : Block) (u : List Block)
    (hb : 0 < b.1) : ∀ᶠ N : ℕ in atTop,
    ‖outerCutoffValue (b :: u) - outerCutoff N (b :: u)‖ ≤
      (2 * (2 : ℝ) ^ u.length) * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hval : outerCutoffValue (b :: u) = ∑' n, indexFactor b (n + 1) * outerCutoff n u :=
    (tendsto_outerCutoff_of_positive_predecessor b u hb).limUnder_eq
  simp_rw [hval, outerCutoff_cons]
  apply norm_series_tail_le_of_rpow_bound _ (summable_norm_outerCutoff_increment b u hb) _
    (by positivity)
  filter_upwards [harmonic_power_div_sq_eventually u.length] with N hN
  exact (norm_outerCutoff_increment_le_of_positive_predecessor b u hb N).trans hN

private theorem outerCutoff_tail_of_alternating (u : List Block) : ∀ᶠ N : ℕ in atTop,
    ‖outerCutoffValue ((0, true) :: u) - outerCutoff N ((0, true) :: u)‖ ≤
      (5 * (2 : ℝ) ^ u.length) * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  let g (n : ℕ) : ℝ := alternatingPrefix (n + 1) *
    (alternatingAmplitude u (n + 1) - alternatingAmplitude u n)
  have hg (n : ℕ) : ‖g n‖ ≤ ‖alternatingAmplitude u (n + 1) - alternatingAmplitude u n‖ := by
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_alternatingPrefix_le _)
  have hs : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg (summable_norm_alternatingAmplitude_diff u)
  have hf : ∀ᶠ n : ℕ in atTop, ‖g n‖ ≤ (2 * (2 : ℝ) ^ u.length) *
      (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) := by
    filter_upwards [harmonic_power_div_sq_eventually u.length] with n hn
    refine ((hg n).trans (norm_alternatingAmplitude_diff u n)).trans ?_
    rw [add_div, mul_assoc, two_mul]
    exact add_le_add hn hn
  have ht := norm_series_tail_le_of_rpow_bound g hs _ (by positivity) hf
  have he : Tendsto (fun n => alternatingPrefix n * alternatingAmplitude u n) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_alternatingAmplitude_norm u)
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_alternatingPrefix_le _)
  have hval : outerCutoffValue ((0, true) :: u) = -(∑' n, g n) := by
    have h := he.sub (hs.of_norm_bounded (fun _ => le_rfl)).hasSum.tendsto_sum_nat
    simp only [g, zero_sub, ← outerCutoff_summation_by_parts] at h
    exact h.limUnder_eq
  filter_upwards [ht, norm_alternatingAmplitude_le_eventually u] with N ht ha
  rw [hval, outerCutoff_summation_by_parts]
  change ‖-(∑' n, g n) - (alternatingPrefix N * alternatingAmplitude u N -
    ∑ n ∈ Finset.range N, g n)‖ ≤ _
  have hh : -(∑' n, g n) - (alternatingPrefix N * alternatingAmplitude u N -
      ∑ n ∈ Finset.range N, g n) =
      -((∑' n, g n) - ∑ n ∈ Finset.range N, g n) - alternatingPrefix N * alternatingAmplitude u N := by ring
  rw [hh]
  apply (norm_sub_le _ _).trans
  rw [norm_neg, norm_mul]
  calc
    _ ≤ _ := add_le_add ht ((mul_le_of_le_one_left (norm_nonneg _) (norm_alternatingPrefix_le _)).trans ha)
    _ = _ := by ring

/-- The cutoff error has the decay rate used in Appendix A, for every admissible
signed word. Here the eventual comparison uses `N` in place of `N + 1`. -/
theorem outerCutoff_tail (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ‖outerCutoffValue u - outerCutoff N u‖ ≤ C * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  cases u with
  | nil => exact ⟨0, le_rfl, Eventually.of_forall (fun N => by simp)⟩
  | cons b u =>
    have hb := hu.resolve_left (List.cons_ne_nil b u)
    obtain ⟨m, s⟩ := b
    cases m with
    | zero =>
      cases s with
      | false => exact False.elim (hb rfl)
      | true => exact ⟨_, by positivity, outerCutoff_tail_of_alternating u⟩
    | succ m => exact ⟨_, by positivity, outerCutoff_tail_of_positive_predecessor _ u (by simp)⟩

/-- The harmonic cutoff times the cutoff error tends to zero, as required on
the stuffle side of the mixed comparison. -/
theorem tendsto_harmonic_mul_cutoff_error (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    Tendsto (fun n => (harmonic n : ℝ) * (outerCutoff n u - outerCutoffValue u)) atTop (nhds 0) := by
  obtain ⟨C, hC, htail⟩ := outerCutoff_tail u hu
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [mul_zero] using hr.const_mul (2 * C))
  filter_upwards [htail, harmonic_power_le_eventually 1 (1 / 4) (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n ht hh hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH : (0 : ℝ) ≤ harmonic n := by rw [harmonic_real_eq]; positivity
  rw [norm_mul, Real.norm_of_nonneg hH, norm_sub_rev]
  simp only [pow_one] at hh
  calc
    _ ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) * (C * (n : ℝ) ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul hh ht (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hx, show (1 / 4 : ℝ) + -(1 / 2) = -(1 / 4) by ring]

end Zlobin2
