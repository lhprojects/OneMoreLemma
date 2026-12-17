module

public import OML.MultiplePolylogarithms.RadialSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Termwise integration of the radial series

Expansion of the first nonzero pole inserts a new positive gap. An X
letter changes only the first exponent. In either case integration gives
exactly one additional factor of the reciprocal of the largest index.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Radial
open Filter Finset Topology MeasureTheory
variable {d : ℕ}

theorem series_nil (s : Fin 0 → ℕ) (q : Fin 0 → ℂ) (r : ℝ) : series s q r = 1 := by
  let m₀ : Chain 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  rw [series, tsum_eq_single m₀ (fun m h => (h (Subsingleton.elim ..)).elim)]
  simp [coeff]

theorem coeff_inc (s : Fin d → ℕ) (q : Fin (d+1) → ℂ) (k : ℕ) (m : Chain (d+1)) :
    coeff (Fin.cons (k+1) s) q m = coeff (Fin.cons k s) q m / height m := by
  unfold coeff
  rw [Fin.prod_univ_succ (fun i => (index m i : ℂ) ^
    (Fin.cons (k+1) s : Fin (d+1) → ℕ) i), Fin.prod_univ_succ (fun i => (index m i : ℂ) ^
    (Fin.cons k s : Fin (d+1) → ℕ) i)]
  simp only [Fin.cons_zero, Fin.cons_succ, pow_succ, height_succ,
    div_div]
  ring

private theorem integral_monomial (a : ℂ) (r : ℝ) (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..r, a * (x : ℂ)^(n-1)) = a / n * (r : ℂ)^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [intervalIntegral.integral_const_mul, Nat.succ_sub_one]
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring

private theorem compute_integral {r : ℝ} (hr : 0 < r)
    (s : Fin d → ℕ) (q : Fin (d+1) → ℂ) (k : ℕ)
    (hsum : Summable fun m => coeff (Fin.cons k s) q m * (r : ℂ)^height m) (f : ℝ → ℂ)
    (hf : ∀ x ∈ Set.Ioc 0 r, HasSum
      (fun m => coeff (Fin.cons k s) q m * (x : ℂ)^(height m-1)) (f x)) :
    (∫ x in (0 : ℝ)..r, f x) = series (Fin.cons (k+1) s) q r := by
  let F (m : Chain (d+1)) (x : ℝ) := coeff (Fin.cons k s) q m * (x : ℂ)^(height m-1)
  have hp (m : Chain (d+1)) : 0 < height m := Nat.succ_pos _
  have bound (m : Chain (d+1)) (x : ℝ) (hx : x ∈ Set.Ioc 0 r) :
      ‖F m x‖ ≤ ‖coeff (Fin.cons k s) q m * (r : ℂ)^height m‖ / r := by
    change ‖coeff _ _ m * (x : ℂ)^(height m-1)‖ ≤ _
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le,
      Real.norm_of_nonneg hr.le, mul_div_assoc]
    have he : r ^ height m = r ^ (height m - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (hp m)]
    rw [he, mul_div_cancel_right₀ _ hr.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 _) (norm_nonneg _)
  have hint : HasSum (fun m => ∫ x in (0 : ℝ)..r, F m x) (∫ x in (0 : ℝ)..r, f x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun (m : Chain (d+1)) (_ : ℝ) => ‖coeff (Fin.cons k s) q m * (r : ℂ)^height m‖ / r)
      (fun m => (show Continuous (F m) by unfold F; fun_prop).aestronglyMeasurable)
    · intro m
      exact .of_forall fun x hx => bound m x (by rwa [Set.uIoc_of_le hr.le] at hx)
    · exact .of_forall fun _ _ => hsum.norm.div_const r
    · exact intervalIntegrable_const
    · exact .of_forall fun x hx => hf x (by rwa [Set.uIoc_of_le hr.le] at hx)
  rw [← hint.tsum_eq, series]
  refine tsum_congr fun m => ?_
  unfold F
  rw [integral_monomial _ _ _ (hp m), coeff_inc]

private theorem integral_X_of {r : ℝ} (hr : 0 < r)
    (s : Fin d → ℕ) (q : Fin (d+1) → ℂ) (k : ℕ)
    (hsum : ∀ x ∈ Set.Ioc 0 r, Summable fun m =>
      coeff (Fin.cons k s) q m * (x : ℂ)^height m) :
    (∫ x in (0 : ℝ)..r, (x : ℂ)⁻¹ * series (Fin.cons k s) q x) =
      series (Fin.cons (k+1) s) q r := by
  apply compute_integral hr s q k (hsum r ⟨hr, le_rfl⟩)
  intro x hx
  refine ((hsum x hx).hasSum.mul_left (x : ℂ)⁻¹).congr_fun fun m => ?_
  have h : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have he : (x : ℂ) ^ height m = (x : ℂ)^(height m - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel (show 0 < height m from Nat.succ_pos _)]
  rw [he]
  field_simp

/-- Pulling back dt/t divides the radial series by its real parameter. -/
theorem integral_X {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (s : Fin d → ℕ) (q : Fin (d+1) → ℂ) (k : ℕ) (hq : ∀ i, ‖q i‖ ≤ 1) :
    (∫ x in (0 : ℝ)..r, (x : ℂ)⁻¹ * series (Fin.cons k s) q x) =
      series (Fin.cons (k+1) s) q r :=
  integral_X_of hr s q k fun _ hx =>
    summable_series (Fin.cons k s) hq hx.1.le (hx.2.trans_lt hr')

private theorem summable_series_closed (s : Fin d → ℕ) {q : Fin d → ℂ}
    (hq : ∀ i, ‖q i‖ < 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Summable fun m => coeff s q m * (r : ℂ)^height m := by
  have hg := summable_product (fun i n => ‖q i‖ ^ n)
    (fun _ _ => by positivity) (fun i => summable_geometric_of_lt_one (norm_nonneg _) (hq i))
  refine (hg.comp_injective gap_injective).of_norm_bounded fun m => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr hr')).trans ?_
  rw [coeff, norm_div, norm_prod, norm_prod]
  simp only [norm_pow, Complex.norm_natCast]
  exact div_le_self (by positivity)
    (one_le_prod₀ fun i _ => one_le_pow₀ (index_one_le m i))

theorem integral_X_closed {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (s : Fin d → ℕ) (q : Fin (d+1) → ℂ) (k : ℕ) (hq : ∀ i, ‖q i‖ < 1) :
    (∫ x in (0 : ℝ)..r, (x : ℂ)⁻¹ * series (Fin.cons k s) q x) =
      series (Fin.cons (k+1) s) q r :=
  integral_X_of hr s q k fun _ hx =>
    summable_series_closed (Fin.cons k s) hq hx.1.le (hx.2.trans hr')

theorem norm_mul_lt {c : ℂ} (hc : ‖c‖ ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ‖c * (x : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact (mul_le_of_le_one_left hx hc).trans_lt hx'

private theorem integral_Y_of {r : ℝ} (hr : 0 < r)
    (s : Fin d → ℕ) (q : Fin d → ℂ) (c : ℂ)
    (hgeom : ∀ x ∈ Set.Ioc 0 r, ‖c * (x : ℂ)‖ < 1)
    (hsum : ∀ x ∈ Set.Ioc 0 r, Summable fun m => coeff s q m * (x : ℂ)^height m)
    (htop : Summable fun m => coeff (Fin.cons 0 s) (Fin.cons c q) m * (r : ℂ)^height m) :
    (∫ x in (0 : ℝ)..r, c * (1 - c * (x : ℂ))⁻¹ * series s q x) =
      series (Fin.cons 1 s) (Fin.cons c q) r := by
  apply compute_integral hr s _ 0 htop
  intro x hx
  have hg := (hasSum_geometric_of_norm_lt_one (hgeom x hx)).mul_left c
  have ht := hsum x hx
  have hp := hg.mul ht.hasSum (hg.summable.norm.mul_norm ht.norm).of_norm
  apply (splitGap d).hasSum_iff.mp
  apply hp.congr_fun
  rintro ⟨h, m⟩
  change coeff (Fin.cons 0 s) (Fin.cons c q) (prepend h m) *
    (x : ℂ)^(height (prepend h m)-1) = c * (c * (x : ℂ))^h * (coeff s q m * (x : ℂ)^height m)
  rw [coeff_prepend, height_prepend, Nat.add_sub_cancel, pow_zero, div_one, mul_pow, pow_add, pow_succ]
  ring

/-- The nonzero residue form has an extra minus sign. Its geometric
expansion creates the first index, with first denominator exponent one. -/
theorem integral_Y {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (s : Fin d → ℕ) (q : Fin d → ℂ) (c : ℂ) (hq : ∀ i, ‖q i‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    (∫ x in (0 : ℝ)..r, c * (1 - c * (x : ℂ))⁻¹ * series s q x) =
      series (Fin.cons 1 s) (Fin.cons c q) r := by
  apply integral_Y_of hr s q c
    (fun _ hx => norm_mul_lt hc hx.1.le (hx.2.trans_lt hr'))
    (fun _ hx => summable_series s hq hx.1.le (hx.2.trans_lt hr'))
  apply summable_series _ _ hr.le hr'
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hc
  · simpa using hq j

theorem integral_Y_closed {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (s : Fin d → ℕ) (q : Fin d → ℂ) (c : ℂ) (hq : ∀ i, ‖q i‖ < 1) (hc : ‖c‖ < 1) :
    (∫ x in (0 : ℝ)..r, c * (1 - c * (x : ℂ))⁻¹ * series s q x) =
      series (Fin.cons 1 s) (Fin.cons c q) r := by
  refine integral_Y_of hr s q c ?_ (fun _ hx =>
    summable_series_closed s hq hx.1.le (hx.2.trans hr')) ?_
  · intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_right (norm_nonneg c) (hx.2.trans hr')).trans_lt hc
  · apply summable_series_closed _ _ hr.le hr'
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hc
    · simpa using hq j

end PolylogDepth.Radial
