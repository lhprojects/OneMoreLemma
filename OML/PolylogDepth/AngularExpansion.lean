module

public import OML.PolylogDepth.Paths
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Constant terms under the angular deformation of Appendix B

The remainder allowed in (angle) is stable under addition, and under
multiplication by any function of polynomial logarithmic growth. This
justifies taking constant terms even when individual factors diverge.
All expansions in this file use log t on the positive ray.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Polynomial

variable {f g : ℝ → ℂ} {P Q : ℂ[X]} {r s : ℝ → ℝ}

def growth (t : ℝ) : ℝ := 1 + |Real.log t|

def LogBound (r : ℝ → ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ N : ℕ, f =O[𝓝[>] 0] fun t => r t * growth t ^ N

def Expansion (f : ℝ → ℂ) (P : ℂ[X]) : Prop :=
  LogBound Real.sqrt (fun t => f t - P.eval (Real.log t : ℂ))

private theorem growth_ge (t : ℝ) : 1 ≤ growth t := by
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem decay (n : ℕ) :
    Tendsto (fun t => Real.sqrt t * growth t ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hp := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (show -(1/2 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  have ht : Tendsto (fun t => Real.sqrt t * |Real.log t| ^ n) (𝓝[>] 0) (𝓝 0) := by
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.rpow_natCast, Real.rpow_neg (le_of_lt (show 0 < t from ht)),
      div_inv_eq_mul, Real.sqrt_eq_rpow, mul_comm]
  apply IsBigO.trans_tendsto _ ht
  apply IsBigO.of_bound ((2 : ℝ)^n)
  filter_upwards [(tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually
    (eventually_ge_atTop (1 : ℝ))] with t ht
  change 1 ≤ |Real.log t| at ht
  rw [Real.norm_of_nonneg (by unfold growth; positivity), Real.norm_of_nonneg (by positivity)]
  have he : growth t ≤ 2 * |Real.log t| := by unfold growth; linarith
  calc
    _ ≤ Real.sqrt t * (2 * |Real.log t|)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold growth; positivity) he n)
        (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_pow]; ring

private theorem scale_mono (r : ℝ → ℝ) {m n : ℕ} (h : m ≤ n) :
    (fun t => r t * growth t ^ m) =O[𝓝[>] 0] fun t => r t * growth t ^ n := by
  apply isBigO_of_le
  intro t
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg
    (zero_le_one.trans (growth_ge _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (growth_ge _) h) (norm_nonneg _)

theorem LogBound.add (hf : LogBound r f) (hg : LogBound r g) :
    LogBound r (fun t => f t + g t) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨max m n, (hm.trans (scale_mono _ (le_max_left ..))).add
    (hn.trans (scale_mono _ (le_max_right ..)))⟩

theorem LogBound.neg (hf : LogBound r f) : LogBound r (fun t => -f t) := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, hn.neg_left⟩

theorem LogBound.mul (hf : LogBound r f) (hg : LogBound s g) :
    LogBound (fun t => r t * s t) (fun t => f t * g t) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨m+n, (hm.mul hn).congr_right (fun t => by rw [pow_add]; ring)⟩

theorem LogBound.congr (hf : LogBound r f) (he : f =ᶠ[𝓝[>] 0] g) : LogBound r g := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, hn.congr' he EventuallyEq.rfl⟩

theorem LogBound.vanish (hf : LogBound Real.sqrt f) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ := hf
  exact hn.trans_tendsto (decay n)

theorem LogBound.of_limit {c : ℂ} (h : Tendsto f (𝓝[>] 0) (𝓝 c)) : LogBound 1 f := by
  exact ⟨0, by simpa using h.isBigO_one ℝ⟩

theorem LogBound.polynomial (P : ℂ[X]) :
    LogBound 1 (fun t => P.eval (Real.log t : ℂ)) := by
  have h : (fun t => (Real.log t : ℂ)) =O[𝓝[>] 0] growth := by
    apply isBigO_of_le
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg
      (zero_le_one.trans (growth_ge _))]
    exact le_add_of_nonneg_left zero_le_one
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
    exact ⟨n, by simpa only [Pi.one_apply, one_mul, eval_monomial] using
      (h.pow n).const_mul_left a⟩

theorem Expansion.growth_bound (hf : Expansion f P) : LogBound 1 f := by
  have h := (LogBound.of_limit (LogBound.vanish hf)).add (LogBound.polynomial P)
  simpa only [sub_add_cancel] using h

/-- The angular error still tends to zero after multiplication by any
polynomial in the logarithm. -/
theorem Expansion.remainder (hf : Expansion f P) (Q : ℂ[X]) :
    Tendsto (fun t => (f t - P.eval (Real.log t : ℂ)) * Q.eval (Real.log t : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  apply LogBound.vanish
  simpa only [Pi.one_apply, mul_one] using LogBound.mul hf (LogBound.polynomial Q)

theorem Expansion.exact (P : ℂ[X]) : Expansion (fun t => P.eval (Real.log t : ℂ)) P :=
  ⟨0, by simpa only [sub_self] using isBigO_zero (fun t => Real.sqrt t * growth t ^ 0) (𝓝[>] 0)⟩

theorem Expansion.const (c : ℂ) : Expansion (fun _ => c) (C c) := by
  simpa only [eval_C] using Expansion.exact (C c)

theorem Expansion.congr (hf : Expansion f P) (he : f =ᶠ[𝓝[>] 0] g) : Expansion g P :=
  LogBound.congr hf (he.mono fun _ h => by simp only [h])

theorem Expansion.add (hf : Expansion f P) (hg : Expansion g Q) :
    Expansion (fun t => f t + g t) (P+Q) := by
  refine (LogBound.add hf hg).congr (Eventually.of_forall fun t => ?_)
  simp only [eval_add]
  ring

theorem Expansion.neg (hf : Expansion f P) : Expansion (fun t => -f t) (-P) := by
  refine (LogBound.neg hf).congr (Eventually.of_forall fun t => ?_)
  simp only [eval_neg]
  ring

theorem Expansion.sub (hf : Expansion f P) (hg : Expansion g Q) :
    Expansion (fun t => f t - g t) (P-Q) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Expansion.mul (hf : Expansion f P) (hg : Expansion g Q) :
    Expansion (fun t => f t * g t) (P*Q) := by
  have h₁ : LogBound Real.sqrt (fun t => (f t - P.eval (Real.log t : ℂ)) * g t) := by
    simpa only [Pi.one_apply, mul_one] using LogBound.mul hf hg.growth_bound
  have h₂ : LogBound Real.sqrt (fun t => P.eval (Real.log t : ℂ) * (g t - Q.eval (Real.log t : ℂ))) := by
    simpa only [Pi.one_apply, one_mul] using LogBound.mul (LogBound.polynomial P) hg
  refine (h₁.add h₂).congr (Eventually.of_forall fun t => ?_)
  simp only [eval_mul]
  ring

theorem Expansion.sum {ι : Type*} (S : Finset ι) {x : ι → ℝ → ℂ} {p : ι → ℂ[X]}
    (h : ∀ i ∈ S, Expansion (x i) (p i)) :
    Expansion (fun t => ∑ i ∈ S, x i t) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Expansion.const 0
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Expansion.prod {ι : Type*} (S : Finset ι) {x : ι → ℝ → ℂ} {p : ι → ℂ[X]}
    (h : ∀ i ∈ S, Expansion (x i) (p i)) :
    Expansion (fun t => ∏ i ∈ S, x i t) (∏ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Expansion.const 1
  | @insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The entire logarithmic polynomial is unique. -/
theorem Expansion.unique (hf : Expansion f P) (hg : Expansion f Q) : P = Q := by
  have ht : Tendsto (fun t => (P-Q).eval (Real.log t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero, sub_sub_sub_cancel_left, eval_sub] using
      (LogBound.vanish hg).sub (LogBound.vanish hf)
  have he : (P-Q).degree ≤ 0 := by
    by_contra! h
    have hu := (P-Q).tendsto_norm_atTop h (z := fun t => (Real.log t : ℂ))
      (l := 𝓝[>] 0) (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, Function.comp_def] using
          tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    exact not_tendsto_nhds_of_tendsto_atTop hu _ ht.norm
  have hr := Polynomial.eq_C_of_degree_le_zero he
  rw [hr] at ht
  simp only [eval_C, tendsto_const_nhds_iff] at ht
  exact sub_eq_zero.mp (hr.trans (by rw [ht, map_zero]))

/-- An identity on the perturbed arguments descends to an identity
between the constant coefficients. -/
theorem Expansion.constant_eq (hf : Expansion f P) (hg : Expansion g Q)
    (h : f =ᶠ[𝓝[>] 0] g) : P.eval 0 = Q.eval 0 :=
  congrArg (eval 0) ((hf.congr h).unique hg)

end PolylogDepth.Angular
