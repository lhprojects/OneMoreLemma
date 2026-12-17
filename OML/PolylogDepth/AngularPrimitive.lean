module

public import OML.PolylogDepth.AngularExpansion
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integrating the residue and regular parts of a form

If t f'(t) has an angular expansion, integrating its logarithmic
polynomial increases the degree by at most one. For the residual
term we use a majorant proportional to √t (1 − log t)ⁿ. This keeps
the full exponent 1/2 in the remainder.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set Polynomial

variable {f f' : ℝ → ℂ} {n : ℕ} {t A : ℝ}

private def majorant (A : ℝ) (n : ℕ) (t : ℝ) : ℝ := 4*A * (Real.sqrt t * growth t^n)

private def majorantSlope (A : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  4*A * (growth t^n / 2 - n * growth t^(n-1)) / Real.sqrt t

private theorem majorant_deriv (A : ℝ) (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (majorant A n) (majorantSlope A n t) t := by
  have h : HasDerivAt growth (-t⁻¹) t := by
    refine ((Real.hasDerivAt_log ht.1.ne').const_sub 1).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [growth, abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le), sub_eq_add_neg]
  have ht0 := ht.1.ne'
  have hs := Real.sqrt_pos.mpr ht.1
  unfold majorant majorantSlope
  convert ((Real.hasDerivAt_sqrt ht.1.ne').fun_mul (h.fun_pow n)).const_mul (4*A) using 1
  field_simp
  rw [Real.sq_sqrt ht.1.le]
  ring

private theorem majorant_lower (hA : 0 < A) (ht : 0 < t) (hn : 4 * (n : ℝ) ≤ growth t) :
    A * (Real.sqrt t * growth t ^ n) ≤ t * majorantSlope A n t := by
  have hg : 0 ≤ growth t := by unfold growth; positivity
  have h : 4 * (n : ℝ) * growth t ^ (n-1) ≤ growth t^n := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ']
      exact mul_le_mul_of_nonneg_right hn (pow_nonneg hg _)
  have he : t * majorantSlope A n t =
      A * Real.sqrt t * (2 * growth t^n - 4*n * growth t^(n-1)) := by
    have hs := Real.sqrt_pos.mpr ht
    unfold majorantSlope
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem local_difference {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ B a)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t)
    (hle : ∀ t ∈ Icc a b, ‖f' t‖ ≤ B' t) : ‖f b - f a‖ ≤ B b := by
  have h (x) (hx : x ∈ Icc a b) := (hf x hx).sub_const (f a)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simpa using ha)
    (fun x hx => (hb x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hb x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hle x (Ico_subset_Icc_self hx)) (right_mem_Icc.mpr hab)

private theorem limit_of_difference {B : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : Tendsto B (𝓝[>] 0) (𝓝 0))
    (h : ∀ b ∈ Ioo 0 δ, ∀ a ∈ Ioo 0 b, ‖f b - f a‖ ≤ B b) :
    ∃ c : ℂ, ∀ᶠ t in 𝓝[>] 0, ‖f t - c‖ ≤ B t := by
  have hc : Cauchy (Filter.map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    let s := {t | t ∈ Ioo 0 δ ∧ B t < ε}
    have hs : s ∈ 𝓝[>] 0 := inter_mem (Ioo_mem_nhdsGT hδ) (hB.eventually_lt_const hε)
    refine ⟨f '' s, image_mem_map hs, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [dist_comm, dist_eq_norm]
      exact (h y hy.1 x ⟨hx.1.1, hxy⟩).trans_lt hy.2
    · rwa [dist_self]
    rw [dist_eq_norm]
    exact (h x hx.1 y ⟨hy.1.1, hyx⟩).trans_lt hx.2
  obtain ⟨c, hc⟩ := CompleteSpace.complete hc
  change Tendsto f (𝓝[>] 0) (𝓝 c) at hc
  refine ⟨c, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  apply le_of_tendsto (hc.const_sub (f t)).norm
  filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
  exact h t ht u hu

theorem primitive_error (hf : ∀ᶠ t in 𝓝[>] 0, HasDerivAt f (f' t) t)
    (he : LogBound Real.sqrt (fun t => (t : ℂ) * f' t)) :
    ∃ c : ℂ, LogBound Real.sqrt (fun t => f t - c) := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨A, hA, ha⟩ := hn.exists_pos
  have hh : ∀ᶠ t in 𝓝[>] 0, 4 * (n : ℝ) ≤ growth t := by
    filter_upwards [(tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually
      (eventually_ge_atTop (4 * (n : ℝ)))] with x hx
    exact hx.trans (le_add_of_nonneg_left zero_le_one)
  have h : ∀ᶠ t in 𝓝[>] 0, HasDerivAt f (f' t) t ∧
      HasDerivAt (majorant A n) (majorantSlope A n t) t ∧ ‖f' t‖ ≤ majorantSlope A n t := by
    filter_upwards [hf, ha.bound, hh, Ioo_mem_nhdsGT zero_lt_one] with t ht ht₁ ht₂ ht₃
    refine ⟨ht, majorant_deriv A n ht₃, le_of_mul_le_mul_left ?_ ht₃.1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₃.1.le,
      Real.norm_of_nonneg (by unfold growth; positivity)] at ht₁
    exact ht₁.trans (majorant_lower hA ht₃.1 ht₂)
  obtain ⟨δ, hδ, hloc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hB : Tendsto (majorant A n) (𝓝[>] 0) (𝓝 0) := by
    unfold majorant
    simpa only [mul_zero] using (decay n).const_mul (4*A)
  have hd (b : ℝ) (hb : b ∈ Ioo 0 δ) (a : ℝ) (ha : a ∈ Ioo 0 b) :
      ‖f b - f a‖ ≤ majorant A n b := by
    have ht (x : ℝ) (hx : x ∈ Icc a b) := hloc (show x ∈ Ioo 0 δ from
      ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩)
    exact local_difference ha.2.le (by unfold majorant growth; positivity)
      (fun x hx => (ht x hx).1) (fun x hx => (ht x hx).2.1) (fun x hx => (ht x hx).2.2)
  obtain ⟨c, hc⟩ := limit_of_difference hδ hB hd
  refine ⟨c, n, IsBigO.of_bound (4*A) ?_⟩
  filter_upwards [hc] with t ht
  rw [Real.norm_of_nonneg (by unfold growth; positivity)]
  exact ht

private theorem poly_primitive (P : ℂ[X]) : ∃ Q : ℂ[X], derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨S, rfl⟩ := hp
    obtain ⟨T, rfl⟩ := hq
    exact ⟨S+T, map_add ..⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / ((n : ℂ)+1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

/-- Integrating one more letter adds the constant of integration and
integrates the polynomial in log t. -/
theorem primitive_expansion {P : ℂ[X]}
    (hf : ∀ᶠ t in 𝓝[>] 0, HasDerivAt f (f' t) t)
    (he : Expansion (fun t => (t : ℂ) * f' t) P) :
    ∃ Q : ℂ[X], derivative Q = P ∧ Q.natDegree ≤ P.natDegree + 1 ∧ Expansion f Q := by
  obtain ⟨Q, hQ⟩ := poly_primitive P
  let g (t : ℝ) := f t - Q.eval (Real.log t : ℂ)
  let g' (t : ℝ) := f' t - P.eval (Real.log t : ℂ) * (t : ℂ)⁻¹
  have hg : ∀ᶠ t in 𝓝[>] 0, HasDerivAt g (g' t) t := by
    filter_upwards [hf, self_mem_nhdsWithin] with t ht ht'
    have h := (Q.hasDerivAt (Real.log t : ℂ)).comp t
      (Real.hasDerivAt_log (show 0 < t from ht').ne').ofReal_comp
    rw [hQ, Complex.ofReal_inv] at h
    exact ht.fun_sub h
  have hb : LogBound Real.sqrt (fun t => (t : ℂ) * g' t) := by
    apply LogBound.congr he
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
    unfold g'
    field_simp
  obtain ⟨c, hc⟩ := primitive_error hg hb
  refine ⟨Q + C c, by rw [map_add, derivative_C, add_zero, hQ], ?_, ?_⟩
  · rw [← hQ, natDegree_derivative]
    exact (natDegree_add_le _ _).trans (by rw [natDegree_C]; omega)
  refine hc.congr (Eventually.of_forall fun t => ?_)
  simp only [g, eval_add, eval_C, ← sub_sub]

end PolylogDepth.Angular
