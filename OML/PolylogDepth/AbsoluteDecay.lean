module

public import OML.PolylogDepth.Logarithms
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Exponentially accurate constant terms on the endpoint rays

The logarithmic parameter is t with cutoff exp(-t). A positive decay
rate, which may decrease under multiplication, suffices for extracting
constant terms after shuffling and composing paths.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Asymptotics Filter Topology Polynomial Set

def Fast (f : ℝ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ f =O[atTop] fun t => Real.exp (-(c*t))

def Accurate (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ P : ℂ[X], P.eval 0 = z ∧ Fast fun t => f t - P.eval (t : ℂ)

variable {f g : ℝ → ℂ} {z y : ℂ}

theorem Fast.zero : Fast (fun _ => 0) := ⟨1, zero_lt_one, isBigO_zero _ _⟩

theorem Fast.congr (h : Fast f) (he : f =ᶠ[atTop] g) : Fast g := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.congr' he .rfl⟩

theorem Fast.vanish (h : Fast f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := h
  exact h.trans_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id))

private theorem rate_mono {a b : ℝ} (hab : a ≤ b) :
    (fun t => Real.exp (-(b*t))) =O[atTop] fun t => Real.exp (-(a*t)) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hab ht

theorem Fast.add (hf : Fast f) (hg : Fast g) : Fast (fun t => f t + g t) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hg⟩ := hg
  exact ⟨min c d, lt_min hc hd,
    (hf.trans (rate_mono (min_le_left _ _))).add (hg.trans (rate_mono (min_le_right _ _)))⟩

theorem Fast.mul (hf : Fast f) (hg : Fast g) : Fast (fun t => f t * g t) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hg⟩ := hg
  refine ⟨c+d, add_pos hc hd, (hf.mul hg).congr' .rfl ?_⟩
  exact .of_forall fun t => by simp only [← Real.exp_add, add_mul, neg_add]

theorem Fast.poly (hf : Fast f) (P : ℂ[X]) : Fast (fun t => f t * P.eval (t : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh => simpa only [eval_add, mul_add] using ih.add jh
  | monomial n a =>
    obtain ⟨c, hc, hf⟩ := hf
    have hh : (fun t : ℝ => (t : ℂ)^n) =O[atTop] fun t => Real.exp (c/2*t) := by
      apply IsBigO.of_norm_left
      simpa only [norm_pow, Complex.norm_real] using
        (isLittleO_pow_exp_pos_mul_atTop n (half_pos hc)).isBigO.norm_left
    refine ⟨c/2, half_pos hc, (hf.mul (hh.const_mul_left a)).congr' ?_ ?_⟩
    · exact .of_forall fun t => by simp only [eval_monomial]
    · exact .of_forall fun t => by simp only [← Real.exp_add]; congr 1; ring

theorem Accurate.const (a : ℂ) : Accurate (fun _ => a) a :=
  ⟨C a, eval_C, by simpa using Fast.zero⟩

theorem Accurate.congr (hf : Accurate f z) (he : f =ᶠ[atTop] g) : Accurate g z := by
  obtain ⟨P, hp, hf⟩ := hf
  exact ⟨P, hp, hf.congr (he.mono fun t h => by simp only [h])⟩

theorem Accurate.add (hf : Accurate f z) (hg : Accurate g y) :
    Accurate (fun t => f t + g t) (z+y) := by
  obtain ⟨P, rfl, hf⟩ := hf
  obtain ⟨Q, rfl, hg⟩ := hg
  exact ⟨P+Q, eval_add, (hf.add hg).congr (.of_forall fun t => by simp only [eval_add]; ring)⟩

theorem Accurate.sub (hf : Accurate f z) (hg : Accurate g y) :
    Accurate (fun t => f t - g t) (z-y) := by
  obtain ⟨P, rfl, hf⟩ := hf
  obtain ⟨Q, rfl, d, hd, hg⟩ := hg
  have hn : Fast (fun t => -(g t - Q.eval (t : ℂ))) := ⟨_, hd, hg.neg_left⟩
  exact ⟨P-Q, eval_sub _ _ _, (hf.add hn).congr (.of_forall fun t => by simp only [eval_sub]; ring)⟩

theorem Accurate.mul (hf : Accurate f z) (hg : Accurate g y) :
    Accurate (fun t => f t * g t) (z*y) := by
  obtain ⟨P, rfl, hf⟩ := hf
  obtain ⟨Q, rfl, hg⟩ := hg
  refine ⟨P*Q, eval_mul, (((hf.mul hg).add (hf.poly Q)).add (hg.poly P)).congr ?_⟩
  exact .of_forall fun t => by simp only [eval_mul]; ring

private theorem parts (P : ℂ[X]) :
    ∃ R I : ℝ[X], ∀ t : ℝ, (P.eval (t : ℂ)).re = R.eval t ∧ (P.eval (t : ℂ)).im = I.eval t := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨R, I, h⟩ := ih
    obtain ⟨S, J, k⟩ := jh
    exact ⟨R+S, I+J, fun t => by simp [(h t).1, (h t).2, (k t).1, (k t).2]⟩
  | monomial n a =>
    exact ⟨monomial n a.re, monomial n a.im, fun t => by simp [← Complex.ofReal_pow]⟩

theorem Accurate.constant (h : Accurate f z) : LogConstant f z := by
  obtain ⟨P, rfl, h⟩ := h
  obtain ⟨R, I, he⟩ := parts P
  refine ⟨⟨R, by simpa using (he 0).1.symm, ?_⟩, ⟨I, by simpa using (he 0).2.symm, ?_⟩⟩
  · simpa only [Function.comp_def, Complex.sub_re, Complex.zero_re, fun t => (he t).1] using
      (Complex.continuous_re.continuousAt.tendsto.comp h.vanish)
  · simpa only [Function.comp_def, Complex.sub_im, Complex.zero_im, fun t => (he t).2] using
      (Complex.continuous_im.continuousAt.tendsto.comp h.vanish)

theorem Accurate.unique (hf : Accurate f z) (hg : Accurate f y) : z = y :=
  hf.constant.unique hg.constant

theorem Fast.primitive (hg : Fast g) (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t) :
    ∃ b : ℂ, Fast fun t => f t - b := by
  obtain ⟨c, hc, hg⟩ := hg
  obtain ⟨K, hK, hb⟩ := hg.exists_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hd.and hb.bound)
  let r (t : ℝ) := K / c * Real.exp (-(c*t))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hu := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_id (α := ℝ) (x := atTop)))
    simpa [r, Function.comp_def] using hu.const_mul (K/c)
  have he (a b : ℝ) (ha : M ≤ a) (hab : a ≤ b) : dist (f b) (f a) ≤ r a := by
    have hd' (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun x => f x - f a) (g t) t :=
      (hM t (ha.trans ht.1)).1.sub_const _
    have hb' (t : ℝ) : HasDerivAt (fun x => r a - r x) (K * Real.exp (-(c*t))) t := by
      convert (((((hasDerivAt_id' t).const_mul c).neg).exp).const_mul (K/c)).const_sub (r a)
        using 1
      simp only [Pi.neg_apply, mul_one]
      field_simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x hx => (hd' x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd' x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp) hb' (fun x hx => by
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using (hM x (ha.trans hx.1)).2)
      (right_mem_Icc.mpr hab)
    rw [dist_eq_norm]
    exact h.trans (sub_le_self _ (by unfold r; positivity))
  have hC : CauchySeq f := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨a, ha, he'⟩ := ((eventually_ge_atTop M).and (hr.eventually_lt_const hε)).exists
    exact ⟨a, fun b hab => (he a b ha hab).trans_lt he'⟩
  obtain ⟨b, hb'⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨b, c, hc, IsBigO.of_bound (K/c) ?_⟩
  filter_upwards [eventually_ge_atTop M] with a ha
  have hh := le_of_tendsto (hb'.dist (tendsto_const_nhds (x := f a)))
    ((eventually_ge_atTop a).mono fun x hx => he a x ha hx)
  rw [dist_comm, dist_eq_norm] at hh
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem antiderivative (P : ℂ[X]) : ∃ Q : ℂ[X], derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨R, rfl⟩ := ih
    obtain ⟨S, rfl⟩ := jh
    exact ⟨R+S, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / (↑(n+1) : ℂ)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

theorem Accurate.primitive (hg : Accurate g z) (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t) :
    ∃ b, Accurate f b := by
  obtain ⟨P, _, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := antiderivative P
  have he : ∀ᶠ t in atTop, HasDerivAt (fun x => f x - Q.eval (x : ℂ))
      (g t - P.eval (t : ℂ)) t := by
    filter_upwards [hd] with t ht
    rw [← hQ]
    exact ht.sub ((Q.hasDerivAt (t : ℂ)).comp_ofReal)
  obtain ⟨b, hb⟩ := hP.primitive he
  refine ⟨_, Q + C b, rfl, hb.congr ?_⟩
  exact .of_forall fun t => by simp only [eval_add, eval_C, sub_add_eq_sub_sub]

end PolylogDepth.Absolute
