import OML.EulerFibonacci.FixedIntegral

/-! # The differential equation for fixed words with regularized lower endpoint -/

namespace EulerFibonacci

noncomputable section

open Filter Set Topology intervalIntegral
open scoped Interval
open PolylogDepth PolylogDepth.Absolute PolylogDepth.Ordinary PolylogDepth.Radial
open PolylogDepth.Logarithms

private theorem interval_deriv (x : ℝ) :
    ∀ᶠ y in 𝓝 x, HasDerivAt intervalPath.γ 1 y := by
  filter_upwards with y
  change HasDerivAt (line 1) 1 y
  have h : line 1 = fun t : ℝ => (t : ℂ) := by funext t; simp [line]
  rw [h]
  exact (hasDerivAt_id' y).ofReal_comp

/-- On the real segment, the constant term at the lower endpoint commutes
with taking the primitive of a separated cutoff kernel. The separated kernel
is the one obtained from splitting the cutoff integral at the interior base. -/
private theorem separated_initial_primitive {F : Kernel} (hF : Separated intervalPath F)
    (a : Option Pole) (ha : intervalPath.allows [a]) :
    ∃ f G : ℝ → ℂ,
      (∀ x, Inside x → Accurate (fun t => F (Real.exp (-t)) x) (f x)) ∧
      (∀ x, Inside x → Accurate
        (fun t => Absolute.prepend intervalPath a F (Real.exp (-t)) x) (G x)) ∧
      (∀ x, Inside x → HasDerivAt G (1 / ((x : ℂ) - letterPole a) * f x) x) := by
  induction hF with
  | basic b w k hb hw =>
    have haw := cons_allows ha hw
    obtain ⟨j, hj⟩ := raw_accurate haw (source_ray intervalPath)
    let driver := raw intervalPath.γ (1 / 2) (a :: w)
    refine ⟨fun x => k * raw intervalPath.γ (1 / 2) w x,
      fun x => k * driver x - k * j, ?_, ?_, ?_⟩
    · intro x _
      exact hb.mul (Accurate.const _)
    · intro x hx
      have h := (hb.mul (Accurate.const (driver x))).sub (hb.mul hj)
      refine h.congr ?_
      filter_upwards [near_source] with t ht
      let u := Real.exp (-t)
      have hs : (∫ r in u..x, form intervalPath (letterPole a) r *
          raw intervalPath.γ (1 / 2) w r) = driver x - driver u :=
        eq_sub_of_add_eq' (integral_add_adjacent_intervals
          (raw_integrable haw half_interior ht half_interior)
          (raw_integrable haw ht hx half_interior))
      change b u * driver x - b u * driver u =
        ∫ r in u..x, form intervalPath (letterPole a) r * (b u *
          raw intervalPath.γ (1 / 2) w r)
      rw [← mul_sub, ← hs, ← integral_const_mul]
      apply integral_congr
      intro r _
      exact mul_left_comm _ _ _
    · intro x hx
      have h := ((raw_derivative haw half_interior hx (interval_deriv x)).const_mul k).sub_const (k * j)
      convert! h using 1
      simp only [intervalPath, unitPath, line, one_mul]
      ring
  | sub hG hH ihG ihH =>
    obtain ⟨f, G, hf, hG', hdG⟩ := ihG
    obtain ⟨g, H, hg, hH', hdH⟩ := ihH
    refine ⟨fun x => f x - g x, fun x => G x - H x, ?_, ?_, ?_⟩
    · intro x hx
      exact (hf x hx).sub (hg x hx)
    · intro x hx
      refine ((hG' x hx).sub (hH' x hx)).congr ?_
      filter_upwards [near_source] with t ht
      simp only [Absolute.prepend, mul_sub,
        intervalIntegral.integral_sub (hG.integrable ha ht hx) (hH.integrable ha ht hx)]
    · intro x hx
      change HasDerivAt (G - H) _ x
      rw [mul_sub]
      exact (hdG x hx).sub (hdH x hx)
  | congr _ he ih =>
    obtain ⟨f, G, hf, hG', hdG⟩ := ih
    refine ⟨f, G, ?_, ?_, hdG⟩
    · intro x hx
      exact (hf x hx).congr (near_source.mono fun t ht => he _ _ ht hx)
    · intro x hx
      refine (hG' x hx).congr ?_
      filter_upwards [near_source] with t ht
      unfold Absolute.prepend
      apply integral_congr
      intro r hr
      have hir := ordConnected_Ioo.uIcc_subset ht hx hr
      simp only [he _ _ ht hir]

/-- At every interior point the derivative removes the outermost letter,
with the kernel of that letter multiplying the shorter fixed integral. -/
theorem hasDerivAt_fixedInteriorComplex (a : DeletionPoint) (w : List DeletionPoint)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fixedInteriorComplex (a :: w))
      (1 / ((x : ℂ) - letterPole (fixedLetter a)) * fixedInteriorComplex w x) x := by
  obtain ⟨f, G, hf, hg, hd⟩ := separated_initial_primitive (separated_raw (fixedWord_allows w))
    _ (fixedWord_allows [a])
  have he (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : G y = fixedInteriorComplex (a :: w) y := by
    exact (hg y hy).unique (fixedInterior_accurate (a :: w) hy)
  have he' : fixedInteriorComplex (a :: w) =ᶠ[𝓝 x] G := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (he y hy).symm
  have hf' : f x = fixedInteriorComplex w x :=
    (hf x hx).unique (fixedInterior_accurate w hx)
  have h := (hd x hx).congr_of_eventuallyEq he'
  rwa [hf'] at h

theorem hasDerivAt_fixedInterior (a : DeletionPoint) (w : List DeletionPoint)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fixedInterior (a :: w)) ((x - fixedPole a)⁻¹ * fixedInterior w x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_fixedInteriorComplex a w hx)
  change HasDerivAt (fixedInterior (a :: w))
    ((1 / ((x : ℂ) - letterPole (fixedLetter a)) * fixedInteriorComplex w x).re) x at h
  simpa only [fixedInterior, fixedLetter_coordinates, ← Complex.ofReal_sub, one_div,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

theorem fixedInterior_nil {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    fixedInterior [] x = 1 := by
  have h : fixedInteriorComplex [] x = 1 :=
    (fixedInterior_accurate [] hx).unique (Accurate.const 1)
  simp [fixedInterior, h]

end

end EulerFibonacci
