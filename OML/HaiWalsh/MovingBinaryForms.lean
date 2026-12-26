import OML.HaiWalsh.Applications

/-! The two moving-form inputs use the same coefficient-uniform estimate. -/

namespace HaiWalsh

open Polynomial Real

/-- The rational specialization of Theorem B at an integral parameter, for
squarefree primitive forms marked at infinity. -/
def RationalMovingBinaryFormEstimate : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ SquarefreeMovingEstimate r η C

/-- An integral counterexample with the coefficient cost at scale `N`.
These are the initial inequalities of the contradiction proof of Theorem B. -/
structure MovingFormCounterexample (r : ℕ) (η N : ℝ) (f : ℤ[X]) (t : ℤ) : Prop where
  degree : f.natDegree = r
  separable : (f.map (Int.castRingHom ℚ)).Separable
  primitive : f.IsPrimitive
  positive : 0 < t
  nonzero : f.eval t ≠ 0
  deficit : log ((UniqueFactorizationMonoid.radical (f.eval t).natAbs : ℕ) : ℝ) +
    N * (1 + log (polynomialCoefficientHeight f : ℝ)) <
      ((r : ℝ) - 1 - η) * log (t : ℝ)

theorem moving_forms_of_no_counterexamples
    (h : ∀ (r : ℕ), 2 ≤ r → ∀ η : ℝ, 0 < η →
      ¬ (∀ N : ℕ, ∃ f t, MovingFormCounterexample r η N f t)) :
    RationalMovingBinaryFormEstimate := by
  intro r hr η hη
  by_contra hn
  apply h r hr η hη
  intro N
  have hN : ¬ SquarefreeMovingEstimate r η N := fun hN =>
    hn ⟨N, Nat.cast_nonneg N, hN⟩
  unfold SquarefreeMovingEstimate at hN
  push Not at hN
  obtain ⟨f, t, _, hd, hs, hp, ht, hv, hl⟩ := hN
  exact ⟨f, t, ⟨hd, hs, hp, ht, hv, hl⟩⟩

/-- In a counterexample at scale `N`, both the reciprocal point height and
the coefficient height relative to the point height are small. -/
theorem MovingFormCounterexample.height_bounds {r : ℕ} {η N : ℝ} {f : ℤ[X]} {t : ℤ}
    (h : MovingFormCounterexample r η N f t) (hN : 0 ≤ N) (hη : 0 ≤ η) :
    N ≤ r * log (t : ℝ) ∧
      N * log (polynomialCoefficientHeight f : ℝ) ≤ r * log (t : ℝ) := by
  have hf : f ≠ 0 := by
    intro hf
    exact h.nonzero (by simp [hf])
  have hc : 0 ≤ log (polynomialCoefficientHeight f : ℝ) :=
    log_nonneg (by exact_mod_cast polynomialCoefficientHeight_pos hf)
  have ht : 0 ≤ log (t : ℝ) := log_nonneg (by exact_mod_cast h.positive)
  have hrad : 0 ≤ log ((UniqueFactorizationMonoid.radical (f.eval t).natAbs : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast Nat.radical_pos (f.eval t).natAbs)
  have hsplit := h.deficit
  constructor <;> nlinarith only [hsplit, hrad, hN, mul_nonneg hN hc,
    mul_nonneg (show 0 ≤ 1 + η by linarith) ht]

theorem radicalQuarticEstimate_of_squarefree {η C : ℝ}
    (h : SquarefreeMovingEstimate 3 η C) : RadicalQuarticEstimate η C := by
  intro f v hdeg hs hcoeff hv hn
  have hp : f.IsPrimitive := by
    refine isPrimitive_iff_isUnit_of_C_dvd.mpr ?_
    intro z hz
    obtain ⟨g, hg⟩ := hz
    have hh := congrArg (fun p : ℤ[X] => p.coeff 1) hg
    change f.coeff 1 = (Polynomial.C z * g).coeff 1 at hh
    rw [coeff_C_mul] at hh
    have hdiv : z ∣ f.coeff 1 := ⟨g.coeff 1, hh⟩
    have habs : z.natAbs ∣ 1 := hcoeff ▸ Int.natAbs_dvd_natAbs.mpr hdiv
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp habs)
  have he := h f v (by decide) hdeg hs hp hv hn
  have hHeight : polynomialCoefficientHeight f = coefficientHeight f := by
    simp [polynomialCoefficientHeight, coefficientHeight, hdeg]
  norm_num [hHeight] at he ⊢
  exact he

theorem small_radical_height_from_moving_forms (h : RationalMovingBinaryFormEstimate)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ A : ℕ, SmallRadicalHeightStatement θ A := by
  obtain ⟨C, hC, hQ⟩ := h 3 (by decide) ((1 - θ) / 2) (by linarith)
  obtain ⟨A, hA⟩ := small_radical_height hθ hθ1 hC
    (radicalQuarticEstimate_of_squarefree hQ) h
  exact ⟨A, fun _ => hA⟩

theorem small_radical_height_exact_from_moving_forms (h : RationalMovingBinaryFormEstimate)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ A : ℕ, ExactSmallRadicalHeightStatement θ A := by
  obtain ⟨C, hC, hQ⟩ := h 3 (by decide) ((1 - θ) / 2) (by linarith)
  exact small_radical_height_exact hθ hθ1 hC (radicalQuarticEstimate_of_squarefree hQ) h

theorem weighted_pell_height_from_moving_forms (h : RationalMovingBinaryFormEstimate) :
    ∃ A : ℝ, WeightedPellHeightStatement A := by
  obtain ⟨C₂, hC₂, h₂⟩ := h 3 (by decide) ((1 - 1 / 2) / 2) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := h 3 (by decide) ((1 - 1 / 3) / 2) (by norm_num)
  exact weighted_pell_height hC₂ hC₃
    (radicalQuarticEstimate_of_squarefree h₂) (radicalQuarticEstimate_of_squarefree h₃) h

theorem haiWalsh_finite_from_moving_forms (h : RationalMovingBinaryFormEstimate) :
    exceptional.Finite := by
  obtain ⟨_, hA⟩ := weighted_pell_height_from_moving_forms h
  exact haiWalsh_finite_from_weighted_height hA

theorem weighted_pell_theorem_from_moving_forms (h : RationalMovingBinaryFormEstimate) :
    WeightedPellTheorem :=
  weighted_pell_theorem_of_height (weighted_pell_height_from_moving_forms h)

end HaiWalsh
