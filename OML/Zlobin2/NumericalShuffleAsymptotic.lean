import OML.Zlobin2.ZhaoNumericalCharacters
import Mathlib.Analysis.Polynomial.Basic

namespace Zlobin2

open Filter Polynomial
open scoped ShuffleAlgebra Topology

/-- The parameter realized by the interior harmonic integral. -/
noncomputable def harmonicParameter (t : ℝ) : ℝ := -Real.log (1 - t)

theorem tendsto_harmonicParameter : Tendsto harmonicParameter (𝓝[<] (1 : ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_from_left)

private theorem interiorWordEvaluation_mul (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t < 1) (p q : WordSpace)
    (hp : p ∈ ShuffleAlgebra.regularizationSpace) (hq : q ∈ ShuffleAlgebra.regularizationSpace) :
    interiorWordEvaluation t (shuffleProduct p q) =
      interiorWordEvaluation t p * interiorWordEvaluation t q := by
  induction hp, hq using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    simp only [shuffleProduct_basis, wordSum, map_list_sum, List.map_map, Function.comp_def,
      interiorWordEvaluation_basis]
    exact wordPowerSeries_shuffle u v hu hv h₀ h₁
  | zero_left => simp
  | zero_right => simp
  | add_left x y z hx hy hz h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
  | add_right x y z hx hy hz h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
  | smul_left r x y hx hy h => simp only [map_smul, LinearMap.smul_apply, h, smul_mul_assoc]
  | smul_right r x y hx hy h => simp only [map_smul, h, mul_smul_comm]

/-- Shuffle evaluation at a finite endpoint on the regularization domain. -/
noncomputable def interiorShuffleEvaluation (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t < 1) :
    ShuffleAlgebra.regularizationAlgebra →ₐ[ℚ] ℝ :=
  AlgHom.ofLinearMap ((interiorWordEvaluation t).domRestrict ShuffleAlgebra.regularizationSpace)
    (by change interiorWordEvaluation t (basis []) = 1; simp)
    (fun p q => interiorWordEvaluation_mul t h₀ h₁ p.val q.val p.property q.property)

private theorem interiorShuffleEvaluation_positive (t : ℝ) (ht : ‖t‖ < 1) :
    interiorWordEvaluation t (basis [positiveLetter]) = harmonicParameter t := by
  change interiorWordEvaluation t (basis (encode [(0, false)])) = _
  rw [interiorWordEvaluation_basis, wordPowerSeries_encode, outerPowerSeries_harmonic t ht]
  rfl

private theorem admissible_log_pow_error (x : WordSpace) (hx : x ∈ admissibleSpace) (n : ℕ) :
    Tendsto (fun t => harmonicParameter t ^ n *
      (interiorWordEvaluation t x - outerWordEvaluation x)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    rcases hw with rfl | hw
    · change Tendsto (fun t => harmonicParameter t ^ n *
          (interiorWordEvaluation t (basis (encode [])) - outerWordEvaluation (basis (encode []))))
          (𝓝[<] (1 : ℝ)) (𝓝 0)
      simpa only [harmonicParameter, interiorWordEvaluation_basis, wordPowerSeries_encode,
        outerWordEvaluation_encode] using tendsto_log_pow_mul_outerPowerSeries_error [] (Or.inl rfl) n
    · obtain ⟨u, hu, rfl⟩ := (admissible_iff_encoded w).mp hw
      simpa only [harmonicParameter, interiorWordEvaluation_basis, wordPowerSeries_encode, outerWordEvaluation_encode]
        using tendsto_log_pow_mul_outerPowerSeries_error u (.inr hu) n
  | zero => simp
  | add p q hp hq hp' hq' =>
    simpa only [map_add, add_sub_add_comm, mul_add, add_zero] using hp'.add hq'
  | smul r p hp hp' =>
    simpa only [map_smul, Rat.smul_def, ← mul_sub, mul_left_comm, mul_zero] using hp'.const_mul (r : ℝ)

/-- Evaluating the numerical shuffle polynomial at the harmonic parameter
gives the interior word evaluation up to an error tending to zero. -/
theorem numericalShufflePolynomial_asymptotic (x : ShuffleAlgebra.regularizationAlgebra) :
    Tendsto (fun t => interiorWordEvaluation t x.val -
      (numericalShufflePolynomial x.val).eval (harmonicParameter t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨p, rfl⟩ := ShuffleAlgebra.regularizationPolynomialEquiv.surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, Subalgebra.coe_add, Polynomial.eval_add, add_sub_add_comm, add_zero]
      using hp.add hq
  | monomial n a =>
    apply (admissible_log_pow_error a.val a.property n).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hp : interiorWordEvaluation t
        (ShuffleAlgebra.regularizationPolynomialEquiv (C a * X ^ n)).val =
          interiorWordEvaluation t a.val * harmonicParameter t ^ n := by
      change interiorShuffleEvaluation t ht.1.le ht.2
        (ShuffleAlgebra.regularizationPolynomialEquiv (C a * X ^ n)) = _
      simp only [map_mul, map_pow]
      change interiorWordEvaluation t (ShuffleAlgebra.regularizationPolynomialEquiv (C a)).val *
        interiorWordEvaluation t (ShuffleAlgebra.regularizationPolynomialEquiv X).val ^ n = _
      rw [ShuffleAlgebra.regularizationPolynomialEquiv_C, ShuffleAlgebra.regularizationPolynomialEquiv_X,
        interiorShuffleEvaluation_positive t ht']
    rw [← C_mul_X_pow_eq_monomial, hp]
    simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
      ShuffleAlgebra.regularizationPolynomialEquiv_C, ShuffleAlgebra.regularizationPolynomialEquiv_X,
      numericalShufflePolynomial_admissible, numericalShufflePolynomial_positive,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    change harmonicParameter t ^ n * (interiorWordEvaluation t a.val - outerWordEvaluation a.val) =
      interiorWordEvaluation t a.val * harmonicParameter t ^ n -
        outerWordEvaluation a.val * harmonicParameter t ^ n
    ring

/-- Equality of regularization polynomials follows from an error tending to zero
along the diverging harmonic parameter. -/
theorem polynomial_eq_of_harmonicParameter_error {P Q : ℝ[X]}
    (h : Tendsto (fun t => P.eval (harmonicParameter t) - Q.eval (harmonicParameter t))
      (𝓝[<] (1 : ℝ)) (𝓝 0)) : P = Q := by
  let R := P - Q
  have hr : Tendsto (fun t => R.eval (harmonicParameter t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [R] using h
  have hdeg : R.degree ≤ 0 := by
    by_contra hn
    have hinfty := (R.abs_tendsto_atTop (lt_of_not_ge hn)).comp tendsto_harmonicParameter
    exact (not_tendsto_atTop_of_tendsto_nhds (hr.abs) hinfty).elim
  have hc : R = C (R.coeff 0) := eq_C_of_degree_le_zero hdeg
  have hf : Tendsto (fun _ : ℝ => R.coeff 0) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    apply hr.congr
    intro t
    exact (congrArg (eval (harmonicParameter t)) hc).trans eval_C
  have hz : R.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hf
  exact sub_eq_zero.mp (hc.trans (by simp [hz]))

/-- Multiplication by the distance to the endpoint dominates polynomial growth
in the harmonic parameter. -/
private theorem tendsto_endpoint_mul_polynomial (P : ℝ[X]) :
    Tendsto (fun t => (1 - t) * P.eval (harmonicParameter t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, mul_add, add_zero] using hp.add hq
  | monomial n c =>
    have h := (tendsto_log_pow_mul_endpoint_rpow n (r := 1) one_pos).const_mul c
    rw [mul_zero] at h
    apply h.congr
    intro t
    simp only [eval_monomial, harmonicParameter, Real.rpow_one]
    ring

private theorem harmonicParameter_square {t : ℝ} (ht : t < 1) (ht₀ : 0 < t) :
    harmonicParameter (t ^ 2) = harmonicParameter t - Real.log (1 + t) := by
  unfold harmonicParameter
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.log_mul (by linarith) (by linarith)]
  ring

private theorem log_near_two_bound {t : ℝ} (ht : t < 1) (ht₀ : 0 < t) :
    Real.log 2 - Real.log (1 + t) ≤ 1 - t := by
  rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by linarith : 1 + t ≠ 0)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr ht.le)]

/-- In the asymptotic polynomial, squaring the endpoint translates the harmonic
parameter by the constant `-log 2`. -/
theorem tendsto_polynomial_harmonic_square_shift (P : ℝ[X]) :
    Tendsto (fun t => P.eval (harmonicParameter (t ^ 2)) -
      P.eval (harmonicParameter t - Real.log 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, add_sub_add_comm, add_zero] using hp.add hq
  | monomial n c =>
    let B : ℝ[X] := C (|c| * n) * (X + C (Real.log 2)) ^ (n - 1)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_endpoint_mul_polynomial B)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hT : 0 ≤ harmonicParameter t := by
      unfold harmonicParameter
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))
    have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
    have hlog' : Real.log (1 + t) ≤ Real.log 2 := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    have hmax : max |harmonicParameter t - Real.log (1 + t)|
        |harmonicParameter t - Real.log 2| ≤ harmonicParameter t + Real.log 2 := by
      rw [max_le_iff, abs_le, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    simp only [eval_monomial, ← mul_sub, norm_mul, Real.norm_eq_abs, B, eval_mul, eval_C,
      eval_pow, eval_add, eval_X, harmonicParameter_square ht.2 ht.1]
    refine (mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le _ _ n) (abs_nonneg c)).trans ?_
    rw [show harmonicParameter t - Real.log (1 + t) - (harmonicParameter t - Real.log 2) =
      Real.log 2 - Real.log (1 + t) by ring, abs_of_nonneg (sub_nonneg.mpr hlog')]
    calc
      _ ≤ |c| * ((1 - t) * n * (harmonicParameter t + Real.log 2) ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (log_near_two_bound ht.2 ht.1) (Nat.cast_nonneg _)
        · exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax _
        · exact pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _
        · exact mul_nonneg (by linarith [ht.2]) (Nat.cast_nonneg _)
      _ = _ := by ring

private noncomputable def deletedShuffleWord : Word → ℝ[X] :=
  polynomialExtension positiveLetter (fun w => numericalNormalizedShuffle (basis w))

private theorem deletedShuffleWord_mul (u v : Word) :
    ((shuffle u v).map deletedShuffleWord).sum = deletedShuffleWord u * deletedShuffleWord v := by
  let : IsAddTorsionFree ℝ := .of_module_rat _
  apply polynomialExtension_product positiveLetter _ none (by simp)
  · exact numericalNormalizedShuffle.map_one
  · intro l r
    have h := numericalNormalizedShuffle.map_mul (basis l) (basis r)
    change numericalNormalizedShuffle (shuffleProduct (basis l) (basis r)) =
      numericalNormalizedShuffle (basis l) * numericalNormalizedShuffle (basis r) at h
    simpa only [shuffleProduct_basis, wordSum, map_list_sum, List.map_map, Function.comp_def] using h

private noncomputable def deletedShuffleLinear : WordSpace →ₗ[ℚ] ℝ[X] :=
  Finsupp.linearCombination ℚ deletedShuffleWord

private theorem deletedShuffleLinear_word (w : Word) :
    deletedShuffleLinear (basis w) = deletedShuffleWord w := by simp [deletedShuffleLinear, basis]

private theorem deletedShuffleLinear_mul (p q : WordSpace) :
    deletedShuffleLinear (shuffleProduct p q) = deletedShuffleLinear p * deletedShuffleLinear q := by
  have hs (w : Word) (c : ℚ) : Finsupp.single w c = c • basis w := by
    simp [Finsupp.smul_single, basis]
  induction p using Finsupp.induction_linear generalizing q with
  | zero => simp
  | add p p' hp hp' => simp [hp, hp', add_mul]
  | single u c =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [hq, hq', mul_add]
    | single v d =>
      simp only [hs, map_smul, LinearMap.smul_apply, shuffleProduct_basis,
        wordSum, map_list_sum, List.map_map, Function.comp_def, deletedShuffleLinear_word,
        deletedShuffleWord_mul, smul_mul_assoc, mul_smul_comm]

/-- In the normalized numerical character, the coefficient of a power of the
regularizing parameter is obtained by deleting the corresponding initial
positive letters and dividing by the factorial. -/
theorem numericalShufflePolynomial_eq_deletion (w : Word) :
    numericalShufflePolynomial (basis w) =
      polynomialExtension positiveLetter (fun v => numericalNormalizedShuffle (basis v)) w := by
  let F : WordSpace →ₐ[ℚ] ℝ[X] := AlgHom.ofLinearMap deletedShuffleLinear
    (by change deletedShuffleLinear (basis []) = 1
        rw [deletedShuffleLinear_word]
        simp [deletedShuffleWord, show numericalNormalizedShuffle (basis []) = 1 from
          numericalNormalizedShuffle.map_one]) deletedShuffleLinear_mul
  have hF (v : Word) : F (basis v) = deletedShuffleWord v := deletedShuffleLinear_word v
  have he : F = numericalShufflePolynomial := by
    apply ShuffleAlgebra.boundaryAlgHom_ext
    · have hC (p : WordSpace) (hp : p ∈ admissibleSpace) : F p = numericalShufflePolynomial p := by
        induction hp using Submodule.span_induction with
        | mem p hp =>
          obtain ⟨v, hv, rfl⟩ := hp
          let x : ShuffleAlgebra.admissibleAlgebra := ⟨basis v, Submodule.subset_span ⟨v, hv, rfl⟩⟩
          change F (basis v) = numericalShufflePolynomial x.val
          rw [hF, numericalShufflePolynomial_admissible x, ← numericalNormalizedShuffle_admissible x]
          rcases hv with rfl | hv
          · exact polynomialExtension_nil _ _
          cases v with
          | nil => exact False.elim (by have := hv.1; contradiction)
          | cons l v =>
            exact polynomialExtension_of_head_ne _ _ _ _ (by
              intro h
              exact hv.2 (by simp [h]))
        | zero => simp
        | add p q hp hq hp' hq' => simp [hp', hq']
        | smul r p hp hp' => simp [hp']
      intro a
      exact hC a.val a.property
    · rw [hF, numericalShufflePolynomial_positive]
      apply polynomialExtension_parameter
      · exact numericalNormalizedShuffle.map_one
      · exact numericalNormalizedShuffle_positive
    · rw [hF, numericalShufflePolynomial_zero]
      change polynomialExtension positiveLetter _ (.zero :: []) = 0
      rw [polynomialExtension_of_head_ne _ _ _ _ (by decide), numericalNormalizedShuffle_zero, map_zero]
  exact (AlgHom.congr_fun he (basis w)).symm.trans (hF w)

end Zlobin2
