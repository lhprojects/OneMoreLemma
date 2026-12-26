import OML.HaiWalshABC.FromABC
import OML.HaiWalsh.FixedFormArithmetic
import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
import Mathlib.RingTheory.Localization.Integral

/-! Fixed polynomial data for the Belyi map argument in Appendix A. -/

namespace HaiWalsh

open Polynomial

private theorem exists_integral_multiple (f : ℚ[X]) :
    ∃ (d : ℤ) (F : ℤ[X]), 0 < d ∧ F.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  let F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have he' : F.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
    simpa [F, algebraMap_smul, Algebra.smul_def] using he
  have hd0 := nonZeroDivisors.ne_zero hd
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · exact ⟨-d, -F, by omega, by simp [he', neg_mul]⟩
  · exact ⟨d, F, hpos, he'⟩

private theorem divides_marked_polynomial {p E : ℚ[X]} (hp : p.Separable)
    (hE : ∀ x ∈ (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots, aeval x E = 0) :
    p ∣ E := by
  classical
  let f := algebraMap ℚ (AlgebraicClosure ℚ)
  apply (map_dvd_map' f).mp
  have hsep : (p.map f).Separable := hp.map
  have hr : ∀ x, IsRoot (p.map f) x → IsRoot (E.map f) x := by
    intro x hx
    have hm : x ∈ (p.map f).roots := (mem_roots hsep.ne_zero).mpr hx
    rw [IsRoot, eval_map, ← aeval_def]
    exact hE x hm
  have hd := (isRoot_of_isRoot_iff_dvd_derivative_mul hsep.ne_zero).mp hr
  exact (show IsCoprime (p.map f) (p.map f).derivative from hsep).dvd_of_dvd_mul_left hd

private theorem clear_belyi_equation (P J R E G : ℚ[X]) (d e g : ℚ) (m : ℕ)
    (hJ : E = P * J) (hG : E ^ m = R * (R - 1) * G) :
    C (d ^ 2 * g) * (P * (C e * J)) ^ m =
      C d * R * (C d * R - C d) * (C (e ^ m) * (C g * G)) := by
  have he : P * (C e * J) = C e * E := by rw [hJ]; ring
  have hd : C d * R - C d = C d * (R - 1) := by ring
  rw [he, hd, mul_pow, hG]
  simp only [Polynomial.C_mul, C_pow]
  ring

set_option maxHeartbeats 600000 in
/-- An integral model of a Belyi polynomial. The remaining zero/one fibers
contribute a factor of degree exactly one more than the map degree minus the
degree of the prescribed marks. -/
theorem exists_integral_belyi_data {p : ℤ[X]} (hp : (p.map (Int.castRingHom ℚ)).Separable) :
    ∃ (A Q : ℤ[X]) (d c : ℤ) (m : ℕ),
      0 < d ∧ c ≠ 0 ∧ 0 < A.natDegree ∧ Q ≠ 0 ∧
      p.natDegree + Q.natDegree = A.natDegree + 1 ∧
      A * (A - C d) ∣ C c * (p * Q) ^ m := by
  classical
  let P := p.map (Int.castRingHom ℚ)
  let marks := (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset
  obtain ⟨R, E, hR, hEdeg, _, hdvd, hmarks⟩ :=
    OAI.NumberTheory.Vojta.Unbounded.exists_belyi marks
  obtain ⟨J, hJ⟩ := divides_marked_polynomial hp (fun x hx => hmarks x (Multiset.mem_toFinset.mpr hx))
  let m := (R * (R - 1)).natDegree
  obtain ⟨G, hG⟩ := hdvd
  obtain ⟨d, A, hd, hA⟩ := exists_integral_multiple R
  obtain ⟨e, Q, he, hQ⟩ := exists_integral_multiple J
  obtain ⟨g, B, hg, hB⟩ := exists_integral_multiple G
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have heQ : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hAd : A.natDegree = R.natDegree := by
    rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective A, hA, natDegree_C_mul hdQ]
  have hQd : Q.natDegree = J.natDegree := by
    rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective Q, hQ, natDegree_C_mul heQ]
  have hJ0 : J ≠ 0 := by
    intro h
    rw [hJ, h, mul_zero, natDegree_zero] at hEdeg
    omega
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.map_zero] at hQ
    exact (mul_ne_zero (by simpa using heQ) hJ0) hQ.symm
  refine ⟨A, Q, d, d ^ 2 * g, m, hd, mul_ne_zero (pow_ne_zero _ hd.ne') hg.ne',
    hAd.symm ▸ hR, hQ0, ?_, ?_⟩
  · rw [hQd, hAd, ← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective p, ← natDegree_mul hp.ne_zero hJ0,
      ← hJ, hEdeg]
  · refine ⟨C (e ^ m) * B, ?_⟩
    apply (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, hQ,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, hA, hB]
    have hdg : (Int.castRingHom ℚ) (d ^ 2 * g) = (d : ℚ) ^ 2 * (g : ℚ) := by
      exact map_mul (Int.castRingHom ℚ) _ _ |>.trans
        (congrArg (· * (g : ℚ)) (map_pow (Int.castRingHom ℚ) d 2))
    have hem : (Int.castRingHom ℚ) (e ^ m) = (e : ℚ) ^ m := map_pow _ _ _
    rw [hdg, hem]
    exact clear_belyi_equation P J R E G d e g m hJ hG

/-- The fixed-form consequence of ordinary abc, obtained using the marked
Belyi polynomial over the algebraic closure of the rationals. -/
theorem fixedFormConsequence_from_openai : FixedFormConsequence := by
  intro p _ hsep η hη
  obtain ⟨A, Q, d, c, m, hd, hc, hAn, hQ, hdegree, hdiv⟩ := exists_integral_belyi_data hsep
  have hA0 : A ≠ 0 := ne_zero_of_natDegree_gt hAn
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hA0) with hneg | hpos
  · have hlt : (C d : ℤ[X]).natDegree < A.natDegree := by rwa [natDegree_C]
    have hAd : (C d - A).natDegree = A.natDegree := natDegree_sub_eq_right_of_natDegree_lt hlt
    have hcA : 0 < (C d - A).leadingCoeff := by
      rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt)]
      exact neg_pos.mpr hneg
    have hdvd : (C d - A) * (C d - A - C d) ∣ C c * (p * Q) ^ m := by
      convert hdiv using 1
      ring
    exact fixed_form_estimate_of_integral_belyi_data ordinaryABC_from_openai hη hd hc hcA
      (hAd.symm ▸ hAn) hQ (hAd.symm ▸ hdegree) hdvd
  · exact fixed_form_estimate_of_integral_belyi_data ordinaryABC_from_openai hη hd hc hpos hAn hQ hdegree hdiv

theorem zero_shift_weighted_pell_height_from_openai :
    ∃ A : ℝ, WeightedPellHeightStatement A (· = 0) :=
  zero_shift_weighted_pell_height_from_fixed_forms fixedFormConsequence_from_openai

theorem zero_shift_small_radical_height_from_openai {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ A : ℕ, SmallRadicalHeightStatement θ A (· = 0) :=
  zero_shift_small_radical_statement hθ hθ1
    (ordinaryABC_from_openai _ (by linarith)) fixedFormConsequence_from_openai

/-- Both conclusions of Appendix A, with the hypotheses discharged by the
ordinary abc proof and its fixed-form consequence. -/
theorem zero_shift_corollary_from_openai :
    (∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ A : ℕ, ExactSmallRadicalHeightStatement θ A (· = 0)) ∧
      WeightedPellTheorem (· = 0) :=
  ⟨fun _ hθ hθ1 => zero_shift_small_radical_statement_exact hθ hθ1
      (ordinaryABC_from_openai _ (by linarith)) fixedFormConsequence_from_openai,
    weighted_pell_theorem_of_height zero_shift_weighted_pell_height_from_openai⟩

end HaiWalsh
