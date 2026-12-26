import OML.HaiWalsh.ZeroShiftRadical
import OML.HaiWalsh.WeightedPellFamilies

open Polynomial Polynomial.Chebyshev Real UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

/-- Appendix A's uniform small-radical theorem. Both inputs are consequences
of the ordinary abc hypothesis used in the manuscript. -/
theorem zero_shift_small_radical_height {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hABC : ∃ K : ℝ, 0 < K ∧ OrdinaryABC ((1 - θ) / 4) K)
    (hFixed : FixedFormConsequence) :
    ∃ A : ℕ, ∀ {B : ℝ} {q y x w ε : ℤ}, 1 ≤ q → 1 ≤ y → 1 < x → 2 ≤ w →
      (ε = -1 ∨ ε = 1) → 0 < y ^ 2 + ε * q → 1 ≤ B →
      x ^ 2 - (y ^ 2 + ε * q) * w ^ 2 = 1 →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      SmallRadicalException θ q y x w 0 ε ∨
        max (x : ℝ) (max (y : ℝ) (w : ℝ)) ≤ (2 + (q : ℝ) + B) ^ A := by
  classical
  obtain ⟨K, hK, hlog⟩ := zero_shift_radical_log_bound_uniform hθ hθ1 hABC
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * K)
  obtain ⟨J, hJ⟩ := exists_nat_ge (4 * (3 * K) + 3)
  let D := max N J
  let forms := (Finset.range (D + 1)).biUnion fun j =>
    ({U ℤ (j : ℤ), V (X : ℤ[X]) (j + 1), S ℤ (j : ℤ),
      zeroShiftScaledPolynomial 1 j, zeroShiftScaledPolynomial (-1) j} : Finset ℤ[X])
  obtain ⟨A, hparam⟩ := uniform_zero_shift_parameter_bound
    (H := 2 * ((D + 1 : ℕ) : ℝ) + 2) (D := D) hθ hFixed forms
  obtain ⟨T, hT⟩ := exists_nat_ge A
  let A₁ := (2 * (N + 4) + 2) * (N + 1) + 2
  let A₂ := (T + 1) * (N + 1) + 2
  refine ⟨max A₁ A₂, ?_⟩
  intro B q y x w ε hq hy hx hw hε hD hB hp hrad
  let M : ℝ := 2 + (q : ℝ) + B
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : 4 ≤ M := by dsimp [M]; linarith
  have hM1 : 1 ≤ M := by linarith
  have hqM : (q : ℝ) ≤ M := by dsimp [M]; linarith
  have hBM : B ≤ M := by dsimp [M]; linarith
  have hw0 : 0 < w := by omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hDy : y ^ 2 + ε * q ≤ y ^ 2 + q := by rcases hε with h | h <;> rw [h] <;> linarith
  have hwLog := hlog hD hDy hq hy (by omega : 0 < x) hw0 hp hB hrad
  have hlog' : let M₀ : ℝ := 2 + (q : ℝ) + ((0 : ℤ).natAbs : ℝ) + B
      log (w : ℝ) ≤ K * (log (2 * (y : ℝ)) + log M₀) := by simpa using hwLog
  have hstrong (hb : (y : ℝ) ≤ M ^ (T + 1)) :
      max (x : ℝ) (max (y : ℝ) (w : ℝ)) ≤ M ^ max A₁ A₂ := by
    have hh := positive_shift_height_of_y_bound hK hN (by omega : 1 ≤ T + 1)
      hq hy hw0 hε rfl hB (add_zero w).symm hp hlog' (by simpa using hb)
    have hh' : max (x : ℝ) (max (y : ℝ) (w : ℝ)) ≤ M ^ A₂ := by simpa [A₂] using hh
    exact hh'.trans (pow_le_pow_right₀ hM1 (le_max_right ..))
  by_cases hcase : (y : ℝ) < M ∨ ¬ q ∣ 4 * y ^ 2
  · have hh := positive_shift_height_of_log_bound hK hN hq hy hx hw0 hw0 hε rfl hD hB
      (add_zero w).symm hp hlog' (by simpa using hcase)
    have hh' : max (x : ℝ) (max (y : ℝ) (w : ℝ)) ≤ M ^ A₁ := by simpa [A₁] using hh
    exact Or.inr (hh'.trans (pow_le_pow_right₀ hM1 (le_max_left ..)))
  push Not at hcase
  obtain ⟨hMy, hdvd⟩ := hcase
  have hy2 : 2 ≤ y := by exact_mod_cast (show (2 : ℝ) ≤ y by linarith)
  have hqy : q ≤ y := by exact_mod_cast hqM.trans hMy
  have hlogY := log_coefficient_le_of_large_y hK (show 2 ≤ M by linarith) hMy hwLog
  have htoT : M ^ A ≤ M ^ T := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hM1 hT
  have huY (hb : (y : ℝ) ≤ M ^ A) : max (x : ℝ) (max (y : ℝ) (w : ℝ)) ≤ M ^ max A₁ A₂ :=
    hstrong (hb.trans (htoT.trans (pow_le_pow_right₀ hM1 (Nat.le_succ T))))
  have hM2 : 7 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 4)]
  by_cases hq1 : q = 1
  · obtain ⟨hpPlus, hpMinus⟩ := unit_offset_polynomial_degree_bound hy2 hx hw0 hlogY
    rcases hε with hminus | hplus
    · have hp' : x ^ 2 - (y ^ 2 - 1) * w ^ 2 = 1 := by simpa [hq1, hminus, sub_eq_add_neg] using hp
      obtain ⟨d, hxd, hwd, hd⟩ := hpMinus hp'
      have hdD : d ≤ D := by
        rw [natDegree_U_natCast] at hd
        exact (show d ≤ N by exact_mod_cast hd.trans hN).trans (le_max_left N J)
      by_cases hd0 : d = 0
      · exact Or.inl (.degreeZero hq1 hminus (by simpa [hd0, U_zero] using hwd))
      by_cases hm : (d : ℝ) - 1 ≤ θ * d
      · have hs : ¬ (Even d ∧ (0 : ℤ) = ((d : ℤ) / 2).negOnePow) := by
          rintro ⟨_, h⟩
          exact (Units.ne_zero _ : (((d : ℤ) / 2).negOnePow : ℤ) ≠ 0) h.symm
        exact Or.inl (.unitMinus d d hq1 hminus (Nat.pos_of_ne_zero hd0) hxd hwd
          (Or.inl ⟨rfl, hs⟩) hm)
      let p := U ℤ (d : ℤ)
      have hdg : p.natDegree = d := natDegree_U_natCast ℤ d
      have hc : (polynomialCoefficientHeight p : ℝ) ≤ 2 * ((3 : ℕ) : ℝ) ^ d + 0 := by
        have h := shifted_U_coefficientHeight_le d 0
        simp at h
        have hR : (polynomialCoefficientHeight p : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast h
        norm_num
        linarith only [hR, (show 0 ≤ (3 : ℝ) ^ d by positivity)]
      have hheight := log_coefficientHeight_of_growth (by linarith)
        (show ((3 : ℕ) : ℝ) ≤ M ^ 2 by norm_num; linarith)
        (by omega : 0 < D + 1) (hdD.trans (Nat.le_succ D)) (show (0 : ℝ) ≤ M ^ 2 by positivity) hc
      have hsep : (p.map (Int.castRingHom ℚ)).Separable := by
        simpa [p, map_U] using U_rat_separable d
      have hf : p ∈ forms :=
        Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega), by simp [p]⟩
      exact Or.inr (huY (hparam (p := p) one_pos (by omega : 0 < y) hw0 (by linarith)
        (by linarith) (by simpa using hM1) hBM (hdg ▸ hdD)
        (by rw [hdg]; linarith only [lt_of_not_ge hm]) (by simpa [p] using hwd.symm) hheight hrad
        (Or.inl ⟨hf, hsep⟩)))
    · have hp' : x ^ 2 - (y ^ 2 + 1) * w ^ 2 = 1 := by simpa [hq1, hplus] using hp
      obtain ⟨n, hn, hxn, hwn, hd⟩ := hpPlus hp'
      by_cases hm : ((V (X : ℚ[X]) n).natDegree : ℝ) - 1 ≤ θ * (V (X : ℚ[X]) n).natDegree
      · exact Or.inl (.unitPlus n hq1 hplus hn hxn hwn hm)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      let p := V (X : ℤ[X]) (j + 1)
      have hmap : p.map (Int.castRingHom ℚ) = V (X : ℚ[X]) (j + 1) := by
        simpa [p, V] using map_W (Polynomial.mapRingHom (Int.castRingHom ℚ)) (X : ℤ[X]) (2 * (j + 1))
      have hdg : p.natDegree = (V (X : ℚ[X]) (j + 1)).natDegree := by
        rw [← hmap, natDegree_map_eq_of_injective (Int.cast_injective)]
      have hdD : p.natDegree ≤ D := by
        rw [hdg]
        exact (by exact_mod_cast hd.trans hN : (V (X : ℚ[X]) (j + 1)).natDegree ≤ N).trans
          (le_max_left N J)
      have hjD : j ≤ D := by rw [hdg, natDegree_V hn] at hdD; omega
      have hEval : p.eval y = 1 * w := by
        have h : p.eval y = V y (j + 1) := by
          simpa [p, V] using map_W (evalRingHom y) (X : ℤ[X]) (2 * (j + 1))
        simpa using h.trans hwn.symm
      have hc : (polynomialCoefficientHeight p : ℝ) ≤ 2 * ((7 : ℕ) : ℝ) ^ j + 0 := by
        have h := shifted_V_coefficientHeight_le j 0
        simp at h
        exact_mod_cast h
      have hheight := log_coefficientHeight_of_growth (by linarith) hM2
        (by omega : 0 < D + 1) (hjD.trans (Nat.le_succ D)) (show (0 : ℝ) ≤ M ^ 2 by positivity) hc
      have hsep : (p.map (Int.castRingHom ℚ)).Separable := by
        simpa [p] using unit_plus_shift_separable hn 0
      have hf : p ∈ forms :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), by simp [p]⟩
      exact Or.inr (huY (hparam (p := p) one_pos (by omega : 0 < y) hw0 (by linarith)
        (by linarith) (by simpa using hM1) hBM hdD (by rw [hdg]; linarith only [lt_of_not_ge hm])
        hEval hheight hrad (Or.inl ⟨hf, hsep⟩)))
  · have hq2 : 2 ≤ q := by omega
    obtain ⟨a, h, t, j, ha, ha0, hh, ht, hqa, hya, hxa, hwa, hdeg⟩ :=
      bounded_pell_polynomial_of_log_le hq2 hqy hx hw0 hε hD hp hdvd hlogY
    let p := NearSquarePell.numeratorPoly a ε j
    have hdD : p.natDegree ≤ D :=
      (show p.natDegree ≤ J by exact_mod_cast hdeg.trans hJ).trans (le_max_right N J)
    by_cases hm : (p.natDegree : ℝ) - 1 ≤ θ * p.natDegree
    · have hpdeg := near_square_positive_coefficient_degree ha0 hh hw0 (hqa ▸ hq2) hwa
      exact Or.inl (.nearSquare a h t j hq2 ha ha0 hh ht hqa hya hxa hwa hpdeg hm)
    have hjD : j ≤ D := by
      change (NearSquarePell.numeratorPoly a ε j).natDegree ≤ D at hdD
      rw [NearSquarePell.numeratorPoly_natDegree ha0.ne'] at hdD
      split_ifs at hdD <;> omega
    have hh1 : 1 ≤ h := by omega
    have haM : (a : ℝ) ≤ M := by
      have hq' : a ≤ q := by
        rw [hqa]
        exact le_mul_of_one_le_right ha0.le (by nlinarith only [hh1, sq_nonneg (h - 1)])
      exact (by exact_mod_cast hq' : (a : ℝ) ≤ q).trans hqM
    have hhM : (h : ℝ) ≤ M := by
      have hq' : h ≤ q := by
        rw [hqa]
        exact (show h ≤ h ^ 2 by nlinarith only [hh1, sq_nonneg (h - 1)]).trans
          (le_mul_of_one_le_left (sq_nonneg h) (by omega))
      exact (by exact_mod_cast hq' : (h : ℝ) ≤ q).trans hqM
    have hu : ((a.natAbs + 3 : ℕ) : ℝ) ≤ M ^ 2 := by
      push_cast
      rw [show (a.natAbs : ℝ) = a by rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha0.le]]
      nlinarith only [haM, hM, sq_nonneg (M - 4)]
    have hc : (polynomialCoefficientHeight p : ℝ) ≤ 2 * ((a.natAbs + 3 : ℕ) : ℝ) ^ j + 0 := by
      have h := shifted_numerator_coefficientHeight_le a ε h 0 j hε
      simp at h
      have hR : (polynomialCoefficientHeight p : ℝ) ≤ ((a.natAbs + 3 : ℕ) : ℝ) ^ j := by
        exact_mod_cast h
      linarith only [hR, (show 0 ≤ ((a.natAbs + 3 : ℕ) : ℝ) ^ j by positivity)]
    have hheight := log_coefficientHeight_of_growth (by linarith) hu
      (by omega : 0 < D + 1) (hjD.trans (Nat.le_succ D)) (show (0 : ℝ) ≤ M ^ 2 by positivity) hc
    have hform : (p ∈ forms ∧ (p.map (Int.castRingHom ℚ)).Separable) ∨
        ∃ (a ε : ℤ) (j : ℕ), 0 < a ∧ (a : ℝ) ≤ M ∧ (ε = -1 ∨ ε = 1) ∧
          ¬(a = 1 ∧ ε = -1) ∧ p = NearSquarePell.numeratorPoly a ε j ∧
          zeroShiftScaledPolynomial ε j ∈ forms := by
      by_cases h : a = 1 ∧ ε = -1
      · refine Or.inl ⟨?_, ?_⟩
        · apply Finset.mem_biUnion.mpr
          exact ⟨j, Finset.mem_range.mpr (by omega), by simp [p, NearSquarePell.numeratorPoly, h]⟩
        · simpa [p, NearSquarePell.numeratorPoly, h, map_S] using S_rat_separable j
      · refine Or.inr ⟨a, ε, j, ha0, haM, hε, h, rfl, ?_⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨j, Finset.mem_range.mpr (by omega), by rcases hε with rfl | rfl <;> simp⟩
    have htA := hparam hh ht hw0 (by linarith) (by linarith) hhM hBM hdD
      (by linarith only [lt_of_not_ge hm]) hwa hheight hrad hform
    have hhq : a * h ≤ q := by
      rw [hqa, pow_two, ← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg ha0.le hh.le) hh1
    have hyqt : (y : ℝ) ≤ (q : ℝ) * t := by
      have h := mul_le_mul_of_nonneg_right hhq ht.le
      exact_mod_cast (show y ≤ q * t by linarith only [h, hya, hy])
    refine Or.inr (hstrong (hyqt.trans ?_))
    calc
      (q : ℝ) * t ≤ M * M ^ T :=
        mul_le_mul hqM (htA.trans htoT) (by positivity) (by linarith)
      _ = M ^ (T + 1) := by rw [pow_succ, mul_comm]

/-- The zero-shift small-radical theorem in the format used by the
weighted-power deductions. -/
theorem zero_shift_small_radical_statement {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hABC : ∃ K : ℝ, 0 < K ∧ OrdinaryABC ((1 - θ) / 4) K)
    (hFixed : FixedFormConsequence) :
    ∃ A : ℕ, SmallRadicalHeightStatement θ A (· = 0) := by
  obtain ⟨A, hA⟩ := zero_shift_small_radical_height hθ hθ1 hABC hFixed
  refine ⟨A, ?_⟩
  intro B q y x w s ε hs hq hy hx hw hε hD hB hp hrad
  subst s
  rw [add_zero] at hp ⊢
  rw [abs_of_pos (show 0 < w by omega)]
  have he := hA hq hy hx hw hε hD hB hp hrad
  simpa using he

/-- The small-radical conclusion of Appendix A with the same exception
conditions and height expression as the unrestricted theorem. -/
theorem zero_shift_small_radical_statement_exact {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hABC : ∃ K : ℝ, 0 < K ∧ OrdinaryABC ((1 - θ) / 4) K)
    (hFixed : FixedFormConsequence) :
    ∃ A : ℕ, ExactSmallRadicalHeightStatement θ A (· = 0) := by
  obtain ⟨A, hA⟩ := zero_shift_small_radical_statement hθ hθ1 hABC hFixed
  refine ⟨A, ?_⟩
  intro B q y x w s ε hs hq hy hx hw hε hD hB hp hrad
  rcases hA hs hq hy hx hw hε hD hB hp hrad with he | hh
  · apply Or.inl
    cases he with
    | degreeZero hq hε hv => exact Or.inl ⟨hq, hε, hv⟩
    | unitPlus n hq hε hn hx hv hm =>
      exact Or.inr ⟨by omega, hq ▸ one_dvd _, .unitPlus n hq hε hn hx hv hm⟩
    | unitMinus d r hq hε hd hx hv hr hm =>
      exact Or.inr ⟨by omega, hq ▸ one_dvd _, .unitMinus d r hq hε hd hx hv hr hm⟩
    | nearSquare a h t j hq₂ ha ha0 hh ht hq hy hx hv hd hm =>
      refine Or.inr ⟨by omega, ⟨a * t ^ 2, ?_⟩,
        .nearSquare a h t j hq₂ ha ha0 hh ht hq hy hx hv hd hm⟩
      rw [show 4 * y ^ 2 = (2 * y) ^ 2 by ring, hy, hq]
      ring
  · exact Or.inr hh

/-- Appendix A's weighted theorem. The fixed-form consequence remains an
explicit external input alongside ordinary abc. -/
theorem zero_shift_weighted_pell_height
    (hABC : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ OrdinaryABC δ K)
    (hFixed : FixedFormConsequence) :
    ∃ A : ℝ, WeightedPellHeightStatement A (· = 0) := by
  obtain ⟨A₂, h₂⟩ := zero_shift_small_radical_statement (θ := 1 / 2)
    (by norm_num) (by norm_num) (hABC _ (by norm_num)) hFixed
  obtain ⟨A₃, h₃⟩ := zero_shift_small_radical_statement (θ := 1 / 3)
    (by norm_num) (by norm_num) (hABC _ (by norm_num)) hFixed
  exact weighted_pell_height_of_small_radical (A₂ := A₂) (A₃ := A₃) h₂ h₃

end HaiWalsh
