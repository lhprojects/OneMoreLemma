import OML.HaiWalsh.RadicalPellPolynomials

open Real Polynomial Polynomial.Chebyshev UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

/-- The excluded degree ranges in the small-radical theorem. The constructors
record the Pell coefficients so that the weighted-power cases can inspect them. -/
inductive SmallRadicalException (θ : ℝ) (q y x v s ε : ℤ) : Prop
  | degreeZero (hq : q = 1) (hε : ε = -1) (hv : v = 1)
  | unitPlus (n : ℕ) (hq : q = 1) (hε : ε = 1) (hn : 0 < n)
      (hx : x = T y n) (hv : v = V y n)
      (hmargin : ((V (X : ℚ[X]) n).natDegree : ℝ) - 1 ≤ θ * (V (X : ℚ[X]) n).natDegree)
  | unitMinus (d r : ℕ) (hq : q = 1) (hε : ε = -1) (hd : 0 < d)
      (hx : x = (MinusCubic.unit y ^ (d + 1)).x) (hv : v = (U ℤ (d : ℤ)).eval y)
      (hr : (r = d ∧ ¬ (Even d ∧ s = ((d : ℤ) / 2).negOnePow)) ∨
        (r + 1 = d ∧ Even d ∧ s = ((d : ℤ) / 2).negOnePow))
      (hmargin : (r : ℝ) - 1 ≤ θ * d)
  | nearSquare (a h t : ℤ) (j : ℕ) (hq₂ : 2 ≤ q)
      (ha : Squarefree a) (ha0 : 0 < a) (hh : 0 < h) (ht : 0 < t)
      (hq : q = a * h ^ 2) (hy : 2 * y = a * t * h)
      (hx : (NearSquarePell.unit a t ε ^ (j + 1)).trace = 2 * x)
      (hv : (NearSquarePell.numeratorPoly a ε j).eval t = h * v)
      (hd : 0 < (NearSquarePell.numeratorPoly a ε j).natDegree)
      (hmargin : ((NearSquarePell.numeratorPoly a ε j).natDegree : ℝ) - 1 ≤
        θ * (NearSquarePell.numeratorPoly a ε j).natDegree)

/-- Degree zero in the auxiliary order cannot give an original Pell
coefficient for an offset of magnitude at least two. -/
theorem near_square_positive_coefficient_degree {a h t v ε : ℤ} {j : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hv : 0 < v) (hq : 2 ≤ a * h ^ 2)
    (he : (NearSquarePell.numeratorPoly a ε j).eval t = h * v) :
    0 < (NearSquarePell.numeratorPoly a ε j).natDegree := by
  rw [NearSquarePell.numeratorPoly_natDegree ha.ne']
  split_ifs with hs
  · by_contra! hj0
    have hj : j = 0 := by omega
    have he' : h * v = 1 := by
      simpa [NearSquarePell.numeratorPoly, hs, hj, S_zero] using he.symm
    have hhv := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hh.le
    have hh1 : h = 1 := by linarith
    simp [hs.1, hh1] at hq
  · omega

/-- The small-radical height theorem with the manuscript's exception range. -/
def ExactSmallRadicalHeightStatement (θ : ℝ) (A : ℕ) (allowed : ℤ → Prop := fun _ => True) : Prop :=
    ∀ {B : ℝ} {q y x w s ε : ℤ}, allowed s → 1 ≤ q → 1 ≤ y → 1 < x → 2 ≤ w →
      (ε = -1 ∨ ε = 1) → 0 < y ^ 2 + ε * q → 1 ≤ B →
      x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1 →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      ((q = 1 ∧ ε = -1 ∧ |w + s| = 1) ∨
        (0 < w + s ∧ q ∣ 4 * y ^ 2 ∧ SmallRadicalException θ q y x |w + s| s ε)) ∨
        max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (|w + s| : ℤ))) ≤
          (2 + (q : ℝ) + s.natAbs + B) ^ A

/-- The manuscript's small-radical height theorem, with the two specialized
moving-form estimates as its external inputs. -/
theorem small_radical_height_exact {θ C : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hQuartic : RadicalQuarticEstimate ((1 - θ) / 2) C)
    (hMoving : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ SquarefreeMovingEstimate r η c) :
    ∃ A : ℕ, ExactSmallRadicalHeightStatement θ A := by
  obtain ⟨K, hK, hlog⟩ := radical_quartic_log_bound_uniform hC hθ hθ1 hQuartic
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * K)
  obtain ⟨J, hJ⟩ := exists_bounded_pell_polynomial_of_quartic hC hθ hθ1 hQuartic
  let D := max N J
  obtain ⟨U, hU⟩ := unit_offset_parameter_bound_of_moving (D := D) hθ hMoving
  obtain ⟨Q, hQ⟩ := near_square_parameter_bound_of_moving (D := D) hθ hMoving
  obtain ⟨T, hT⟩ := exists_nat_ge (max U Q)
  let A₁ := (2 * (N + 4) + 2) * (N + 1) + 2
  let A₂ := (T + 1) * (N + 1) + 2
  let A := max 4 (max A₁ A₂)
  refine ⟨A, ?_⟩
  intro B q y x w s ε _ hq hy hx hw hε hD hB hp hrad
  let M : ℝ := 2 + (q : ℝ) + s.natAbs + B
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) ≤ s.natAbs := by positivity
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hexp {k : ℕ} (hk : k ≤ A) : M ^ k ≤ M ^ A := pow_le_pow_right₀ hM hk
  by_cases hneg : w + s < 0
  · rw [abs_of_neg hneg]
    rcases negative_shift_height hq hy hx hw hε hneg hB hp with he | hb
    · exact Or.inl (Or.inl ⟨he.1, he.2.1, he.2.2.1⟩)
    · exact Or.inr (hb.trans (hexp (le_max_left ..)))
  have hv : 0 < w + s := lt_of_le_of_ne (le_of_not_gt hneg) (shift_ne_zero_of_pell hx hp).symm
  rw [abs_of_pos hv]
  have hDy : y ^ 2 + ε * q ≤ y ^ 2 + q := by rcases hε with h | h <;> rw [h] <;> linarith
  have hvLog := hlog hD hDy hq hy (by omega : 0 < x) hv (by omega : 0 < w)
    rfl hp hB hrad
  by_cases hcase : (y : ℝ) < M ∨ ¬ q ∣ 4 * y ^ 2
  · have hb := positive_shift_height_of_log_bound hK hN hq hy hx hv (by omega : 0 < w)
      hε rfl hD hB rfl hp hvLog hcase
    exact Or.inr (hb.trans (hexp ((le_max_left A₁ A₂).trans (le_max_right 4 _))))
  push Not at hcase
  obtain ⟨hMy, hdvd⟩ := hcase
  have hMy2 : 2 ≤ M := by dsimp [M]; linarith
  have hy2 : 2 ≤ y := by exact_mod_cast hMy2.trans hMy
  have hyheight (hb : (y : ℝ) ≤ M ^ (T + 1)) :
      max (x : ℝ) (max (y : ℝ) (max (w : ℝ) ((w + s : ℤ) : ℝ))) ≤ M ^ A := by
    have hh := positive_shift_height_of_y_bound hK hN (by omega : 1 ≤ T + 1)
      hq hy hv hε rfl hB rfl hp hvLog hb
    exact hh.trans (hexp ((le_max_right A₁ A₂).trans (le_max_right 4 _)))
  have hbU : M ^ U ≤ M ^ (T + 1) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hM ((le_max_left _ _).trans (hT.trans (by push_cast; linarith)))
  by_cases hq1 : q = 1
  · subst q
    have hMunit : M = 3 + (s.natAbs : ℝ) + B := by dsimp [M]; push_cast; ring
    have hlogY := log_coefficient_le_of_large_y hK hMy2 hMy hvLog
    have hpell := unit_offset_polynomial_degree_bound hy2 hx hv hlogY
    have hU' := hU (B := B) (s := s) (by omega : 0 < y) (by omega : 0 < w) hB hrad
    rcases hε with hminus | hplus
    · have hp' : x ^ 2 - (y ^ 2 - 1) * (w + s) ^ 2 = 1 := by simpa [hminus, sub_eq_add_neg] using hp
      obtain ⟨d, hxd, hvd, hdeg⟩ := hpell.2 hp'
      have hdN : d ≤ N := by
        rw [natDegree_U_natCast] at hdeg
        exact_mod_cast hdeg.trans hN
      rcases d with _ | d
      · exact Or.inl (Or.inl ⟨rfl, hminus, by simpa [U_zero] using hvd⟩)
      · by_cases hd : d + 1 = 1
        · have hd0 : d = 0 := by omega
          subst d
          exact Or.inl (Or.inr ⟨hv, hdvd, .unitMinus 1 1 rfl hminus (by decide) hxd hvd
            (Or.inl ⟨rfl, fun h => (by decide : ¬ Even (1 : ℕ)) h.1⟩)
            (by simpa using hθ)⟩)
        obtain ⟨r, hr, hm | hb⟩ := hU'.2 (d + 1) (by omega)
          (hdN.trans (le_max_left N J)) hvd.symm
        · exact Or.inl (Or.inr ⟨hv, hdvd, .unitMinus (d + 1) r rfl hminus (by omega) hxd hvd hr hm⟩)
        · rw [← hMunit] at hb
          exact Or.inr (hyheight (hb.trans hbU))
    · have hp' : x ^ 2 - (y ^ 2 + 1) * (w + s) ^ 2 = 1 := by simpa [hplus] using hp
      obtain ⟨n, hn, hxn, hvn, hdeg⟩ := hpell.1 hp'
      by_cases hm : ((V (X : ℚ[X]) n).natDegree : ℝ) - 1 ≤ θ * (V (X : ℚ[X]) n).natDegree
      · exact Or.inl (Or.inr ⟨hv, hdvd, .unitPlus n rfl hplus hn hxn hvn hm⟩)
      · have hdN : (V (X : ℚ[X]) n).natDegree ≤ N := by exact_mod_cast hdeg.trans hN
        have hb := hU'.1 n hn (hdN.trans (le_max_left N J)) hvn.symm (by linarith only [lt_of_not_ge hm])
        rw [← hMunit] at hb
        exact Or.inr (hyheight (hb.trans hbU))
  · have hq2 : 2 ≤ q := by omega
    obtain ⟨a, h, t, j, ha, ha0, hh, ht, hqa, hya, hxa, hva, hj⟩ :=
      hJ hq2 hx hv (by omega : 0 < w) hε hD hB hMy rfl hp hdvd hrad
    by_cases hm : ((NearSquarePell.numeratorPoly a ε j).natDegree : ℝ) - 1 ≤
        θ * (NearSquarePell.numeratorPoly a ε j).natDegree
    · have hpdeg := near_square_positive_coefficient_degree ha0 hh hv (hqa ▸ hq2) hva
      exact Or.inl (Or.inr ⟨hv, hdvd, .nearSquare a h t j hq2 ha ha0 hh ht hqa hya hxa hva hpdeg hm⟩)
    · have hb := hQ ha0 hh ht (by omega : 0 < w) hε (hqa ▸ hq2) hB
        (hj.trans (le_max_right N J)) (by linarith only [lt_of_not_ge hm]) hva hrad
      rw [← hqa] at hb
      have htT : (t : ℝ) ≤ M ^ T := hb.trans (by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hM ((le_max_right _ _).trans hT))
      have hqh : a * h ≤ q := by
        rw [hqa, pow_two, ← mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg ha0.le hh.le) (by omega)
      have hyt : (y : ℝ) ≤ (q : ℝ) * t := by
        have hhqt := mul_le_mul_of_nonneg_right hqh ht.le
        exact_mod_cast (show y ≤ q * t by linarith only [hya, hhqt, hy])
      have hqM : (q : ℝ) ≤ M := by dsimp [M]; linarith
      refine Or.inr (hyheight (hyt.trans ?_))
      calc
        (q : ℝ) * t ≤ M * M ^ T := mul_le_mul hqM htT (by positivity) (by linarith)
        _ = M ^ (T + 1) := by rw [pow_succ, mul_comm]

/-- The small-radical theorem in the format used by the weighted deductions. -/
theorem small_radical_height {θ C : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hQuartic : RadicalQuarticEstimate ((1 - θ) / 2) C)
    (hMoving : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ SquarefreeMovingEstimate r η c) :
    ∃ A : ℕ, ∀ {B : ℝ} {q y x w s ε : ℤ}, 1 ≤ q → 1 ≤ y → 1 < x → 2 ≤ w →
      (ε = -1 ∨ ε = 1) → 0 < y ^ 2 + ε * q → 1 ≤ B →
      x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1 →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      SmallRadicalException θ q y x |w + s| s ε ∨
        max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (|w + s| : ℤ))) ≤
          (2 + (q : ℝ) + s.natAbs + B) ^ A := by
  obtain ⟨A, hA⟩ := small_radical_height_exact hθ hθ1 hC hQuartic hMoving
  refine ⟨A, ?_⟩
  intro B q y x w s ε hq hy hx hw hε hD hB hp hr
  rcases hA trivial hq hy hx hw hε hD hB hp hr with (⟨hq, hε, hv⟩ | ⟨_, _, he⟩) | hh
  · exact Or.inl (.degreeZero hq hε hv)
  · exact Or.inl he
  · exact Or.inr hh

end HaiWalsh
