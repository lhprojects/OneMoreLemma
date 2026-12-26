import OML.HaiWalsh.NearSquarePell
import OML.HaiWalsh.RadicalReduction
import OML.HaiWalsh.MinusCubicPell
import OML.HaiWalsh.Separable
import OML.HaiWalsh.PellCoefficientHeight

open Real Polynomial
open scoped Polynomial

namespace HaiWalsh

/-- The first logarithmic estimate in the range where the parameter height
is at most the Pell variable. -/
theorem log_coefficient_le_of_large_y {K M : ℝ} {y v : ℤ}
    (hK : 0 ≤ K) (hM : 2 ≤ M) (hMy : M ≤ y)
    (hlog : log (v : ℝ) ≤ K * (log (2 * (y : ℝ)) + log M)) :
    log (v : ℝ) ≤ (3 * K) * log (y : ℝ) := by
  have hlog2 := log_le_log (by norm_num : (0 : ℝ) < 2) (hM.trans hMy)
  have hlogM := log_le_log (show 0 < M by linarith) hMy
  refine hlog.trans ?_
  have h := mul_le_mul_of_nonneg_left (show log (2 * (y : ℝ)) + log M ≤
      3 * log (y : ℝ) by
    rw [log_mul (by norm_num) (by linarith)]
    linarith only [hlog2, hlogM]) hK
  linarith only [h]

open Polynomial.Chebyshev

/-- At offset one, both signs use their integer fundamental Pell units. In
each case the degree bound applies to the polynomial evaluated at `y`. -/
theorem unit_offset_polynomial_degree_bound {K : ℝ} {y x v : ℤ}
    (hy : 2 ≤ y) (hx : 1 < x) (hv : 0 < v)
    (hlog : log (v : ℝ) ≤ K * log (y : ℝ)) :
    (x ^ 2 - (y ^ 2 + 1) * v ^ 2 = 1 →
      ∃ n : ℕ, 0 < n ∧ x = T y n ∧ v = V y n ∧
        ((V (X : ℚ[X]) n).natDegree : ℝ) ≤ K) ∧
    (x ^ 2 - (y ^ 2 - 1) * v ^ 2 = 1 →
      ∃ d : ℕ, x = (MinusCubic.unit y ^ (d + 1)).x ∧
        v = (U ℤ (d : ℤ)).eval y ∧
        ((U ℤ (d : ℤ)).natDegree : ℝ) ≤ K) := by
  have hyR : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hy0 : (0 : ℝ) < y := zero_lt_one.trans hyR
  have bound (d : ℕ) (hd : y ^ d ≤ v) : (d : ℝ) ≤ K := by
    have hl := log_le_log (pow_pos hy0 d) (show (y : ℝ) ^ d ≤ v by exact_mod_cast hd)
    rw [log_pow] at hl
    exact le_of_mul_le_mul_right (hl.trans hlog) (log_pos hyR)
  constructor
  · intro hp
    let a := Pell.Solution₁.mk (d := y ^ 2 + 1) x v hp
    obtain ⟨n, hn⟩ := (fundamental_isFundamental (by omega : 0 < y)).eq_pow_of_nonneg
      (a := a) (by simpa [a] using (show 0 < x by omega)) (by simpa [a] using hv.le)
    have hxeq : x = (fundamental y ^ n).x := congrArg Pell.Solution₁.x hn
    have hveq : v = (fundamental y ^ n).y := congrArg Pell.Solution₁.y hn
    have hn0 : 0 < n := by by_contra! h; simp [show n = 0 by omega] at hxeq; omega
    have he := hveq.trans (fundamental_pow y n).2
    refine ⟨n, hn0, hxeq.trans (fundamental_pow y n).1, he, ?_⟩
    rw [natDegree_V hn0]
    apply bound
    rw [he]
    exact (pow_le_pow_left₀ (by omega : 0 ≤ y) (by omega : y ≤ 2 * y) _).trans
      (V_growth (by omega) hn0)
  · intro hp
    let a := Pell.Solution₁.mk (d := y ^ 2 - 1) x v hp
    obtain ⟨n, hn⟩ := (MinusCubic.unit_isFundamental hy).eq_pow_of_nonneg
      (a := a) (by simpa [a] using (show 0 < x by omega)) (by simpa [a] using hv.le)
    have hxeq : x = (MinusCubic.unit y ^ n).x := congrArg Pell.Solution₁.x hn
    have hveq : v = (MinusCubic.unit y ^ n).y := congrArg Pell.Solution₁.y hn
    cases n with
    | zero => simp at hxeq; omega
    | succ d =>
      have he := hveq.trans (MinusCubic.pow_coeff y d)
      refine ⟨d, hxeq, he, ?_⟩
      rw [natDegree_U_natCast]
      exact bound d (he ▸ (MinusCubic.coefficient_bounds hy d).1)

/-- Convert the coefficient's logarithmic bound to a bound on the actual
Pell coefficient polynomial. This step is shared by the two first estimates. -/
theorem bounded_pell_polynomial_of_log_le {K : ℝ} {q y x v ε : ℤ}
    (hq : 2 ≤ q) (hqy : q ≤ y) (hx : 1 < x) (hv : 0 < v) (hε : ε = -1 ∨ ε = 1)
    (hD : 0 < y ^ 2 + ε * q) (hp : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1)
    (hdvd : q ∣ 4 * y ^ 2) (hlogv : log (v : ℝ) ≤ K * log (y : ℝ)) :
    ∃ (a h t : ℤ) (j : ℕ), Squarefree a ∧ 0 < a ∧ 0 < h ∧ 0 < t ∧
      q = a * h ^ 2 ∧ 2 * y = a * t * h ∧
      (NearSquarePell.unit a t ε ^ (j + 1)).trace = 2 * x ∧
      (NearSquarePell.numeratorPoly a ε j).eval t = h * v ∧
      ((NearSquarePell.numeratorPoly a ε j).natDegree : ℝ) ≤ 4 * K + 3 := by
  have hqn : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hyn : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hdvdn : q.toNat ∣ 4 * y.toNat ^ 2 := by
    exact_mod_cast (show (q.toNat : ℤ) ∣ 4 * (y.toNat : ℤ) ^ 2 by rwa [hqn, hyn])
  obtain ⟨a, h, t, ha, ha0, hh0, ht0, hq', hy'⟩ := NearSquarePell.offset_decomposition
    (by omega : 0 < q.toNat) (by omega : 0 < y.toNat) hdvdn
  have hqZ : q = (a : ℤ) * (h : ℤ) ^ 2 := by
    rw [← hqn]; exact_mod_cast hq'
  have hyZ : 2 * y = (a : ℤ) * (t : ℤ) * (h : ℤ) := by
    rw [← hyn]; exact_mod_cast hy'
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha0
  have hhZ : (0 : ℤ) < h := by exact_mod_cast hh0
  have htZ : (0 : ℤ) < t := by exact_mod_cast ht0
  have hdisc : 0 < NearSquarePell.discr a t ε := by
    have he := NearSquarePell.discr_relation hqZ hyZ (ε := ε)
    by_contra! hbad
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (h : ℤ)) hbad
    linarith
  obtain ⟨j, htrace, heval⟩ :=
    (NearSquarePell.positive_pell_polynomial_iff haZ hhZ htZ hε hqZ hyZ hD).mp
      ⟨by omega, hv, hp⟩
  have hdeg := NearSquarePell.numerator_degree_le_of_log_le
    haZ hhZ htZ hε hqZ hyZ hq hqy hdisc hv j heval hlogv
  exact ⟨a, h, t, j, by simpa [← Int.squarefree_natAbs] using ha,
    haZ, hhZ, htZ, hqZ, hyZ, htrace, heval, hdeg⟩

/-- In the large divisible range with offset at least two, the first quartic
estimate bounds the degree of the actual integral Pell coefficient polynomial. -/
theorem exists_bounded_pell_polynomial_of_quartic {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hEstimate : RadicalQuarticEstimate ((1 - θ) / 2) C) :
    ∃ L : ℕ, ∀ {B : ℝ} {q y x v w s ε : ℤ},
      2 ≤ q → 1 < x → 0 < v → 0 < w → (ε = -1 ∨ ε = 1) →
      0 < y ^ 2 + ε * q → 1 ≤ B → 2 + (q : ℝ) + s.natAbs + B ≤ y →
      v = w + s → x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1 → q ∣ 4 * y ^ 2 →
      ((UniqueFactorizationMonoid.radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      ∃ (a h t : ℤ) (j : ℕ), Squarefree a ∧ 0 < a ∧ 0 < h ∧ 0 < t ∧
        q = a * h ^ 2 ∧ 2 * y = a * t * h ∧
        (NearSquarePell.unit a t ε ^ (j + 1)).trace = 2 * x ∧
        (NearSquarePell.numeratorPoly a ε j).eval t = h * v ∧
        (NearSquarePell.numeratorPoly a ε j).natDegree ≤ L := by
  obtain ⟨K, hK, hlog⟩ := radical_quartic_log_bound_uniform hC hθ hθ1 hEstimate
  obtain ⟨L, hL⟩ := exists_nat_ge (4 * (3 * K) + 3)
  refine ⟨L, ?_⟩
  intro B q y x v w s ε hq hx hv hw hε hD hB hMy hs hp hdvd hrad
  let M : ℝ := 2 + q + s.natAbs + B
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsR : (0 : ℝ) ≤ s.natAbs := by positivity
  have hqy : q ≤ y := by exact_mod_cast (show (q : ℝ) ≤ y by linarith)
  have hy : 1 ≤ y := by omega
  have hDy : y ^ 2 + ε * q ≤ y ^ 2 + q := by rcases hε with h | h <;> rw [h] <;> linarith
  have hvLog := hlog hD hDy (by omega) hy (by omega : 0 < x) hv hw hs hp hB hrad
  change _ ≤ K * (log (2 * (y : ℝ)) + log M) at hvLog
  have hlogv := log_coefficient_le_of_large_y hK
    (show 2 ≤ M by dsimp [M]; linarith) hMy hvLog
  obtain ⟨a, h, t, j, ha, ha0, hh0, ht0, hqa, hya, htrace, heval, hdeg⟩ :=
    bounded_pell_polynomial_of_log_le hq hqy hx hv hε hD hp hdvd hlogv
  exact ⟨a, h, t, j, ha, ha0, hh0, ht0, hqa, hya, htrace, heval,
    by exact_mod_cast hdeg.trans hL⟩

/-- The second moving estimate for the actual near-square polynomials with
offset at least two. The ordinary degree is the squarefree degree in this range. -/
theorem near_square_parameter_bound_of_moving {θ : ℝ} {D : ℕ} (hθ : 0 ≤ θ)
    (hEstimate : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ SquarefreeMovingEstimate r η C) :
    ∃ A : ℝ, ∀ {B : ℝ} {a h t w s ε : ℤ} {j : ℕ},
      0 < a → 0 < h → 0 < t → 0 < w → (ε = -1 ∨ ε = 1) →
      2 ≤ a * h ^ 2 → 1 ≤ B →
      (NearSquarePell.numeratorPoly a ε j).natDegree ≤ D →
      0 < ((NearSquarePell.numeratorPoly a ε j).natDegree : ℝ) - 1 -
        θ * (NearSquarePell.numeratorPoly a ε j).natDegree →
      (NearSquarePell.numeratorPoly a ε j).eval t = h * (w + s) →
      ((UniqueFactorizationMonoid.radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      (t : ℝ) ≤ (2 + ((a * h ^ 2 : ℤ) : ℝ) + s.natAbs + B) ^ A := by
  obtain ⟨A, hbound⟩ := uniform_parameter_bound_of_squarefree_moving_estimate
    (D := D + 1) (H := 2 * ((D + 1 : ℕ) : ℝ) + 2) hθ (by positivity) hEstimate
  refine ⟨A, ?_⟩
  intro B a h t w s ε j ha hh ht hw hε hq hB hd hm he hr
  let q := a * h ^ 2
  let M : ℝ := 2 + (q : ℝ) + s.natAbs + B
  let P := NearSquarePell.numeratorPoly a ε j
  let f := P - C (h * s)
  have hP : 0 < P.natDegree := by
    by_contra! hz
    have hz' : P.natDegree = 0 := by omega
    change 0 < (P.natDegree : ℝ) - 1 - θ * P.natDegree at hm
    norm_num [hz'] at hm
  have hfdeg : f.natDegree = P.natDegree := by
    dsimp [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_C])]
  have hj : j ≤ D + 1 := by
    rw [NearSquarePell.numeratorPoly_natDegree ha.ne'] at hd
    split_ifs at hd <;> omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have haR : (a : ℝ) ≤ q := by
    have h : (1 : ℤ) ≤ h ^ 2 := by nlinarith only [sq_nonneg (h - 1), show 1 ≤ h by omega]
    exact_mod_cast (show a ≤ q by simpa [q] using mul_le_mul_of_nonneg_left h ha.le)
  have hhR : (h : ℝ) ≤ q := by
    have hh2 : h ≤ h ^ 2 := by nlinarith only [sq_nonneg (h - 1), show 1 ≤ h by omega]
    have h' : h ^ 2 ≤ q := by
      exact le_mul_of_one_le_left (sq_nonneg h) (by omega : 1 ≤ a)
    exact_mod_cast hh2.trans h'
  have hu : ((a.natAbs + 3 : ℕ) : ℝ) ≤ M ^ 2 := by
    push_cast
    rw [show (a.natAbs : ℝ) = a by rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha.le]]
    nlinarith only [hM, sq_nonneg (M - 2),
      show (a : ℝ) + 3 ≤ M by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]]
  have hhs : (h.natAbs : ℝ) * s.natAbs ≤ M ^ 2 := by
    rw [show (h.natAbs : ℝ) = h by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hh.le], pow_two]
    have hsM : (s.natAbs : ℝ) ≤ M := by dsimp [M]; linarith
    exact mul_le_mul (hhR.trans (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]))
      hsM (by positivity) (by linarith)
  have hc : (polynomialCoefficientHeight f : ℝ) ≤
      2 * ((a.natAbs + 3 : ℕ) : ℝ) ^ j + (h.natAbs : ℝ) * s.natAbs := by
    have hc' : (polynomialCoefficientHeight f : ℝ) ≤
        ((a.natAbs + 3 : ℕ) : ℝ) ^ j + (h.natAbs : ℝ) * s.natAbs := by
      exact_mod_cast shifted_numerator_coefficientHeight_le a ε h s j hε
    linarith only [hc', (show 0 ≤ ((a.natAbs + 3 : ℕ) : ℝ) ^ j by positivity)]
  have hheight := log_coefficientHeight_of_growth hM hu (by omega : 0 < D + 1) hj hhs hc
  have hsep := near_square_shift_separable ha hh hq hε (s := s) j
  have hfval : f.eval t = h * w := by
    simp only [f, eval_sub, eval_C]
    change P.eval t = _ at he
    rw [he]
    ring
  change P.natDegree ≤ D at hd
  change (t : ℝ) ≤ M ^ A
  exact hbound ht hh hw (by linarith) hM (hhR.trans (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]))
    (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs])
    (by rw [hfdeg]; omega) (by rw [hfdeg]; omega) hsep (Or.inl rfl)
    (by rwa [hfdeg]) hfval hheight hr

/-- The second moving estimate at the unit-offset coefficient polynomials.
It yields a uniform bound when the degree margin is positive, and records the
exact squarefree degree in the minus case. -/
theorem unit_offset_parameter_bound_of_moving {θ : ℝ} {D : ℕ} (hθ : 0 ≤ θ)
    (hEstimate : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ SquarefreeMovingEstimate r η C) :
    ∃ A : ℝ, ∀ {B : ℝ} {y w s : ℤ}, 0 < y → 0 < w → 1 ≤ B →
      ((UniqueFactorizationMonoid.radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      (let M : ℝ := 3 + s.natAbs + B
       (∀ n : ℕ, 0 < n → (V (X : ℚ[X]) n).natDegree ≤ D →
         V y n = w + s → 0 < ((V (X : ℚ[X]) n).natDegree : ℝ) - 1 -
           θ * (V (X : ℚ[X]) n).natDegree → (y : ℝ) ≤ M ^ A) ∧
       (∀ d : ℕ, 2 ≤ d → d ≤ D → (U ℤ (d : ℤ)).eval y = w + s →
         ∃ r : ℕ, ((r = d ∧ ¬ (Even d ∧ s = ((d : ℤ) / 2).negOnePow)) ∨
           (r + 1 = d ∧ Even d ∧ s = ((d : ℤ) / 2).negOnePow)) ∧
           (((r : ℝ) - 1 ≤ θ * d) ∨ (y : ℝ) ≤ M ^ A))) := by
  obtain ⟨A, hbound⟩ := uniform_parameter_bound_of_squarefree_moving_estimate
    (D := D + 1) (H := 2 * ((D + 1 : ℕ) : ℝ) + 2) hθ (by positivity) hEstimate
  refine ⟨A, ?_⟩
  intro B y w s hy hw hB hr M
  have hs0 : (0 : ℝ) ≤ s.natAbs := by positivity
  have hM : 4 ≤ M := by dsimp [M]; linarith
  have hsM : (s.natAbs : ℝ) ≤ M ^ 2 := by
    have hs : (s.natAbs : ℝ) ≤ M := by dsimp [M]; linarith
    have hMsq : M ≤ M ^ 2 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ M by linarith) (by decide : 1 ≤ 2)
    exact hs.trans hMsq
  have hM2 : 7 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 4)]
  have hone : (1 : ℝ) ≤ M := by linarith
  have hBM : B ≤ M := by dsimp [M]; linarith
  constructor
  · intro n hn hd he hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let f := V (X : ℤ[X]) (j + 1) - C s
    have hmap : (V (X : ℤ[X]) (j + 1)).map (Int.castRingHom ℚ) = V (X : ℚ[X]) (j + 1) := by
      simpa [V] using map_W (Polynomial.mapRingHom (Int.castRingHom ℚ)) (X : ℤ[X]) (2 * (j + 1))
    have hdeg : (V (X : ℤ[X]) (j + 1)).natDegree = (V (X : ℚ[X]) (j + 1)).natDegree := by
      rw [← hmap, natDegree_map_eq_of_injective (Int.cast_injective)]
    have hfdeg : f.natDegree = (V (X : ℚ[X]) (j + 1)).natDegree := by
      dsimp [f]
      rw [natDegree_sub_eq_left_of_natDegree_lt, hdeg]
      rw [natDegree_C, hdeg, natDegree_V hn]
      omega
    have hj : j ≤ D + 1 := by rw [natDegree_V hn] at hd; omega
    have hfval : f.eval y = 1 * w := by
      simp only [f, eval_sub, eval_C, one_mul]
      have h : (V (X : ℤ[X]) (j + 1)).eval y = V y (j + 1) := by
        simpa [V] using map_W (evalRingHom y) (X : ℤ[X]) (2 * (j + 1))
      rw [h, he]
      ring
    have hc : (polynomialCoefficientHeight f : ℝ) ≤ 2 * ((7 : ℕ) : ℝ) ^ j + s.natAbs := by
      exact_mod_cast shifted_V_coefficientHeight_le j s
    have hheight := log_coefficientHeight_of_growth (by linarith) hM2 (by omega : 0 < D + 1)
      hj hsM hc
    have hfd : f.natDegree ≤ D + 1 := hfdeg.trans_le (hd.trans (Nat.le_succ D))
    exact hbound (f := f) (p := f) hy one_pos hw (by linarith) (by linarith)
      (by simpa using hone) hBM hfd hfd (unit_plus_shift_separable hn s)
      (Or.inl rfl) (by rwa [hfdeg]) hfval hheight hr
  · intro d hd hD he
    let f := U ℤ (d : ℤ) - C s
    have hfdeg : f.natDegree = d := by
      dsimp [f]
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_U_natCast]
      rw [natDegree_C, natDegree_U_natCast]
      omega
    obtain ⟨p, hp, hfac⟩ := integer_shifted_U_squarefree_core_exact d hd s
    have hdg : (p.natDegree = d ∧ ¬ (Even d ∧ s = ((d : ℤ) / 2).negOnePow)) ∨
        (p.natDegree + 1 = d ∧ Even d ∧ s = ((d : ℤ) / 2).negOnePow) := by
      rcases hfac with ⟨hf, hpdeg⟩ | ⟨_, h⟩
      · exact Or.inl ⟨hpdeg, (integer_shifted_U_separable_iff d hd s).mp (hf.symm ▸ hp)⟩
      · exact Or.inr h
    refine ⟨p.natDegree, hdg, ?_⟩
    by_cases hm : (p.natDegree : ℝ) - 1 ≤ θ * d
    · exact Or.inl hm
    · right
      have hfval : f.eval y = 1 * w := by simp [f, he]
      have hc' : (polynomialCoefficientHeight f : ℝ) ≤ (3 : ℝ) ^ d + s.natAbs := by
        exact_mod_cast shifted_U_coefficientHeight_le d s
      have hc : (polynomialCoefficientHeight f : ℝ) ≤ 2 * ((3 : ℕ) : ℝ) ^ d + s.natAbs := by
        norm_num at hc' ⊢
        linarith only [hc', (show 0 ≤ (3 : ℝ) ^ d by positivity)]
      have hheight := log_coefficientHeight_of_growth (by linarith)
        (show ((3 : ℕ) : ℝ) ≤ M ^ 2 by norm_num; linarith) (by omega : 0 < D + 1)
        (show d ≤ D + 1 by omega) hsM hc
      exact hbound (f := f) (p := p) hy one_pos hw (by linarith) (by linarith) (by simpa using hone) hBM
        (by rw [hfdeg]; omega) (by rcases hdg with h | h <;> omega)
        hp (hfac.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        (by rw [hfdeg]; linarith only [hm]) hfval hheight hr

end HaiWalsh
