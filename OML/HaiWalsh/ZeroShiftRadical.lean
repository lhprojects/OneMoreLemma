import OML.HaiWalsh.RadicalReduction
import OML.HaiWalsh.ScaledChebyshev
import OML.HaiWalsh.SquarefreeHeight

open Real UniqueFactorizationMonoid

namespace HaiWalsh

/-- The ordinary abc inequality over the positive integers. In the equation
`a+b=c`, coprimality of `a,b` is equivalent to pairwise coprimality. -/
def OrdinaryABC (δ K : ℝ) : Prop :=
  ∀ a b c : ℤ, 0 < a → 0 < b → a + b = c → IsCoprime a b →
    (c : ℝ) ≤ K * ((radical (a * b * c).natAbs : ℕ) : ℝ) ^ (1 + δ)

/-- The first logarithmic estimate in Appendix A, derived from ordinary abc
with the first term equal to one. -/
theorem zero_shift_radical_log_bound {δ K θ B : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hK : 0 < K)
    (habc : OrdinaryABC δ K) {D x w : ℤ}
    (hD : 0 < D) (hx : 0 < x) (hw : 0 < w)
    (hpell : x ^ 2 - D * w ^ 2 = 1) (hB : 0 < B)
    (hrad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    (1 - δ - (1 + δ) * θ) * log (w : ℝ) ≤
      log K + (1 + δ) * (log (D : ℝ) + log B) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have he : 1 + D * w ^ 2 = x ^ 2 := by linarith only [hpell]
  have h := habc 1 (D * w ^ 2) (x ^ 2) one_pos (by positivity) he isCoprime_one_left
  simp only [one_mul, Int.cast_pow] at h
  have hdvd : ((radical (D * w ^ 2 * x ^ 2).natAbs : ℕ) : ℝ) ≤
      (D : ℝ) * (x : ℝ) * (radical w.natAbs : ℕ) := by
    have hr : radical (D * w ^ 2 * x ^ 2).natAbs ≤
        D.natAbs * x.natAbs * radical w.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        show D.natAbs * w.natAbs ^ 2 * x.natAbs ^ 2 =
          D.natAbs * (w.natAbs * x.natAbs) ^ 2 by ring]
      calc
        _ ≤ radical D.natAbs * radical ((w.natAbs * x.natAbs) ^ 2) :=
          nat_radical_mul_le
        _ = radical D.natAbs * radical (w.natAbs * x.natAbs) := by
          rw [radical_pow _ two_ne_zero]
        _ ≤ D.natAbs * (radical w.natAbs * x.natAbs) :=
          Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hD.ne'))
            (nat_radical_mul_le.trans (Nat.mul_le_mul_left _
              (Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hx.ne'))))
        _ = _ := by ring
    calc
      _ ≤ (D.natAbs : ℝ) * (x.natAbs : ℝ) * (radical w.natAbs : ℕ) := by exact_mod_cast hr
      _ = _ := by
        rw [show (D.natAbs : ℝ) = D by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hD.le],
          show (x.natAbs : ℝ) = x by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hx.le]]
  have hb : ((radical (D * w ^ 2 * x ^ 2).natAbs : ℕ) : ℝ) ≤
      (D : ℝ) * (x : ℝ) * (B * (w : ℝ) ^ θ) :=
    hdvd.trans (mul_le_mul_of_nonneg_left hrad (by positivity))
  have hrpow := rpow_le_rpow (by positivity) hb (show 0 ≤ 1 + δ by linarith)
  have hlog := log_le_log (sq_pos_of_pos hx0)
    (h.trans (mul_le_mul_of_nonneg_left hrpow hK.le))
  rw [log_pow, log_mul hK.ne' (rpow_pos_of_pos (by positivity) _).ne',
    log_rpow (by positivity), log_mul (mul_ne_zero hD0.ne' hx0.ne')
      (by positivity : B * (w : ℝ) ^ θ ≠ 0),
    log_mul hD0.ne' hx0.ne', log_mul hB.ne' (rpow_pos_of_pos hw0 θ).ne',
    log_rpow hw0] at hlog
  have hxw : (w : ℝ) ≤ x := by
    apply le_of_sq_le_sq _ hx0.le
    have heR : (x : ℝ) ^ 2 - (D : ℝ) * (w : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    nlinarith only [heR, mul_nonneg (show 0 ≤ (D : ℝ) - 1 by linarith) (sq_nonneg (w : ℝ))]
  have hl := mul_le_mul_of_nonneg_left (log_le_log hw0 hxw)
    (show 0 ≤ 1 - δ by linarith)
  push_cast at hlog
  linarith only [hlog, hl]

/-- The uniform zero-shift bound in the format consumed by the first
height reduction, with a choice of positive tolerance in ordinary abc. -/
theorem zero_shift_radical_log_bound_uniform {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (habc : ∃ K : ℝ, 0 < K ∧ OrdinaryABC ((1 - θ) / 4) K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {B : ℝ} {D x w y q : ℤ},
      0 < D → D ≤ y ^ 2 + q → 1 ≤ q → 1 ≤ y → 0 < x → 0 < w →
      x ^ 2 - D * w ^ 2 = 1 → 1 ≤ B →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      log (w : ℝ) ≤ A * (log (2 * (y : ℝ)) + log (2 + q + B)) := by
  obtain ⟨K, hK, hABC⟩ := habc
  let δ : ℝ := (1 - θ) / 4
  let γ : ℝ := 1 - δ - (1 + δ) * θ
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hγ : 0 < γ := by
    dsimp [γ, δ]
    nlinarith only [hθ, hθ1, mul_pos (show 0 < 1 - θ by linarith)
      (show 0 < 3 - θ by linarith)]
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let A := (3 * (1 + δ) + max 0 (log K) / log 2) / γ
  refine ⟨A, div_nonneg (by positivity) hγ.le, ?_⟩
  intro B D x w y q hD hDy hq hy hx hw hp hB hr
  let M : ℝ := 2 + q + B
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDyR : (D : ℝ) ≤ (y : ℝ) ^ 2 + q := by exact_mod_cast hDy
  have hM : 2 ≤ M := by dsimp [M]; linarith
  have hM0 : 0 < M := by linarith
  have hy0 : (0 : ℝ) < 2 * y := by linarith
  have hDle : (D : ℝ) ≤ (2 * (y : ℝ) * M) ^ 2 := by
    have hqy : (y : ℝ) + q ≤ 2 * (y : ℝ) * M := by
      have h := mul_nonneg (show 0 ≤ (y : ℝ) - 1 by linarith)
        (show 0 ≤ M - 1 by linarith)
      dsimp [M] at h ⊢
      linarith only [h, hyR, hqR, hB]
    have hsum : (D : ℝ) ≤ ((y : ℝ) + q) ^ 2 := by
      nlinarith only [hDyR, hqR, sq_nonneg ((q : ℝ) - 1),
        mul_nonneg (show 0 ≤ (y : ℝ) by linarith) (show 0 ≤ (q : ℝ) by linarith)]
    exact hsum.trans (pow_le_pow_left₀ (by linarith) hqy 2)
  have hlogD := log_le_log hDR hDle
  rw [log_pow, log_mul hy0.ne' hM0.ne'] at hlogD
  have hlogB := log_le_log (show 0 < B by linarith) (show B ≤ M by dsimp [M]; linarith)
  have hly := log_nonneg (show 1 ≤ 2 * (y : ℝ) by linarith)
  have herror := mul_le_mul_of_nonneg_left
    (show log (D : ℝ) + log B ≤ 3 * (log (2 * (y : ℝ)) + log M) by
      push_cast at hlogD
      linarith only [hlogD, hlogB, hly])
    (show 0 ≤ 1 + δ by linarith)
  have hlogM := log_le_log (by norm_num : (0 : ℝ) < 2) hM
  have hconstant : log K ≤ (max 0 (log K) / log 2) * (log (2 * (y : ℝ)) + log M) := by
    refine (le_max_right (0 : ℝ) (log K)).trans ?_
    have h := mul_le_mul_of_nonneg_left (show log 2 ≤ log (2 * (y : ℝ)) + log M by
      linarith only [hlogM, hly]) (show 0 ≤ max 0 (log K) / log 2 by positivity)
    rwa [div_mul_cancel₀ _ hlog2.ne'] at h
  have h := zero_shift_radical_log_bound hδ hδ1 hK hABC hD hx hw hp (by linarith) hr
  change γ * _ ≤ _ at h
  change log (w : ℝ) ≤ A * (log (2 * (y : ℝ)) + log M)
  dsimp only [A]
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith only [h, herror, hconstant]

open Polynomial Polynomial.Chebyshev
open scoped Polynomial

/-- The fixed dehomogenized form used in the scaled branch of Appendix A. -/
noncomputable def zeroShiftScaledPolynomial (ε : ℤ) (j : ℕ) : ℤ[X] :=
  X * (S ℤ (j : ℤ)).comp (C (2 * ε) + X)

/-- The factor `X` adds a distinct simple root to the translated Chebyshev polynomial. -/
theorem zero_shift_scaled_separable {ε : ℤ} (hε : ε = -1 ∨ ε = 1) (j : ℕ) :
    ((zeroShiftScaledPolynomial ε j).map (Int.castRingHom ℚ)).Separable := by
  let p : ℚ[X] := (S ℚ (j : ℤ)).comp (X + C (2 * (ε : ℚ)))
  have hp : p.Separable := by
    simpa [p] using separable_comp_affine (S_rat_separable j) (one_ne_zero : (1 : ℚ) ≠ 0)
      (2 * (ε : ℚ))
  have hp0 : p.eval 0 ≠ 0 := by
    dsimp [p]
    rw [eval_comp, eval_add, eval_X, eval_C, zero_add]
    have hj : ((j : ℤ) : ℚ) + 1 ≠ 0 := by
      rw [← Int.cast_one, ← Int.cast_add]
      exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
    rcases hε with rfl | rfl
    · norm_num only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      rw [S_eval_neg_two]
      exact mul_ne_zero (by exact_mod_cast Units.ne_zero ((j : ℤ).negOnePow)) hj
    · norm_num only [Int.cast_one, mul_one]
      rw [S_eval_two]
      exact hj
  have hc : IsCoprime X p := by
    rcases (irreducible_X : Irreducible (X : ℚ[X])).isCoprime_or_dvd p with h | h
    · exact h
    · exact (hp0 (by simpa [X_dvd_iff, coeff_zero_eq_eval_zero] using h)).elim
  have hmap : (zeroShiftScaledPolynomial ε j).map (Int.castRingHom ℚ) = X * p := by
    simp [p, zeroShiftScaledPolynomial, map_comp, map_S, Polynomial.C_ofNat]
    rw [add_comm]
  rw [hmap]
  exact separable_X.mul hp hc

theorem zero_shift_scaled_natDegree (ε : ℤ) (j : ℕ) :
    (zeroShiftScaledPolynomial ε j).natDegree = j + 1 := by
  let L : ℤ[X] := C (2 * ε) + X
  have hL : L.natDegree = 1 := by
    change (C (2 * ε) + X : ℤ[X]).natDegree = 1
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X]; decide)]
    exact natDegree_X
  have hs := monic_degree_S j
  have hdeg := natDegree_eq_of_degree_eq_some hs.2
  have hc : ((S ℤ (j : ℤ)).comp L).natDegree = j := by rw [natDegree_comp, hdeg, hL, mul_one]
  have hne : (S ℤ (j : ℤ)).comp L ≠ 0 := by
    intro hz
    rcases comp_eq_zero_iff.mp hz with hp | ⟨_, hzero⟩
    · exact hs.1.ne_zero hp
    · have h := congrArg natDegree hzero
      rw [hL, natDegree_C] at h
      omega
  change (X * (S ℤ (j : ℤ)).comp L).natDegree = j + 1
  rw [natDegree_X_mul hne, hc]

/-- Fixed-form radical inequality after adding a root at infinity. The
constant can depend on the input polynomial and the tolerance. -/
def FixedFormEstimate (p : ℤ[X]) (η C : ℝ) : Prop :=
  ∀ t : ℤ, 0 < t → p.eval t ≠ 0 →
    ((p.natDegree : ℝ) - 1 - η) * log (t : ℝ) ≤
      log ((radical (p.eval t).natAbs : ℕ) : ℝ) + C

/-- The fixed-form consequence of ordinary abc used in Appendix A.
The constant is allowed to depend on the polynomial. -/
def FixedFormConsequence : Prop :=
  ∀ p : ℤ[X], 2 ≤ p.natDegree → (p.map (Int.castRingHom ℚ)).Separable →
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ FixedFormEstimate p η C

theorem uniform_fixed_form_consequence {η : ℝ} (hη : 0 < η)
    (hFixed : FixedFormConsequence) (forms : Finset ℤ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ forms, 2 ≤ p.natDegree →
      (p.map (Int.castRingHom ℚ)).Separable → FixedFormEstimate p η C := by
  classical
  induction forms using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert p forms hp ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    have hex : ∃ D : ℝ, 0 ≤ D ∧ (2 ≤ p.natDegree →
        (p.map (Int.castRingHom ℚ)).Separable → FixedFormEstimate p η D) := by
      by_cases h : 2 ≤ p.natDegree ∧ (p.map (Int.castRingHom ℚ)).Separable
      · obtain ⟨D, hD, hest⟩ := hFixed p h.1 h.2 η hη
        exact ⟨D, hD, fun _ _ => hest⟩
      · exact ⟨0, le_rfl, fun hd hs => (h ⟨hd, hs⟩).elim⟩
    obtain ⟨D, hD, hnew⟩ := hex
    refine ⟨max C D, hC.trans (le_max_left ..), ?_⟩
    intro f hf hd hs t ht hv
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact (hnew hd hs t ht hv).trans (add_le_add_right (le_max_right ..) _)
    · exact (hprev f hf hd hs t ht hv).trans (add_le_add_right (le_max_left ..) _)

/-- The first fixed-form application in Appendix A, for a coefficient
polynomial that is independent of the discriminant scaling parameter. -/
theorem zero_shift_unscaled_fixed_form_bound {p : ℤ[X]} {t h w : ℤ} {η C B θ : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hw : 0 < w) (hB : 0 < B)
    (heval : p.eval t = h * w) (hfixed : FixedFormEstimate p η C)
    (hrad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    ((p.natDegree : ℝ) - 1 - η) * log (t : ℝ) ≤
      log (h : ℝ) + log B + θ * log (w : ℝ) + C := by
  have hn : p.eval t ≠ 0 := by rw [heval]; positivity
  have hdiv : p.eval t ∣ h * w := heval ▸ dvd_rfl
  have hl := log_radical_le_of_dvd_product hh hw hB hdiv hrad
  linarith only [hfixed t ht hn, hl]

/-- At the rescaled integral parameter, the fixed polynomial gives `a*t*h*w`. -/
theorem zero_shift_scaled_evaluation {a t h w ε : ℤ} {j : ℕ}
    (hscaled : ¬(a = 1 ∧ ε = -1)) (heval : (NearSquarePell.numeratorPoly a ε j).eval t = h * w) :
    (zeroShiftScaledPolynomial ε j).eval (a * t ^ 2) = a * t * h * w := by
  simp only [NearSquarePell.numeratorPoly, ite_eq_right hscaled, eval_mul, eval_X, eval_comp,
    eval_add, eval_C, eval_pow] at heval
  simp only [zeroShiftScaledPolynomial, eval_mul, eval_X, eval_comp, eval_add, eval_C]
  rw [add_comm (2 * ε)]
  calc
    _ = a * t * (t * (S ℤ (j : ℤ)).eval (a * t ^ 2 + 2 * ε)) := by ring
    _ = _ := by rw [heval]; ring

/-- Divisibility of the original coefficient by `t` removes the extra copy of
that factor from the radical of the fixed-form evaluation. -/
theorem zero_shift_scaled_value_dvd {a t h w ε : ℤ} {j : ℕ}
    (hscaled : ¬(a = 1 ∧ ε = -1)) (heval : (NearSquarePell.numeratorPoly a ε j).eval t = h * w) :
    (zeroShiftScaledPolynomial ε j).eval (a * t ^ 2) ∣ a * (h * w) ^ 2 := by
  have ht : t ∣ h * w := by
    rw [← heval]
    simp [NearSquarePell.numeratorPoly, hscaled, eval_comp]
  obtain ⟨k, hk⟩ := ht
  refine ⟨k, ?_⟩
  rw [zero_shift_scaled_evaluation hscaled heval, pow_two]
  linear_combination a * (h * w) * hk

/-- The second logarithmic inequality in the scaled branch of Appendix A. -/
theorem zero_shift_scaled_fixed_form_bound {a t h w ε : ℤ} {j : ℕ} {η C B θ : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hh : 0 < h) (hw : 0 < w) (hB : 0 < B)
    (hη : η ≤ (j : ℝ)) (hscaled : ¬(a = 1 ∧ ε = -1))
    (heval : (NearSquarePell.numeratorPoly a ε j).eval t = h * w)
    (hfixed : FixedFormEstimate (zeroShiftScaledPolynomial ε j) η C)
    (hrad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    2 * ((j : ℝ) - η) * log (t : ℝ) ≤
      log (a : ℝ) + log (h : ℝ) + log B + θ * log (w : ℝ) + C := by
  let z : ℤ := a * t ^ 2
  let u := (zeroShiftScaledPolynomial ε j).eval z
  have hz : 0 < z := by dsimp [z]; positivity
  have hu : 0 < u := by
    change 0 < (zeroShiftScaledPolynomial ε j).eval (a * t ^ 2)
    rw [zero_shift_scaled_evaluation hscaled heval]
    positivity
  have hdiv : u ∣ (a * h * w) ^ 2 :=
    (zero_shift_scaled_value_dvd hscaled heval).trans ⟨a, by ring⟩
  have hdivNat := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_pow] at hdivNat
  have hprod : 0 < a * h * w := by positivity
  have hdvd := radical_dvd_radical hdivNat
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hprod.ne'))
  rw [radical_pow _ two_ne_zero] at hdvd
  have hlogu := log_le_log (Nat.cast_pos.mpr (Nat.radical_pos u.natAbs))
    (show ((radical u.natAbs : ℕ) : ℝ) ≤ (radical (a * h * w).natAbs : ℕ) by
      exact_mod_cast Nat.le_of_dvd (Nat.radical_pos _) hdvd)
  have hlogprod := log_radical_le_of_dvd_product (mul_pos ha hh) hw hB dvd_rfl hrad
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  rw [Int.cast_mul, log_mul haR.ne' hhR.ne'] at hlogprod
  have hmove := hfixed z hz hu.ne'
  change _ ≤ log ((radical u.natAbs : ℕ) : ℝ) + C at hmove
  rw [zero_shift_scaled_natDegree, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hmove
  have hlogz : 2 * log (t : ℝ) ≤ log (z : ℝ) := by
    dsimp [z]
    rw [Int.cast_mul, Int.cast_pow, log_mul haR.ne' (pow_pos htR 2).ne', log_pow]
    push_cast
    linarith only [log_nonneg ha1]
  have hscale := mul_le_mul_of_nonneg_left hlogz (sub_nonneg.mpr hη)
  linarith only [hmove, hscale, hlogu, hlogprod]

/-- A common parameter exponent for either fixed-form application, once
the finite collection of forms and the coefficient bound have been specified. -/
theorem uniform_zero_shift_parameter_bound {θ H : ℝ} {D : ℕ} (hθ : 0 ≤ θ)
    (hFixed : FixedFormConsequence) (forms : Finset ℤ[X]) :
    ∃ A : ℝ, ∀ {p : ℤ[X]} {h w t : ℤ} {B M : ℝ},
      0 < h → 0 < t → 0 < w → 0 < B → 2 ≤ M → (h : ℝ) ≤ M → B ≤ M →
      p.natDegree ≤ D → 0 < (p.natDegree : ℝ) - 1 - θ * p.natDegree →
      p.eval t = h * w → log (polynomialCoefficientHeight p : ℝ) ≤ H * log M →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      ((p ∈ forms ∧ (p.map (Int.castRingHom ℚ)).Separable) ∨
        ∃ (a ε : ℤ) (j : ℕ), 0 < a ∧ (a : ℝ) ≤ M ∧ (ε = -1 ∨ ε = 1) ∧
          ¬(a = 1 ∧ ε = -1) ∧ p = NearSquarePell.numeratorPoly a ε j ∧
          zeroShiftScaledPolynomial ε j ∈ forms) →
      (t : ℝ) ≤ M ^ A := by
  obtain ⟨η, hη, hm⟩ := exists_uniform_squarefree_margin θ D
  obtain ⟨C, hC, hest⟩ := uniform_fixed_form_consequence
    (show 0 < η / 2 by linarith) hFixed forms
  let E := H + log ((D : ℝ) + 1) / log 2
  let A := max 0 (3 + θ * E + C / log 2) / η
  refine ⟨A, ?_⟩
  intro p h w t B M hh ht hw hB hM hhM hBM hd hmargin heval hheight hrad hform
  have hm' := hm p.natDegree p.natDegree hd hd hmargin
  have hdeg : 2 ≤ p.natDegree := by
    by_contra! h
    have hc : (p.natDegree : ℝ) ≤ 1 := by exact_mod_cast (show p.natDegree ≤ 1 by omega)
    linarith only [hmargin, hc, mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) p.natDegree)]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hM0 : 0 < M := by linarith
  have hlogh := log_le_log hhR hhM
  have hlogB := log_le_log hB hBM
  have hlogM := log_nonneg (show 1 ≤ M by linarith)
  have hlog2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have h2M := log_le_log (by norm_num : (0 : ℝ) < 2) hM
  have hconst := mul_le_mul_of_nonneg_left h2M (div_nonneg hC hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at hconst
  have hEval := log_eval_bound_of_coefficientHeight (show 1 ≤ h by omega) hw
    (show 1 ≤ t by omega) hM hd heval hheight
  have hEvalθ := mul_le_mul_of_nonneg_left hEval hθ
  have hmain : ((p.natDegree : ℝ) - 1 - η) * log (t : ℝ) ≤
      3 * log M + θ * log (w : ℝ) + C := by
    rcases hform with ⟨hmem, hsep⟩ | ⟨a, ε, j, ha, haM, hε, hscaled, heq, hmem⟩
    · have h := zero_shift_unscaled_fixed_form_bound ht hh hw hB heval
        (hest p hmem hdeg hsep) hrad
      have hηt := mul_nonneg hη.le (log_nonneg ht1)
      linarith only [h, hlogh, hlogB, hlogM, hηt]
    · have hdj : p.natDegree = 2 * j + 1 := by
        rw [heq, NearSquarePell.numeratorPoly_natDegree ha.ne', ite_eq_right hscaled]
      have hjq : 1 ≤ j := by omega
      have hη' : η / 2 ≤ (j : ℝ) := by
        have hθd := mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) p.natDegree)
        rw [hdj] at hm' hθd
        push_cast at hm' hθd
        linarith only [hm', hθd, hη]
      have hdeg' : 2 ≤ (zeroShiftScaledPolynomial ε j).natDegree := by
        rw [zero_shift_scaled_natDegree]
        omega
      have h := zero_shift_scaled_fixed_form_bound ha ht hh hw hB hη' hscaled
        (heq ▸ heval) (hest _ hmem hdeg' (zero_shift_scaled_separable hε j)) hrad
      rw [hdj]
      push_cast
      have halog := log_le_log (show (0 : ℝ) < a by exact_mod_cast ha) haM
      linarith only [h, halog, hlogh, hlogB]
  apply (log_le_log_iff htR (rpow_pos_of_pos hM0 A)).mp
  rw [log_rpow hM0]
  dsimp only [A]
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  have hlt := mul_le_mul_of_nonneg_right hm' (log_nonneg ht1)
  have hmax := mul_le_mul_of_nonneg_right (le_max_right 0 (3 + θ * E + C / log 2)) hlogM
  change _ ≤ θ * ((p.natDegree : ℝ) * log (t : ℝ) + E * log M) at hEvalθ
  linarith only [hmain, hconst, hEvalθ, hlt, hmax]

end HaiWalsh
