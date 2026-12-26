import OML.HaiWalsh.RadicalHeight
import Mathlib.RingTheory.Polynomial.Content

/-! The second moving estimate, for a squarefree polynomial with a root added at infinity. -/

open Polynomial Real UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh

/-- Maximum magnitude of the coefficients, including the leading coefficient. -/
noncomputable def polynomialCoefficientHeight (p : ℤ[X]) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup fun i => (p.coeff i).natAbs

/-- The degree-`r+1` instance of Theorem B for the form
`W^(r+1) f(A/W)` at `[t:1]`. -/
def SquarefreeMovingEstimate (r : ℕ) (η C : ℝ) : Prop :=
  ∀ (f : ℤ[X]) (t : ℤ), 2 ≤ r → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → f.IsPrimitive →
    0 < t → f.eval t ≠ 0 →
    ((r : ℝ) - 1 - η) * log (t : ℝ) ≤
      log ((radical (f.eval t).natAbs : ℕ) : ℝ) +
        C * (1 + log (polynomialCoefficientHeight f : ℝ))

theorem polynomialCoefficientHeight_pos {p : ℤ[X]} (hp : p ≠ 0) :
    0 < polynomialCoefficientHeight p := by
  apply lt_of_lt_of_le (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp))
  exact Finset.le_sup (f := fun i => (p.coeff i).natAbs)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem polynomialCoefficientHeight_primPart_le {p : ℤ[X]} (hp : p ≠ 0) :
    polynomialCoefficientHeight p.primPart ≤ polynomialCoefficientHeight p := by
  have hc : 1 ≤ p.content.natAbs := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr hp)
  unfold polynomialCoefficientHeight
  rw [natDegree_primPart]
  apply Finset.sup_le
  intro i hi
  refine le_trans ?_ (Finset.le_sup (f := fun i => (p.coeff i).natAbs) hi)
  have he := congrArg (fun f : ℤ[X] => f.coeff i) (eq_C_content_mul_primPart p)
  change p.coeff i = (Polynomial.C p.content * p.primPart).coeff i at he
  rw [coeff_C_mul] at he
  rw [he, Int.natAbs_mul]
  simpa using Nat.mul_le_mul_right (p.primPart.coeff i).natAbs hc

/-- The radical of a nonzero divisor of `h*w` is bounded using the radical of `w`. -/
theorem log_radical_le_of_dvd_product {a h w : ℤ} {B θ : ℝ}
    (hh : 0 < h) (hw : 0 < w) (hB : 0 < B) (hdvd : a ∣ h * w)
    (hRad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    log ((radical a.natAbs : ℕ) : ℝ) ≤ log (h : ℝ) + log B + θ * log (w : ℝ) := by
  have hd := Int.natAbs_dvd_natAbs.mpr hdvd
  have hn : (h * w).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hh.ne' hw.ne')
  have hr := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hd hn)
  rw [Int.natAbs_mul] at hr
  have hb : (radical a.natAbs : ℕ) ≤ h.natAbs * radical w.natAbs :=
    hr.trans ((nat_radical_mul_le).trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hh.ne') radical_dvd_self)))
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hbR : ((radical a.natAbs : ℕ) : ℝ) ≤ (h : ℝ) * (radical w.natAbs : ℕ) := by
    rw [← Int.natAbs_of_nonneg hh.le]
    exact_mod_cast hb
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    (hbR.trans (mul_le_mul_of_nonneg_left hRad hhR.le))
  rw [log_mul hhR.ne' (mul_ne_zero hB.ne' (rpow_pos_of_pos hwR θ).ne'),
    log_mul hB.ne' (rpow_pos_of_pos hwR θ).ne', log_rpow hwR] at hl
  linarith only [hl]

/-- Apply the second moving estimate to the primitive part of the squarefree factor.
The degree and coefficient estimates for the original Pell polynomial enter through
the displayed bounds on the evaluation and on the squarefree factor's height. -/
theorem parameter_bound_of_squarefree_moving_estimate
    {p : ℤ[X]} {r d : ℕ} {t h w : ℤ} {θ B η C M H E : ℝ}
    (hEstimate : SquarefreeMovingEstimate r η C) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hr : 2 ≤ r) (hdeg : p.natDegree = r)
    (hsep : (p.map (Int.castRingHom ℚ)).Separable)
    (ht : 0 < t) (hh : 0 < h) (hw : 0 < w) (hB : 0 < B)
    (hM : 2 ≤ M) (hhM : (h : ℝ) ≤ M) (hBM : B ≤ M)
    (hdvd : p.eval t ∣ h * w)
    (hRad : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ)
    (hheight : log (polynomialCoefficientHeight p : ℝ) ≤ H * log M)
    (heval : log (w : ℝ) ≤ (d : ℝ) * log (t : ℝ) + E * log M)
    (hmargin : 0 < (r : ℝ) - 1 - η - θ * d) :
    (t : ℝ) ≤ M ^ ((2 + θ * E + C * (H + 1 / log 2)) / ((r : ℝ) - 1 - η - θ * d)) := by
  have hp : p ≠ 0 := by intro he; simp [he] at hdeg; omega
  have hdivpoly := primPart_dvd p
  have hdiv := (eval_dvd (x := t) hdivpoly).trans hdvd
  have hne := ne_zero_of_dvd_ne_zero (mul_ne_zero hh.ne' hw.ne') hdiv
  have hsep' := hsep.of_dvd (map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) hdivpoly)
  have hmove := hEstimate p.primPart t hr ((natDegree_primPart p).trans hdeg)
    hsep' (isPrimitive_primPart p) ht hne
  have hlogRad := log_radical_le_of_dvd_product hh hw hB hdiv hRad
  have hlogH := log_le_log (Nat.cast_pos.mpr (polynomialCoefficientHeight_pos (primPart_ne_zero p)))
    (show (polynomialCoefficientHeight p.primPart : ℝ) ≤ (polynomialCoefficientHeight p : ℝ) by
      exact_mod_cast polynomialCoefficientHeight_primPart_le hp)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hM0 : 0 < M := by linarith
  have hlogh := log_le_log hhR hhM
  have hlogB := log_le_log hB hBM
  have hlog2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hone : 1 ≤ (1 / log 2) * log M := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog2).mpr (log_le_log (by norm_num) hM)
  have herror := mul_le_mul_of_nonneg_left
    (show 1 + log (polynomialCoefficientHeight p.primPart : ℝ) ≤
      (H + 1 / log 2) * log M by linarith only [hlogH, hheight, hone]) hC
  have hθeval := mul_le_mul_of_nonneg_left heval hθ
  apply (log_le_log_iff htR (rpow_pos_of_pos hM0 _)).mp
  rw [log_rpow hM0, div_mul_eq_mul_div, le_div_iff₀ hmargin]
  linarith only [hmove, hlogRad, hlogh, hlogB, herror, hθeval]

/-- The elementary evaluation bound before taking logarithms in Equation (8). -/
theorem eval_le_coefficientHeight_mul_pow (p : ℤ[X]) {t : ℤ} (ht : 1 ≤ t) :
    p.eval t ≤ (p.natDegree + 1 : ℕ) * (polynomialCoefficientHeight p : ℕ) *
      t ^ p.natDegree := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ _i ∈ Finset.range (p.natDegree + 1),
          (polynomialCoefficientHeight p : ℤ) * t ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      have hcoef : p.coeff i ≤ (polynomialCoefficientHeight p : ℤ) := by
        have h := Finset.le_sup (f := fun i => (p.coeff i).natAbs) hi
        change (p.coeff i).natAbs ≤ polynomialCoefficientHeight p at h
        have hc : ((p.coeff i).natAbs : ℤ) ≤ polynomialCoefficientHeight p := by exact_mod_cast h
        rw [Int.natCast_natAbs] at hc
        exact (le_abs_self _).trans hc
      have hpow : t ^ i ≤ t ^ p.natDegree :=
        pow_le_pow_right₀ ht (by have := Finset.mem_range.mp hi; omega)
      exact mul_le_mul hcoef hpow (pow_nonneg (by omega) _) (by positivity)
    _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- Passing to the factor obtained by dividing by `X` preserves coefficient height. -/
theorem polynomialCoefficientHeight_le_X_mul (p : ℤ[X]) :
    polynomialCoefficientHeight p ≤ polynomialCoefficientHeight (X * p) := by
  by_cases hp : p = 0
  · simp [hp]
  unfold polynomialCoefficientHeight
  apply Finset.sup_le
  intro i hi
  have hj : i + 1 ∈ Finset.range ((X * p).natDegree + 1) := by
    rw [natDegree_X_mul hp]
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  have h := Finset.le_sup (f := fun i => ((X * p).coeff i).natAbs) hj
  change ((X * p).coeff (i + 1)).natAbs ≤ _ at h
  rwa [coeff_X_mul] at h

/-- The evaluation part of the logarithmic coefficient estimates. The
polynomial here is the original shifted polynomial, before removal of any factor. -/
theorem log_eval_bound_of_coefficientHeight {p : ℤ[X]} {h w t : ℤ} {D : ℕ} {M H : ℝ}
    (hh : 1 ≤ h) (hw : 0 < w) (ht : 1 ≤ t) (hM : 2 ≤ M)
    (hd : p.natDegree ≤ D) (he : p.eval t = h * w)
    (hH : log (polynomialCoefficientHeight p : ℝ) ≤ H * log M) :
    log (w : ℝ) ≤ (p.natDegree : ℝ) * log (t : ℝ) +
      (H + log ((D : ℝ) + 1) / log 2) * log M := by
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at he
    exact (mul_pos (by omega : 0 < h) hw).ne' he.symm
  have hC : (0 : ℝ) < polynomialCoefficientHeight p := Nat.cast_pos.mpr (polynomialCoefficientHeight_pos hp)
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hcoeff : (w : ℝ) ≤ ((D : ℝ) + 1) * (polynomialCoefficientHeight p : ℝ) *
      (t : ℝ) ^ p.natDegree := by
    have hl := eval_le_coefficientHeight_mul_pow p ht
    rw [he] at hl
    have hwh : w ≤ h * w := le_mul_of_one_le_left hw.le hh
    have hlR : (w : ℝ) ≤ ((p.natDegree : ℝ) + 1) * (polynomialCoefficientHeight p : ℝ) *
        (t : ℝ) ^ p.natDegree := by exact_mod_cast hwh.trans hl
    have hdR : (p.natDegree : ℝ) ≤ D := by exact_mod_cast hd
    exact hlR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hdR]) hC.le) (by positivity))
  have hlog := log_le_log hwR hcoeff
  rw [log_mul (by positivity) (pow_pos htR _).ne', log_mul (by positivity) hC.ne',
    log_pow] at hlog
  have hlog2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlogD : 0 ≤ log ((D : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have haux := mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0 : ℝ) < 2) hM)
    (div_nonneg hlogD hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at haux
  linarith only [hlog, haux, hH]

/-- A common positive tolerance for all positive margins at bounded degrees. -/
theorem exists_uniform_squarefree_margin (θ : ℝ) (D : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ r d : ℕ, r ≤ D → d ≤ D →
      0 < (r : ℝ) - 1 - θ * d → η ≤ (r : ℝ) - 1 - η - θ * d := by
  let P := (Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))
  let m (i : ℕ × ℕ) : ℝ := (i.1 : ℝ) - 1 - θ * i.2
  have hex (S : Finset (ℕ × ℕ)) :
      ∃ η : ℝ, 0 < η ∧ ∀ i ∈ S, 0 < m i → 2 * η ≤ m i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨η, hη, hb⟩ := ih
      by_cases hm : 0 < m i
      · refine ⟨min η (m i / 2), lt_min hη (by linarith), ?_⟩
        intro j hj hjm
        rcases Finset.mem_insert.mp hj with rfl | hj
        · linarith only [min_le_right η (m j / 2)]
        · linarith only [min_le_left η (m i / 2), hb j hj hjm]
      · refine ⟨η, hη, ?_⟩
        intro j hj hjm
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hm hjm).elim
        · exact hb j hj hjm
  obtain ⟨η, hη, hb⟩ := hex P
  refine ⟨η, hη, ?_⟩
  intro r d hr hd hm
  have hi : (r, d) ∈ P := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have h := hb (r, d) hi hm
  dsimp [m] at h
  linarith only [h]

/-- A uniform exponent for the second moving estimate over bounded degrees.
The coefficient height of the original shifted polynomial and the factorization
into the squarefree factor (and possibly `X`) are the remaining algebraic inputs. -/
theorem uniform_parameter_bound_of_squarefree_moving_estimate
    {θ H : ℝ} {D : ℕ} (hθ : 0 ≤ θ) (hH : 0 ≤ H)
    (hEstimate : ∀ r : ℕ, 2 ≤ r → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ SquarefreeMovingEstimate r η C) :
    ∃ A : ℝ, ∀ {f p : ℤ[X]} {t h w : ℤ} {B M : ℝ},
      0 < t → 0 < h → 0 < w → 0 < B → 2 ≤ M → (h : ℝ) ≤ M → B ≤ M →
      f.natDegree ≤ D → p.natDegree ≤ D →
      (p.map (Int.castRingHom ℚ)).Separable → (f = p ∨ f = X * p) →
      0 < (p.natDegree : ℝ) - 1 - θ * f.natDegree →
      f.eval t = h * w → log (polynomialCoefficientHeight f : ℝ) ≤ H * log M →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      (t : ℝ) ≤ M ^ A := by
  obtain ⟨η, hη, hm⟩ := exists_uniform_squarefree_margin θ D
  have hex (r : Fin (D + 1)) : ∃ C : ℝ, 0 ≤ C ∧ SquarefreeMovingEstimate r.val η C := by
    by_cases hr : 2 ≤ r.val
    · exact hEstimate _ hr η hη
    · exact ⟨0, le_rfl, fun _ _ h _ _ _ _ _ => (hr h).elim⟩
  choose C hC hmove using hex
  obtain ⟨Cmax, hmax⟩ := (Set.finite_range C).bddAbove
  let i0 : Fin (D + 1) := ⟨0, by omega⟩
  have hCmax : 0 ≤ Cmax := (hC i0).trans
    (hmax (Set.mem_range_self i0))
  let E := H + log ((D : ℝ) + 1) / log 2
  let J := H + 1 / log 2
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hE : 0 ≤ E := add_nonneg hH
    (div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D])) htwo.le)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨(2 + θ * E + Cmax * J) / η, ?_⟩
  intro f p t h w B M ht hh hw hB hM hhM hBM hf hp hsep hfac hmargin heval hheight hrad
  let i : Fin (D + 1) := ⟨p.natDegree, by omega⟩
  have hmi := hm p.natDegree f.natDegree hp hf hmargin
  have hmpos := hη.trans_le hmi
  have hr : 2 ≤ p.natDegree := by
    by_contra! h
    have hc : (p.natDegree : ℝ) ≤ 1 := by exact_mod_cast (show p.natDegree ≤ 1 by omega)
    linarith only [hmargin, hc, mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) f.natDegree)]
  have hp0 : p ≠ 0 := by intro hz; simp [hz] at hr
  have hple : polynomialCoefficientHeight p ≤ polynomialCoefficientHeight f := by
    rcases hfac with he | he
    · rw [he]
    · rw [he]; exact polynomialCoefficientHeight_le_X_mul p
  have hHp := (log_le_log (Nat.cast_pos.mpr (polynomialCoefficientHeight_pos hp0))
    (show (polynomialCoefficientHeight p : ℝ) ≤ polynomialCoefficientHeight f by
      exact_mod_cast hple)).trans hheight
  have hdiv : p.eval t ∣ h * w := by
    rw [← heval]
    apply eval_dvd
    rcases hfac with he | he
    · rw [he]
    · rw [he]; exact dvd_mul_left _ _
  have hEv := log_eval_bound_of_coefficientHeight (show 1 ≤ h by omega) hw
    (show 1 ≤ t by omega) hM hf heval hheight
  have hb := parameter_bound_of_squarefree_moving_estimate (hmove i) (hC i) hθ hr rfl hsep
    ht hh hw hB hM hhM hBM hdiv hrad hHp hEv hmpos
  refine hb.trans (rpow_le_rpow_of_exponent_le (by linarith) ?_)
  change (2 + θ * E + C i * J) / (_ - 1 - η - θ * _) ≤ _
  have hCi := hmax (Set.mem_range_self i)
  have hnum : 2 + θ * E + C i * J ≤ 2 + θ * E + Cmax * J := by
    linarith only [mul_le_mul_of_nonneg_right hCi hJ]
  exact (div_le_div_of_nonneg_right hnum hmpos.le).trans
    (div_le_div_of_nonneg_left (by positivity) hη hmi)

end HaiWalsh
