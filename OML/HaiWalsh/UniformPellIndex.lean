import OML.HaiWalsh.MovingBinaryForms

/-! The manuscript's uniform bound for the actual Pell index, for arbitrary discriminants. -/

open Real UniqueFactorizationMonoid

namespace HaiWalsh

/-- In the positive-shifted-value range the first moving quartic controls
the logarithm of the Pell coefficient without any near-square hypothesis. -/
theorem arbitrary_discriminant_log_coefficient {θ C : ℝ} (hθ : 0 ≤ θ)
    (hC : 0 ≤ C) (hQ : RadicalQuarticEstimate ((1 - θ) / 2) C)
    {D x w s : ℤ} {B : ℝ} (hD : 0 < D) (hx : 1 < x) (hw : 2 ≤ w)
    (hv : 0 < w + s) (hB : 1 ≤ B) (hp : x ^ 2 - D * (w + s) ^ 2 = 1)
    (hr : ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ) :
    let M : ℝ := D + 2 + s.natAbs + B
    ((1 - θ) / 2) * log ((w + s : ℤ) : ℝ) ≤
      (2 + θ + C * (2 + 1 / log 2)) * log M := by
  intro M
  let v : ℤ := w + s
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hv0 : (0 : ℝ) < v := by linarith
  have hB0 : 0 < B := by linarith
  have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hM0 : 0 < M := by linarith
  have hpR : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hp
  have hxv : (x : ℝ) ≤ M * v := by
    apply le_of_sq_le_sq _ (by positivity)
    have hDM : (D : ℝ) + 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right (hDM.trans hM2) (sq_nonneg (v : ℝ))
    have hv2 : 1 ≤ (v : ℝ) ^ 2 := by nlinarith
    nlinarith only [hpR, h, hv2]
  have hwv : (w : ℝ) ≤ M * v := by
    have hs : -(s : ℝ) ≤ s.natAbs := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact neg_le_abs _
    have hsM : (s.natAbs : ℝ) ≤ M - 1 := by dsimp [M]; linarith
    have hh := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ M - 1 by linarith)
    have he : (v : ℝ) = (w : ℝ) + s := by simp [v]
    linarith
  have hlogx := log_le_log hx0 hxv
  have hlogw := log_le_log hw0 hwv
  rw [log_mul hM0.ne' hv0.ne'] at hlogx hlogw
  have hlogB := log_le_log hB0 (show B ≤ M by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs])
  have hlogD := log_le_log (show (0 : ℝ) < D by linarith)
    (show (D : ℝ) ≤ M by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs])
  have hlogS := log_le_log (by positivity : 0 < ((max 1 s.natAbs : ℕ) : ℝ))
    (show ((max 1 s.natAbs : ℕ) : ℝ) ≤ M by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by dsimp [M]; linarith))
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hone : 1 ≤ (1 / log 2) * log M := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog2).mpr (log_le_log (by norm_num) hM)
  have hcost := mul_le_mul_of_nonneg_left (show 1 + log (D : ℝ) +
      log ((max 1 s.natAbs : ℕ) : ℝ) ≤ (2 + 1 / log 2) * log M by
        linarith only [hlogD, hlogS, hone]) hC
  have hquartic := radical_quartic_evaluate hC hQ hD (by omega : 0 < x) hv
    (by omega : 0 < w) rfl hp hB0 hr
  have hwθ := mul_le_mul_of_nonneg_left hlogw hθ
  linarith only [hquartic, hlogx, hwθ, hlogB, hcost]

/-- Part (1) of the uniform index and height theorem. -/
def UniformPellIndexStatement (θ : ℝ) : Prop :=
    ∃ A : ℝ, 0 < A ∧ ∀ {D x w s : ℤ} {B : ℝ}, 0 < D → 1 < x → 2 ≤ w → 1 ≤ B →
      x ^ 2 - D * (w + s) ^ 2 = 1 →
      ((radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      let v := |w + s|
      let M : ℝ := D + 2 + s.natAbs + B
      ∃ (u : Pell.Solution₁ D) (m : ℕ),
        Pell.IsFundamental u ∧ 0 < m ∧ (u ^ m).x = x ∧ (u ^ m).y = v ∧
        let fundamentalValue := (u.x : ℝ) + (u.y : ℝ) * sqrt (D : ℝ)
        max (fundamentalValue ^ m) (w : ℝ) ≤ M ^ A ∧ (m : ℝ) ≤ A * log M / log fundamentalValue

theorem uniform_pell_index_and_height_of_quartic {θ C : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hC : 0 ≤ C) (hQ : RadicalQuarticEstimate ((1 - θ) / 2) C) :
    UniformPellIndexStatement θ := by
  let K := max 1 ((2 + θ + C * (2 + 1 / log 2)) / ((1 - θ) / 2))
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨K + 2, by linarith, ?_⟩
  intro D x w s B hD hx hw hB hp hr v M
  have hv : 0 < v := abs_pos.mpr (shift_ne_zero_of_pell hx hp)
  have hpv : x ^ 2 - D * v ^ 2 = 1 := by simpa [v, sq_abs] using hp
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hv0 : (0 : ℝ) < v := by linarith
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ log M := log_nonneg (by linarith)
  have hsM : (s.natAbs : ℝ) ≤ M - 1 := by dsimp [M]; linarith
  have hs : -(s : ℝ) ≤ s.natAbs := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact neg_le_abs _
  have hlogv : log (v : ℝ) ≤ K * log M := by
    by_cases hpos : 0 < w + s
    · have h := arbitrary_discriminant_log_coefficient hθ hC hQ hD hx hw hpos hB hp hr
      change ((1 - θ) / 2) * log ((w + s : ℤ) : ℝ) ≤ _ at h
      rw [show (w + s : ℤ) = v by simp [v, abs_of_pos hpos]] at h
      have hη : 0 < (1 - θ) / 2 := by linarith
      calc
        _ ≤ ((2 + θ + C * (2 + 1 / log 2)) * log M) / ((1 - θ) / 2) :=
          (le_div_iff₀ hη).mpr (by linarith only [h])
        _ ≤ _ := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) hlogM
    · have hvM : (v : ℝ) ≤ M := by
        have he : (v : ℝ) = -(w : ℝ) - s := by
          simp [v, abs_of_nonpos (le_of_not_gt hpos)]; ring
        linarith
      exact (log_le_log hv0 hvM).trans (le_mul_of_one_le_left hlogM hK)
  have hwM : (w : ℝ) ≤ M * v := by
    have he : (w : ℝ) + s ≤ v := by
      exact_mod_cast le_abs_self (w + s)
    have hh := mul_le_mul_of_nonneg_left hv1 (show 0 ≤ M - 1 by linarith)
    linarith
  have hpR : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpv
  have hxM : (x : ℝ) ≤ M * v := by
    apply le_of_sq_le_sq _ (by positivity)
    have hDM : (D : ℝ) + 1 ≤ M ^ 2 := by
      have : (D : ℝ) + 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
      nlinarith
    have h := mul_le_mul_of_nonneg_right hDM (sq_nonneg (v : ℝ))
    have hv2 : 1 ≤ (v : ℝ) ^ 2 := by nlinarith
    nlinarith only [hpR, h, hv2]
  have hvx : (v : ℝ) * sqrt (D : ℝ) ≤ x := by
    apply le_of_sq_le_sq _ hx0.le
    rw [mul_pow, sq_sqrt (by linarith)]
    linarith only [hpR]
  obtain ⟨u, m, hu, hm, hxm, hym, _⟩ := pell_index_log_bound hD hx hv hpv
  let d : ℝ := (u.x : ℝ) + (u.y : ℝ) * sqrt (D : ℝ)
  have hd : 1 < d := by
    have hux : (1 : ℝ) < u.x := by exact_mod_cast hu.1
    have huy : (0 : ℝ) < u.y := by exact_mod_cast hu.2.1
    dsimp [d]
    nlinarith only [hux, mul_nonneg huy.le (sqrt_nonneg (D : ℝ))]
  have hd0 : 0 < d := by linarith
  let F := Zsqrtd.toReal hD.le
  have hF (a : Pell.Solution₁ D) :
      F (a : ℤ√D) = (a.x : ℝ) + (a.y : ℝ) * sqrt (D : ℝ) := by
    simp [F, Pell.Solution₁.x, Pell.Solution₁.y]
  have hpow : d ^ m = (x : ℝ) + (v : ℝ) * sqrt (D : ℝ) := by
    rw [show d = F (u : ℤ√D) from (hF u).symm, ← map_pow]
    change F ((u ^ m : Pell.Solution₁ D) : ℤ√D) = _
    rw [hF, hxm, hym]
  have hpowerM : d ^ m ≤ M ^ 2 * v := by
    rw [hpow]
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ M by linarith) (show 0 ≤ M * v by positivity)
    nlinarith only [hvx, hxM, h]
  have hl := log_le_log (pow_pos hd0 _) hpowerM
  rw [log_pow, log_mul (pow_ne_zero _ hM0.ne') hv0.ne', log_pow] at hl
  norm_num at hl
  have hmLog : (m : ℝ) * log d ≤ (K + 2) * log M := by linarith only [hl, hlogv]
  refine ⟨u, m, hu, hm, hxm, hym, max_le ?_ ?_, (le_div_iff₀ (log_pos hd)).mpr hmLog⟩
  · apply (log_le_log_iff (pow_pos hd0 _) (rpow_pos_of_pos hM0 _)).mp
    rwa [log_pow, log_rpow hM0]
  · apply (log_le_log_iff hw0 (rpow_pos_of_pos hM0 _)).mp
    have hh := log_le_log hw0 hwM
    rw [log_mul hM0.ne' hv0.ne'] at hh
    rw [log_rpow hM0]
    linarith only [hh, hlogv, hlogM]

theorem uniform_pell_index_and_height_from_moving_forms (h : RationalMovingBinaryFormEstimate)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1) : UniformPellIndexStatement θ := by
  obtain ⟨C, hC, hQ⟩ := h 3 (by decide) ((1 - θ) / 2) (by linarith)
  exact uniform_pell_index_and_height_of_quartic hθ hθ₁ hC (radicalQuarticEstimate_of_squarefree hQ)

end HaiWalsh
