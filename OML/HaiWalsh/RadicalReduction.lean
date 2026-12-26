import OML.HaiWalsh.RadicalHeight
import OML.HaiWalsh.PellOffsetDivisibility

namespace HaiWalsh

open Real

/-- The nonzero factor in the elementary identity bounds the positive factor. -/
private theorem right_factor_le_natAbs {a b c : ℤ} (hb : 0 < b)
    (hc : c ≠ 0) (h : a * b = c) : b ≤ c.natAbs := by
  have ha : a ≠ 0 := by rintro rfl; simp_all
  have hdiv : b.natAbs ∣ c.natAbs := by rw [← h, Int.natAbs_mul]; exact dvd_mul_left _ _
  have h : (b.natAbs : ℤ) ≤ (c.natAbs : ℤ) :=
    Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hdiv)
  rwa [Int.natAbs_of_nonneg hb.le] at h

/-- The negative-shift branch, including its unique zero-factor family. -/
theorem negative_shift_height {q y x w s ε : ℤ} {B : ℝ}
    (hq : 1 ≤ q) (hy : 1 ≤ y) (hx : 1 < x) (hw : 2 ≤ w)
    (hε : ε = -1 ∨ ε = 1) (hs : w + s < 0) (hB : 1 ≤ B)
    (hpell : x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1) :
    let M : ℝ := 2 + (q : ℝ) + (s.natAbs : ℝ) + B
    (q = 1 ∧ ε = -1 ∧ -(w + s) = 1 ∧ x = y) ∨
      max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (-(w + s : ℤ) : ℤ))) ≤ M ^ 4 := by
  intro M
  let v : ℤ := -(w + s)
  change _ ∨ max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (v : ℝ))) ≤ M ^ 4
  have hv : 1 ≤ v := by dsimp [v]; omega
  have hvabs : v ≤ s.natAbs := by dsimp [v]; omega
  have hwabs : w ≤ s.natAbs := by omega
  have hfactor : (x - y * v) * (x + y * v) = 1 + ε * q * v ^ 2 := by
    dsimp [v]; nlinarith only [hpell]
  have hyv : y ≤ y * v := by simpa using mul_le_mul_of_nonneg_left hv (by omega : 0 ≤ y)
  have hyvp : 0 < x + y * v := by omega
  by_cases hzero : 1 + ε * q * v ^ 2 = 0
  · left
    have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_nonneg (v - 1)]
    have hqv : q ≤ q * v ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hv2 (by omega : 0 ≤ q)
    rcases hε with h | h
    · have hqv1 : q * v ^ 2 = 1 := by rw [h] at hzero; nlinarith only [hzero]
      have hq1 : q = 1 := by omega
      have hv1 : v = 1 := by rw [hq1, one_mul] at hqv1; nlinarith
      have hxy : x = y := by
        have hprod := hfactor.trans hzero
        rcases mul_eq_zero.mp hprod with hp | hp
        · rw [hv1, mul_one] at hp; omega
        · omega
      exact ⟨hq1, h, hv1, hxy⟩
    · rw [h, one_mul] at hzero; omega
  · right
    have hbound := right_factor_le_natAbs hyvp hzero hfactor
    have habs : ((1 + ε * q * v ^ 2).natAbs : ℤ) ≤ 1 + q * v ^ 2 := by
      rw [Int.natCast_natAbs, abs_le]
      have hqv_nonneg : 0 ≤ q * v ^ 2 := mul_nonneg (by omega) (sq_nonneg v)
      rcases hε with h | h <;> rw [h] <;> constructor <;> nlinarith only [hqv_nonneg]
    have hxR : (x : ℝ) ≤ 1 + (q : ℝ) * (v : ℝ) ^ 2 := by
      exact_mod_cast (show x ≤ 1 + q * v ^ 2 by omega)
    have hyR : (y : ℝ) ≤ 1 + (q : ℝ) * (v : ℝ) ^ 2 := by
      exact_mod_cast (show y ≤ 1 + q * v ^ 2 by omega)
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hvM : (v : ℝ) ≤ M := by
      have h : (v : ℝ) ≤ s.natAbs := by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ).mpr hvabs)
      dsimp [M]; linarith
    have hwM : (w : ℝ) ≤ M := by
      have h : (w : ℝ) ≤ s.natAbs := by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ).mpr hwabs)
      dsimp [M]; linarith
    have hqM : (q : ℝ) ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
    have hM : 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
    have hM3 : M ≤ M ^ 3 := by
      simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ M) (by decide : 1 ≤ 3))
    have hM4 : 1 + M ^ 3 ≤ M ^ 4 := by
      rw [pow_succ]
      nlinarith only [hM, hM3, mul_nonneg (show 0 ≤ M ^ 3 - 1 by linarith)
        (show 0 ≤ M - 2 by linarith)]
    have hb : 1 + (q : ℝ) * (v : ℝ) ^ 2 ≤ M ^ 4 := by
      have h := mul_le_mul hqM (pow_le_pow_left₀ (by linarith : 0 ≤ (v : ℝ)) hvM 2)
        (sq_nonneg _) (by linarith : 0 ≤ M)
      nlinarith only [h, hM4]
    exact max_le (hxR.trans hb) (max_le (hyR.trans hb)
      (max_le (by linarith) (by linarith)))

theorem shift_ne_zero_of_pell {x D w s : ℤ} (hx : 1 < x)
    (hpell : x ^ 2 - D * (w + s) ^ 2 = 1) : w + s ≠ 0 := by
  intro h
  rw [h] at hpell
  nlinarith

/-- The bounded-unit divisibility theorem applied with an integral power bound for the coefficient. -/
theorem y_le_of_not_dvd_offset {q y x v D ε : ℤ} {N : ℕ}
    (hq : 2 ≤ q) (hy : q ≤ y) (hx : 1 < x) (hv : 0 < v)
    (hε : ε = -1 ∨ ε = 1) (hD : D = y ^ 2 + ε * q) (hDpos : 0 < D)
    (hpell : x ^ 2 - D * v ^ 2 = 1) (hnd : ¬ q ∣ 4 * y ^ 2)
    (hvN : (v : ℝ) ≤ (y : ℝ) ^ N) : y ≤ 5 * q ^ (2 * (N + 4)) := by
  by_contra! hlarge
  apply hnd
  apply dvd_offset_of_bounded_pell_unit (N := N + 4) hq hy hx hv hε hD hpell hlarge
  let β := ((y : ℝ) + sqrt (D : ℝ)) / sqrt (q : ℝ)
  change (x : ℝ) + (v : ℝ) * sqrt (D : ℝ) ≤ β * (β ^ 2) ^ (N + 4)
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hyR : (q : ℝ) ≤ y := by exact_mod_cast hy
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hDle : (D : ℝ) ≤ (y : ℝ) ^ 2 + q := by
    exact_mod_cast (show D ≤ y ^ 2 + q by rcases hε with h | h <;> rw [hD, h] <;> linarith)
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hy0 : (0 : ℝ) < y := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hp : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
  have hsqrt : sqrt (D : ℝ) ≤ 2 * y := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_sqrt hD0.le]
    nlinarith only [hDle, hyR, hqR, sq_nonneg ((y : ℝ) - 1)]
  have hxv : (x : ℝ) ≤ 2 * y * v := by
    apply le_of_sq_le_sq _ (by positivity)
    have h1 : (D : ℝ) + 1 ≤ (2 * y) ^ 2 := by
      nlinarith only [hDle, hyR, hqR, sq_nonneg ((y : ℝ) - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v : ℝ))
    nlinarith only [hp, h2, hvR, sq_nonneg ((v : ℝ) - 1)]
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβy : (y : ℝ) ≤ β ^ 2 := by
    dsimp [β]
    rw [div_pow, sq_sqrt (by linarith : 0 ≤ (q : ℝ))]
    apply (le_div_iff₀ (by linarith : 0 < (q : ℝ))).2
    have h := mul_le_mul_of_nonneg_left hyR (show (0 : ℝ) ≤ y by linarith)
    nlinarith only [h, sq_nonneg (sqrt (D : ℝ)),
      mul_nonneg (show (0 : ℝ) ≤ y by linarith) (sqrt_nonneg (D : ℝ))]
  have hβ1 : 1 ≤ β := by
    by_contra! h
    have hb := pow_le_pow_left₀ hβ0.le h.le 2
    rw [one_pow] at hb
    linarith
  have hy4 : 4 * (y : ℝ) ≤ (y : ℝ) ^ 4 := by
    have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ y by linarith) 3
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ y by linarith)
    norm_num at hm
    linarith only [hm, hyR, hqR]
  calc
    (x : ℝ) + (v : ℝ) * sqrt (D : ℝ) ≤ (4 * y) * v := by
      linarith only [hxv, mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ v by linarith)]
    _ ≤ (y : ℝ) ^ (N + 4) := by
      rw [add_comm, pow_add]
      exact mul_le_mul hy4 hvN (by linarith) (by positivity)
    _ ≤ (β ^ 2) ^ (N + 4) := pow_le_pow_left₀ (by linarith) hβy _
    _ ≤ β * (β ^ 2) ^ (N + 4) := le_mul_of_one_le_left (by positivity) hβ1


/-- Recover the full height bound once the Pell variable has a power bound. -/
theorem positive_shift_height_of_y_bound {K B : ℝ} {N L : ℕ}
    (hK : 0 ≤ K) (hN : 3 * K ≤ N) (hL0 : 1 ≤ L) {q y x v w s D ε : ℤ}
    (hq : 1 ≤ q) (hy : 1 ≤ y) (hv : 0 < v)
    (hε : ε = -1 ∨ ε = 1) (hD : D = y ^ 2 + ε * q)
    (hB : 1 ≤ B) (hshift : v = w + s) (hpell : x ^ 2 - D * v ^ 2 = 1)
    (hlog : let M : ℝ := 2 + (q : ℝ) + (s.natAbs : ℝ) + B
      log (v : ℝ) ≤ K * (log (2 * (y : ℝ)) + log M))
    (hyL : (y : ℝ) ≤ (2 + (q : ℝ) + (s.natAbs : ℝ) + B) ^ L) :
    let M : ℝ := 2 + (q : ℝ) + (s.natAbs : ℝ) + B
    max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (v : ℝ))) ≤ M ^ (L * (N + 1) + 2) := by
  intro M
  change log (v : ℝ) ≤ K * (log (2 * (y : ℝ)) + log M) at hlog
  change (y : ℝ) ≤ M ^ L at hyL
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hy0 : (0 : ℝ) < y := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hM : 4 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hlogY := log_le_log (show (0 : ℝ) < y by linarith) hyL
  rw [log_pow] at hlogY
  have hlogM0 : 0 ≤ log M := log_nonneg (by linarith)
  have hlog2 := log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ M by linarith)
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLlog := mul_le_mul_of_nonneg_right hL hlogM0
  have hlogs := mul_le_mul_of_nonneg_left
    (show log (2 * (y : ℝ)) + log M ≤ 3 * ((L : ℝ) * log M) by
      rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (y : ℝ) ≠ 0)]
      linarith only [hlogY, hlog2, hLlog]) hK
  have hmul := mul_le_mul_of_nonneg_right hN
    (mul_nonneg (by positivity : 0 ≤ (L : ℝ)) hlogM0)
  have hvL : (v : ℝ) ≤ M ^ (L * N) := by
    apply (log_le_log_iff (by linarith) (by positivity)).mp
    rw [log_pow, Nat.cast_mul]
    nlinarith only [hlog, hlogs, hmul]
  have hsR : -(s : ℝ) ≤ (s.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact neg_le_abs _
  have hshiftR : (v : ℝ) = (w : ℝ) + s := by exact_mod_cast hshift
  have hws : (w : ℝ) ≤ M * v := by
    have h := mul_le_mul_of_nonneg_left hvR
      (show 0 ≤ (s.natAbs : ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_right
      (show 1 + (s.natAbs : ℝ) ≤ M by dsimp [M]; linarith) (show (0 : ℝ) ≤ v by linarith)
    nlinarith only [hsR, hshiftR, h, h']
  have hDle : (D : ℝ) ≤ (y : ℝ) ^ 2 + q := by
    exact_mod_cast (show D ≤ y ^ 2 + q by rcases hε with h | h <;> rw [hD, h] <;> linarith)
  have hp : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
  have hxY : (x : ℝ) ≤ ((y : ℝ) * M) * (v : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (show (D : ℝ) + 1 ≤ ((y : ℝ) * M) ^ 2 by
      have hY : (y : ℝ) + q + 1 ≤ (y : ℝ) * M := by
        have hqM' : (q : ℝ) + 2 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
        nlinarith only [hqM', hyR, hM, mul_nonneg (show (0 : ℝ) ≤ y - 1 by linarith)
          (show 0 ≤ M - 1 by linarith)]
      have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ y + q + 1 by linarith) hY 2
      nlinarith only [hs, hDle, hqR, hyR, sq_nonneg (q : ℝ),
        mul_nonneg (show (0 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ q by linarith)])
      (sq_nonneg (v : ℝ))
    nlinarith only [h, hp, hvR, sq_nonneg ((v : ℝ) - 1)]
  have he (j : ℕ) (hj : j ≤ L * (N + 1) + 2) :
      M ^ j ≤ M ^ (L * (N + 1) + 2) := pow_le_pow_right₀ (by linarith) hj
  refine max_le (hxY.trans ?_) (max_le (hyL.trans (he L ?_))
    (max_le (hws.trans ?_) (hvL.trans (he (L * N) ?_)))) <;> try (rw [Nat.mul_succ]; omega)
  · calc
      ((y : ℝ) * M) * (v : ℝ) ≤ (M ^ L * M) * M ^ (L * N) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hyL (by positivity)) hvL
          (by linarith) (by positivity)
      _ = M ^ (L + 1 + L * N) := by rw [pow_add M (L + 1), pow_succ M L]
      _ ≤ _ := he _ (by rw [Nat.mul_succ]; omega)
  · calc
      M * (v : ℝ) ≤ M * M ^ (L * N) := mul_le_mul_of_nonneg_left hvL (by positivity)
      _ = M ^ (L * N + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := he _ (by rw [Nat.mul_succ]; omega)

/-- The positive-shift reduction uses only the first logarithmic bound. -/
theorem positive_shift_height_of_log_bound {K B : ℝ} {N : ℕ}
    (hK : 0 ≤ K) (hN : 3 * K ≤ N) {q y x v w s D ε : ℤ}
    (hq : 1 ≤ q) (hy : 1 ≤ y) (hx : 1 < x) (hv : 0 < v) (_hw : 0 < w)
    (hε : ε = -1 ∨ ε = 1) (hD : D = y ^ 2 + ε * q) (hDpos : 0 < D)
    (hB : 1 ≤ B) (hshift : v = w + s) (hpell : x ^ 2 - D * v ^ 2 = 1)
    (hlog : let M : ℝ := 2 + (q : ℝ) + (s.natAbs : ℝ) + B
      log (v : ℝ) ≤ K * (log (2 * (y : ℝ)) + log M))
    (hcase : (y : ℝ) < 2 + (q : ℝ) + (s.natAbs : ℝ) + B ∨ ¬ q ∣ 4 * y ^ 2) :
    let M : ℝ := 2 + (q : ℝ) + (s.natAbs : ℝ) + B
    let L : ℕ := 2 * (N + 4) + 2
    max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (v : ℝ))) ≤ M ^ (L * (N + 1) + 2) := by
  intro M L
  change log (v : ℝ) ≤ K * (log (2 * (y : ℝ)) + log M) at hlog
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hM : 4 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hqM : (q : ℝ) ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hyL : (y : ℝ) ≤ M ^ L := by
    by_cases hsmall : (y : ℝ) < M
    · exact hsmall.le.trans (by simpa using
        (pow_le_pow_right₀ (by linarith : 1 ≤ M) (by dsimp [L]; omega : 1 ≤ L)))
    have hMy : M ≤ y := le_of_not_gt hsmall
    have hnd := hcase.resolve_left hsmall
    have hq2 : 2 ≤ q := by
      by_contra! h
      have he : q = 1 := by omega
      exact hnd (by simp [he])
    have hqy : q ≤ y := by exact_mod_cast (show (q : ℝ) ≤ y by linarith)
    have hlog2 := log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ y by linarith)
    have hlogM := log_le_log (by linarith : 0 < M) hMy
    have hlogs := mul_le_mul_of_nonneg_left
      (show log (2 * (y : ℝ)) + log M ≤ 3 * log (y : ℝ) by
        rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (y : ℝ) ≠ 0)]
        linarith only [hlog2, hlogM]) hK
    have hmul := mul_le_mul_of_nonneg_right hN (log_nonneg hyR)
    have hvN : (v : ℝ) ≤ (y : ℝ) ^ N := by
      apply (log_le_log_iff (by linarith) (by positivity)).mp
      rw [log_pow]
      nlinarith only [hlog, hlogs, hmul]
    have hbound := y_le_of_not_dvd_offset hq2 hqy hx hv hε hD hDpos hpell hnd hvN
    have hboundR : (y : ℝ) ≤ 5 * (q : ℝ) ^ (2 * (N + 4)) := by exact_mod_cast hbound
    calc
      (y : ℝ) ≤ 5 * (q : ℝ) ^ (2 * (N + 4)) := hboundR
      _ ≤ M ^ 2 * M ^ (2 * (N + 4)) :=
        mul_le_mul (by nlinarith only [hM, sq_nonneg (M - 4)])
          (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by positivity)
      _ = M ^ L := by rw [← pow_add]; congr 1; dsimp [L]; omega
  exact positive_shift_height_of_y_bound hK hN (by dsimp [L]; omega) hq hy hv
    hε hD hB hshift hpell hlog hyL

/-- A single logarithmic constant from the first moving-form estimate. -/
theorem radical_quartic_log_bound_uniform {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hEstimate : RadicalQuarticEstimate ((1 - θ) / 2) C) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {B : ℝ} {D s x v w y q : ℤ},
        0 < D → D ≤ y ^ 2 + q → 1 ≤ q → 1 ≤ y → 0 < x → 0 < v → 0 < w →
        v = w + s → x ^ 2 - D * v ^ 2 = 1 → 1 ≤ B →
        ((UniqueFactorizationMonoid.radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
        log (v : ℝ) ≤ K * (log (2 * (y : ℝ)) + log (2 + q + s.natAbs + B)) := by
  let A := max (1 + 2 * C) (2 + θ + C * (3 + 1 / log 2))
  have hA : 0 ≤ A := le_trans (by linarith) (le_max_left _ _)
  have heta : 0 < (1 - θ) / 2 := by linarith
  refine ⟨A / ((1 - θ) / 2), div_nonneg hA heta.le, ?_⟩
  intro B D s x v w y q hD hDy hq hy hx hv hw hs hp hB hr
  let M : ℝ := 2 + q + s.natAbs + B
  have h := radical_quartic_log_bound hC hθ hEstimate hD hDy hq hy hx hv hw hs hp hB hr
  change _ ≤ (1 + 2 * C) * log (2 * (y : ℝ)) +
    (2 + θ + C * (3 + 1 / log 2)) * log M at h
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha := mul_le_mul_of_nonneg_right (le_max_left (1 + 2 * C)
    (2 + θ + C * (3 + 1 / log 2))) (log_nonneg (show 1 ≤ 2 * (y : ℝ) by linarith))
  have hb := mul_le_mul_of_nonneg_right (le_max_right (1 + 2 * C)
    (2 + θ + C * (3 + 1 / log 2)))
    (log_nonneg (show 1 ≤ M by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) s.natAbs]))
  change log (v : ℝ) ≤ _ * (log (2 * (y : ℝ)) + log M)
  rw [div_mul_eq_mul_div, le_div_iff₀ heta]
  change _ ≤ A * _
  change _ ≤ A * _ at ha hb
  nlinarith only [h, ha, hb]

/-- SR.2 for positive shifts, with the quartic estimate as the explicit input. -/
theorem positive_shift_height_of_quartic {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hEstimate : RadicalQuarticEstimate ((1 - θ) / 2) C) :
    ∃ A : ℕ, ∀ {B : ℝ} {D s x v w y q ε : ℤ},
      1 ≤ q → 1 ≤ y → 1 < x → 0 < v → 0 < w → (ε = -1 ∨ ε = 1) →
      D = y ^ 2 + ε * q → 0 < D → 1 ≤ B → v = w + s → x ^ 2 - D * v ^ 2 = 1 →
      ((UniqueFactorizationMonoid.radical w.natAbs : ℕ) : ℝ) ≤ B * (w : ℝ) ^ θ →
      ((y : ℝ) < 2 + q + s.natAbs + B ∨ ¬ q ∣ 4 * y ^ 2) →
      max (x : ℝ) (max (y : ℝ) (max (w : ℝ) (v : ℝ))) ≤ (2 + q + s.natAbs + B) ^ A := by
  obtain ⟨K, hK, hlog⟩ := radical_quartic_log_bound_uniform hC hθ hθ1 hEstimate
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * K)
  refine ⟨(2 * (N + 4) + 2) * (N + 1) + 2, ?_⟩
  intro B D s x v w y q ε hq hy hx hv hw hε hD hDpos hB hs hp hr hcase
  have hDy : D ≤ y ^ 2 + q := by rcases hε with h | h <;> rw [hD, h] <;> linarith
  exact positive_shift_height_of_log_bound hK hN hq hy hx hv hw hε hD hDpos hB hs hp
    (hlog hDpos hDy hq hy (by omega) hv hw hs hp hB hr) hcase

end HaiWalsh
