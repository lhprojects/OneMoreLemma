import OML.HaiWalsh.Indices
import OML.HaiWalsh.MovingForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Congruence and divisibility filters for enumeration at a fixed Pell index. -/

namespace HaiWalsh

theorem V_dvd_of_dvd (y : ℤ) {d m : ℕ} (h : d ∣ m) : V y d ∣ V y m := by
  obtain ⟨k, rfl⟩ := h
  rw [← (fundamental_pow y d).2, ← (fundamental_pow y (d * k)).2, pow_mul]
  generalize fundamental y ^ d = a
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a k, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)

theorem V_mod_eight_int (y : ℤ) (m : ℕ) : V y m % 8 = (2 * (m : ℤ) * y) % 8 := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 8).mp
  have hmap : ((V y m : ℤ) : ZMod 8) = V (y : ZMod 8) m :=
    map_W (Int.castRingHom (ZMod 8)) y (2 * m)
  rw [hmap, V_mod_eight]
  push_cast
  rfl

theorem V_half_mod_four (y : ℤ) (m : ℕ) :
    V y m = 2 * (V y m / 2) ∧ (V y m / 2) % 4 = ((m : ℤ) * y) % 4 := by
  have h := V_mod_eight_int y m
  rw [mul_assoc] at h
  omega

theorem index_sign_mod_four {m : ℕ} {y z s : ℤ} (h : z ^ 2 + s = V y m) :
    (s = -1 → ((m : ℤ) * y) % 4 = 0) ∧
      (s = 1 → ((m : ℤ) * y) % 4 = 1) := by
  have liftEq (a : ℤ) :
      2 * (m : ZMod 8) * (y : ZMod 8) = (a : ZMod 8) →
        (2 * ((m : ℤ) * y)) % 8 = a % 8 := by
    intro he
    apply (ZMod.intCast_eq_intCast_iff' _ _ 8).mp
    push_cast
    simpa [mul_assoc] using he
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have := liftEq 0 (by simpa using (sign_congruence h).1 hs)
    omega
  · have := liftEq 2 (by simpa using (sign_congruence h).2 hs)
    omega

private theorem odd_prime_dvd_sq_add_one {p : ℕ} {z : ℤ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hd : (p : ℤ) ∣ z ^ 2 + 1) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  push_cast at hz
  have h := ZMod.exists_sq_eq_neg_one_iff.mp
    (show IsSquare (-1 : ZMod p) from ⟨(z : ZMod p), by
      rw [← pow_two]
      exact (eq_neg_of_add_eq_zero_left hz).symm⟩)
  have ho := hp.odd_of_ne_two hp₂
  rw [Nat.odd_iff] at ho
  omega

private theorem odd_dvd_sq_add_one_mod_four {z : ℤ} (n : ℕ) (hn : n % 2 = 1)
    (hd : (n : ℤ) ∣ z ^ 2 + 1) : n % 4 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
    have hodd : (p * k) % 2 = 1 := hk ▸ hn
    rw [Nat.mul_mod] at hodd
    have hp₂ : p ≠ 2 := by intro he; simp [he] at hodd
    have hk₂ : k % 2 = 1 := by
      by_contra! h
      have hk₀ : k % 2 = 0 := by omega
      simp [hk₀] at hodd
    have hd' : (p : ℤ) * (k : ℤ) ∣ z ^ 2 + 1 := by simpa [hk] using hd
    have hklt : k < n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < k by omega)
    rw [hk, Nat.mul_mod, odd_prime_dvd_sq_add_one hp hp₂ ((dvd_mul_right _ _).trans hd'),
      ih k hklt hk₂ ((dvd_mul_left _ _).trans hd')]

theorem index_plus_prime_restrictions {m : ℕ} {y : ℕ} {z : ℤ} (hy : 0 < y)
    (h : z ^ 2 + 1 = V (y : ℤ) m) :
    y % 4 = 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ y → p % 4 = 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) := by
  have hmy : (m * y) % 4 = 1 := by
    exact_mod_cast (index_sign_mod_four h).2 rfl
  have hodd : (m * y) % 2 = 1 := by omega
  rw [Nat.mul_mod] at hodd
  have yo : y % 2 = 1 := by
    by_contra! hy'
    have : y % 2 = 0 := by omega
    simp [this] at hodd
  have mo : m % 2 = 1 := by
    by_contra! hm
    have : m % 2 = 0 := by omega
    simp [this] at hodd
  have hv : V (y : ℤ) 1 ∣ z ^ 2 + 1 := h.symm ▸ V_dvd_of_dvd _ (one_dvd m)
  have hyd : (y : ℤ) ∣ z ^ 2 + 1 := by
    rw [V_one] at hv
    exact (dvd_mul_left (y : ℤ) 2).trans hv
  have hy4 := odd_dvd_sq_add_one_mod_four y yo hyd
  refine ⟨hy4, fun p hp hpy => ?_, fun p hp hpm => ?_⟩
  · have hp₂ : p ≠ 2 := by
      intro he
      subst p
      omega
    exact odd_prime_dvd_sq_add_one hp hp₂ ((by exact_mod_cast hpy : (p : ℤ) ∣ (y : ℤ)).trans hyd)
  · have hpo : p % 2 = 1 := by
      apply Nat.odd_iff.mp
      apply hp.odd_of_ne_two
      intro he
      subst p
      omega
    have hVp : 0 < V (y : ℤ) p := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [← (fundamental_pow _ _).2]
      exact Pell.Solution₁.y_pow_succ_pos (by dsimp [fundamental]; positivity)
        (by dsimp [fundamental]; positivity) k
    obtain ⟨he, hrem⟩ := V_half_mod_four (y : ℤ) p
    have hm' : (p * y) % 4 = p % 4 := by rw [Nat.mul_mod, hy4, mul_one, Nat.mod_mod]
    have hr : (V (y : ℤ) p / 2) % 4 = (p % 4 : ℕ) := by exact_mod_cast hrem.trans (by exact_mod_cast hm')
    let k := (V (y : ℤ) p / 2).toNat
    have hk : (k : ℤ) = V (y : ℤ) p / 2 := Int.toNat_of_nonneg (by omega)
    have hkp : k % 4 = p % 4 := by exact_mod_cast hk ▸ hr
    have hko : k % 2 = 1 := by omega
    have hkD : (k : ℤ) ∣ z ^ 2 + 1 := by
      have hv : V (y : ℤ) p ∣ z ^ 2 + 1 := h.symm ▸ V_dvd_of_dvd _ hpm
      refine dvd_trans ?_ hv
      conv_rhs => rw [he]
      rw [hk]
      exact dvd_mul_left _ _
    exact hkp.symm.trans (odd_dvd_sq_add_one_mod_four k hko hkD)

open Real UniqueFactorizationMonoid in
theorem enumeration_index_bound {C : ℝ} (hC : 0 ≤ C) (hQ : QuarticEstimate C)
    {x y z s : ℤ} (h : IsSolution x y z s) {m : ℕ} (hm : 0 < m)
    (hV : z ^ 2 + s = V y m) :
    2 * (m : ℝ) - 1 ≤ 4 + 4 * C * (1 + 1 / log 2) ∧
      (2 ≤ y → 2 * (m : ℝ) - 1 ≤ 4 + 8 * C) := by
  have height := movingForm_of_quartic hQ x y z s h
  obtain ⟨hx, hy, hz, hs, hp⟩ := h
  let a : ℝ := x
  let b : ℝ := y
  let c : ℝ := z
  let v : ℝ := ((z ^ 2 + s : ℤ) : ℝ)
  let t := log (2 * b)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast (show 0 < x by omega)
  have hb : 1 ≤ b := by
    dsimp [b]
    exact_mod_cast (show 1 ≤ y by omega)
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast hz
  have hvg : (2 * b) ^ (2 * m - 1) ≤ v := by
    have hg := V_growth hy.le hm
    rw [← hV] at hg
    dsimp [b, v]
    exact_mod_cast hg
  have hv : 2 * b ≤ v := by
    exact (le_self_pow₀ (by linarith : 1 ≤ 2 * b) (by omega : 2 * m - 1 ≠ 0)).trans hvg
  have hv0 : 0 < v := by linarith
  have hpR : a ^ 2 - 1 = (b ^ 2 + 1) * v ^ 2 := by
    dsimp [a, b, v]
    exact_mod_cast hp
  have hvR : v = c ^ 2 + (s : ℝ) := by simp [v, c]
  have hsR : -(1 : ℝ) ≤ s := by rcases hs with rfl | rfl <;> norm_num
  have hx2 : a ^ 2 ≤ 9 / 4 * b ^ 2 * v ^ 2 := by
    have hb' : 1 ≤ b ^ 2 := by nlinarith
    have hv' : 4 ≤ v ^ 2 := by nlinarith
    nlinarith only [hpR, hv', mul_nonneg (show 0 ≤ b ^ 2 - 1 by linarith) (sq_nonneg v)]
  have hz2 : c ^ 2 ≤ 3 / 2 * v := by linarith
  have hprod : (a * c) ^ 2 ≤ (2 * b) ^ 2 * v ^ 3 := by
    rw [mul_pow]
    calc
      _ ≤ (9 / 4 * b ^ 2 * v ^ 2) * (3 / 2 * v) :=
        mul_le_mul hx2 hz2 (sq_nonneg _) (hx2.trans' (sq_nonneg _))
      _ ≤ _ := by
        have h : 0 ≤ b ^ 2 * v ^ 3 := by positivity
        nlinarith only [h]
  have hlogprod := log_le_log (by positivity : 0 < (a * c) ^ 2) hprod
  rw [log_mul (by positivity : (2 * b) ^ 2 ≠ 0) (by positivity : v ^ 3 ≠ 0),
    log_pow, log_pow, log_pow] at hlogprod
  have hrad : log ((radical (x * z).natAbs : ℕ) : ℝ) ≤ log (a * c) := by
    apply log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
    have hr := Nat.le_of_dvd (Int.natAbs_pos.mpr (by positivity : x * z ≠ 0))
      (radical_dvd_self (a := (x * z).natAbs))
    have he := Int.natAbs_of_nonneg (show 0 ≤ x * z by positivity)
    dsimp [a, c]
    rw [← Int.cast_mul, ← he, Int.cast_natCast]
    exact_mod_cast hr
  have height' : (7 / 4 : ℝ) * log v ≤
      log ((radical (x * z).natAbs : ℕ) : ℝ) + C * (1 + log (b ^ 2 + 1)) := height
  have hcost : log v ≤ 4 * t + 4 * C * (1 + log (b ^ 2 + 1)) := by
    dsimp [t]
    norm_num at hlogprod
    nlinarith only [height', hrad, hlogprod]
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have ht2 : log 2 ≤ t := log_le_log (by norm_num) (by linarith)
  have ht : 0 < t := hlog2.trans_le ht2
  have hlogg := log_le_log (by positivity : 0 < (2 * b) ^ (2 * m - 1)) hvg
  rw [log_pow, Nat.cast_sub (show 1 ≤ 2 * m by omega)] at hlogg
  push_cast at hlogg
  have conclude (K : ℝ) (hK : 1 + log (b ^ 2 + 1) ≤ K * t) :
      2 * (m : ℝ) - 1 ≤ 4 + 4 * C * K := by
    apply le_of_mul_le_mul_right _ ht
    have he := mul_le_mul_of_nonneg_left hK (show 0 ≤ 4 * C by positivity)
    change (2 * (m : ℝ) - 1) * t ≤ log v at hlogg
    nlinarith only [hlogg, hcost, he]
  constructor
  · apply conclude
    have hD := log_le_log (by positivity : 0 < b ^ 2 + 1)
      (show b ^ 2 + 1 ≤ 2 * b ^ 2 by nlinarith)
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : b ^ 2 ≠ 0), log_pow] at hD
    have hbt : t = log 2 + log b := log_mul (by norm_num) (by positivity)
    have h₂ : log 2 ≤ 1 := by
      convert log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) using 1; norm_num
    have hscale : 0 ≤ 1 / log 2 - 1 :=
      sub_nonneg.mpr ((one_le_div hlog2).mpr h₂)
    have heq : (1 / log 2 - 1) * log 2 = 1 - log 2 := by
      field_simp
    have herror := mul_le_mul_of_nonneg_left ht2 hscale
    rw [heq] at herror
    norm_num at hD
    nlinarith only [hD, hbt, herror]
  · intro hy₂
    have hb₂ : 2 ≤ b := by
      dsimp [b]
      exact_mod_cast hy₂
    have hE : exp 1 * (b ^ 2 + 1) ≤ (2 * b) ^ 2 := by
      calc
        _ ≤ 3 * (b ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right exp_one_lt_three.le (by positivity)
        _ ≤ _ := by nlinarith
    have hD := log_le_log (by positivity : 0 < exp 1 * (b ^ 2 + 1)) hE
    rw [log_mul (exp_ne_zero _) (by positivity : b ^ 2 + 1 ≠ 0),
      log_exp, log_pow] at hD
    simpa only [show 4 * C * 2 = 8 * C by ring] using conclude 2 (by simpa [t] using hD)

end HaiWalsh
