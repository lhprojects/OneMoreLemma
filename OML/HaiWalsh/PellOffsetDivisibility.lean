import OML.HaiWalsh.Pell
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! The integer norm argument in the absence of the near-square divisibility condition. -/

namespace HaiWalsh

theorem small_pell_remainder {q y X V P ε : ℤ}
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hX : 0 ≤ X) (hP : 0 ≤ P) (hε : ε = -1 ∨ ε = 1)
    (hnorm : X ^ 2 - (y ^ 2 + ε * q) * V ^ 2 = P)
    (hbound : q * V ^ 2 ≤ 4 * P) (hlarge : 5 * P < y) :
    V = 0 ∨ X = y * |V| := by
  by_cases hv : V = 0
  · exact Or.inl hv
  · right
    by_contra heq
    have hV : 1 ≤ |V| := by have := abs_pos.mpr hv; omega
    have hdiff : 1 ≤ |X - y * (|V|)| := by
      have := abs_pos.mpr (sub_ne_zero.mpr heq)
      omega
    have hsum : y ≤ X + y * |V| := by
      have hm := mul_le_mul_of_nonneg_left hV hy
      linarith only [hm, hX]
    have hnonneg : 0 ≤ X + y * |V| := hy.trans hsum
    have hlow : y ≤ |(X - y * |V|) * (X + y * |V|)| := by
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact hsum.trans (by simpa using mul_le_mul_of_nonneg_right hdiff hnonneg)
    have hfactor : (X - y * |V|) * (X + y * |V|) = P + ε * (q * V ^ 2) := by
      calc
        _ = X ^ 2 - y ^ 2 * |V| ^ 2 := by ring
        _ = _ := by rw [sq_abs]; linear_combination hnorm
    have hprod : |ε * (q * V ^ 2)| = q * V ^ 2 := by
      have hqv : 0 ≤ q * V ^ 2 := mul_nonneg hq (sq_nonneg _)
      rw [abs_mul, abs_of_nonneg hqv]
      rcases hε with rfl | rfl <;> simp
    rw [hfactor] at hlow
    have hhi := abs_add_le P (ε * (q * V ^ 2))
    rw [hprod, abs_of_nonneg hP] at hhi
    linarith only [hhi, hlow, hbound, hlarge]

private theorem integral_pell_coordinate {D x v : ℤ} (hD : 0 ≤ D) :
    IsIntegral ℤ ((x : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)) := by
  have hr : IsIntegral ℤ (Real.sqrt (D : ℝ)) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by exact_mod_cast hD)]
    exact isIntegral_intCast D
  exact (isIntegral_intCast x).add ((isIntegral_intCast v).mul hr)

private theorem dvd_offset_of_integral_power {q y ε : ℤ} {γ η ξ : ℝ} {m : ℕ}
    (hq : q ≠ 0) (hm : 0 < m) (hunit : η * ξ = 1) (hiη : IsIntegral ℤ η)
    (hiξ : IsIntegral ℤ ξ) (hpow : γ ^ m = η ^ 2)
    (htrace : γ + γ⁻¹ = 4 * (y : ℝ) ^ 2 / (q : ℝ) + 2 * (ε : ℝ)) :
    q ∣ 4 * y ^ 2 := by
  have hγ : IsIntegral ℤ γ := IsIntegral.of_pow hm (hpow ▸ hiη.pow 2)
  have hinvpow : γ⁻¹ ^ m = ξ ^ 2 := by
    rw [inv_pow, hpow, ← inv_pow, inv_eq_of_mul_eq_one_right hunit]
  have hinv : IsIntegral ℤ γ⁻¹ := IsIntegral.of_pow hm (hinvpow ▸ hiξ.pow 2)
  let t : ℚ := 4 * (y : ℚ) ^ 2 / (q : ℚ) + 2 * (ε : ℚ)
  have ht : γ + γ⁻¹ = (t : ℝ) := by simpa [t] using htrace
  obtain ⟨j, hj⟩ := (hγ.add hinv).exists_int_iff_exists_rat.mp ⟨t, ht⟩
  have hj' := htrace.symm.trans hj
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have heq : 4 * (y : ℝ) ^ 2 = (q : ℝ) * ((j : ℝ) - 2 * (ε : ℝ)) := by
    rw [mul_comm (q : ℝ)]
    apply (div_eq_iff hqR).mp
    linarith only [hj']
  exact ⟨j - 2 * ε, by exact_mod_cast heq⟩

open Zsqrtd

theorem dvd_offset_of_small_pell_unit {q y x v D ε : ℤ} {n : ℕ}
    (hq : 2 ≤ q) (hy : q ≤ y) (hx : 1 < x) (hv : 0 < v)
    (hε : ε = -1 ∨ ε = 1) (hD : D = y ^ 2 + ε * q)
    (hpell : x ^ 2 - D * v ^ 2 = 1) (hlarge : 5 * q ^ (2 * n) < y)
    (hwindow :
      let β := ((y : ℝ) + Real.sqrt (D : ℝ)) / Real.sqrt (q : ℝ)
      let γ := β ^ 2
      let η := (x : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)
      η ≤ β * γ ^ n ∧ γ ^ n ≤ β * η) : q ∣ 4 * y ^ 2 := by
  have hy2 : 2 ≤ y := hq.trans hy
  have hDlow : y ^ 2 ≤ 2 * D := by
    rw [hD]
    rcases hε with h | h <;> rw [h] <;> nlinarith only [hy, hq, mul_nonneg (show 0 ≤ y by omega)
      (show 0 ≤ y - 2 by omega)]
  have hDpos : 0 < D := by nlinarith only [hDlow, hy2]
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hyR : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  let r := Real.sqrt (D : ℝ)
  let u := (y : ℝ) + r
  let u' := (y : ℝ) - r
  let β := u / Real.sqrt (q : ℝ)
  let γ := β ^ 2
  let η := (x : ℝ) + (v : ℝ) * r
  let ξ := (x : ℝ) - (v : ℝ) * r
  let Q : ℝ := (q : ℝ) ^ n
  let θ := η / γ ^ n
  change η ≤ β * γ ^ n ∧ γ ^ n ≤ β * η at hwindow
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hDpos)
  have hr2 : r ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hDpos.le)
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqR
  have hβ : 0 < β := div_pos (add_pos hyR hr) hsqrt
  have hγ : 0 < γ := pow_pos hβ 2
  have hQ : 0 < Q := pow_pos hqR n
  have hη : 1 < η := by
    dsimp [η]
    have hxR : (1 : ℝ) < x := by exact_mod_cast hx
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    linarith only [hxR, mul_pos hvR hr]
  have hθ : 0 < θ := div_pos (by linarith) (pow_pos hγ n)
  have hηξ : η * ξ = 1 := by
    have hp : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    dsimp [η, ξ]
    linear_combination hp - (v : ℝ) ^ 2 * hr2
  have hηeq : η = θ * γ ^ n := by
    dsimp [θ]
    field_simp [hγ.ne']
  have hξeq : ξ = θ⁻¹ / γ ^ n := by
    rw [← inv_eq_of_mul_eq_one_right hηξ, hηeq]
    simp [div_eq_mul_inv, mul_comm]
  have hDreal : (D : ℝ) = (y : ℝ) ^ 2 + (ε : ℝ) * (q : ℝ) := by exact_mod_cast hD
  have huu : u * u' = -(ε : ℝ) * (q : ℝ) := by
    dsimp [u, u']
    linarith only [hr2, hDreal]
  have hγeq : γ = u ^ 2 / (q : ℝ) := by
    dsimp [γ, β]
    rw [div_pow, Real.sq_sqrt hqR.le]
  have hu2 : u ^ 2 = (q : ℝ) * γ := by
    rw [hγeq]
    field_simp
  have hnormsq : (u * u') ^ 2 = (q : ℝ) ^ 2 := by
    rw [huu]
    rcases hε with h | h <;> rw [h] <;> push_cast <;> ring
  have hu'2 : u' ^ 2 = (q : ℝ) / γ := by
    apply (eq_div_iff hγ.ne').mpr
    rw [hγeq]
    field_simp
    linear_combination hnormsq
  have htrace : γ + γ⁻¹ = 4 * (y : ℝ) ^ 2 / (q : ℝ) + 2 * (ε : ℝ) := by
    have hinv : γ⁻¹ = u' ^ 2 / (q : ℝ) := by
      rw [hu'2]
      field_simp
    rw [hinv, hγeq, ← add_div]
    field_simp
    dsimp [u, u']
    linarith only [hr2, hDreal]
  let a : Zsqrtd D := ⟨y, 1⟩
  let b : Zsqrtd D := ⟨x, v⟩
  let c := b * (star a) ^ (2 * n)
  let X := c.re
  let V := c.im
  let F := Zsqrtd.toReal hDpos.le
  have hFa : F a = u := by simp [F, a, u, r]
  have hFa' : F (star a) = u' := by simp [F, a, u', r, sub_eq_add_neg]
  have hFb : F b = η := by simp [F, b, η, r]
  have hFb' : F (star b) = ξ := by simp [F, b, ξ, r, sub_eq_add_neg]
  have hE : (X : ℝ) + (V : ℝ) * r = Q * θ := by
    change F c = Q * θ
    rw [show c = b * (star a) ^ (2 * n) by rfl, map_mul, map_pow, hFb, hFa',
      pow_mul, hu'2, div_pow]
    dsimp [Q, θ]
    ring
  have hE' : (X : ℝ) - (V : ℝ) * r = Q * θ⁻¹ := by
    have hcalc : F (star c) = (u ^ 2) ^ n * ξ := by
      simp only [c, star_mul, star_pow, star_star, map_mul, map_pow, hFa, hFb', pow_mul]
    rw [hu2, mul_pow, hξeq] at hcalc
    have hcancel : (q : ℝ) ^ n * γ ^ n * (θ⁻¹ / γ ^ n) = Q * θ⁻¹ := by
      dsimp [Q]
      field_simp [hγ.ne']
    rw [hcancel] at hcalc
    simpa [F, X, V, r, sub_eq_add_neg] using hcalc
  have hnorm : X ^ 2 - D * V ^ 2 = q ^ (2 * n) := by
    have hmul := congrArg₂ (· * ·) hE hE'
    have hθQ : (Q * θ) * (Q * θ⁻¹) = Q ^ 2 := by field_simp
    rw [hθQ, show Q ^ 2 = (q : ℝ) ^ (2 * n) by rw [← pow_mul]; ring_nf] at hmul
    have hs : (X : ℝ) ^ 2 - (D : ℝ) * (V : ℝ) ^ 2 = (q : ℝ) ^ (2 * n) := by
      linear_combination hmul + (V : ℝ) ^ 2 * hr2
    exact_mod_cast hs
  have hβθ : θ ≤ β := (div_le_iff₀ (pow_pos hγ n)).2 hwindow.1
  have hβθ' : θ⁻¹ ≤ β := by
    rw [← one_div, div_le_iff₀ hθ]
    change 1 ≤ β * (η / γ ^ n)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hγ n)).2
    simpa using hwindow.2
  have hX : 0 ≤ X := by
    have hXR : (0 : ℝ) ≤ X := by linarith only [hE, hE', mul_pos hQ hθ, mul_pos hQ (inv_pos.mpr hθ)]
    exact_mod_cast hXR
  have hsmall : q * V ^ 2 ≤ 4 * q ^ (2 * n) := by
    have huB : |2 * (V : ℝ) * r| ≤ Q * β := by
      rw [abs_le]
      have hpos := mul_le_mul_of_nonneg_left hβθ hQ.le
      have hneg := mul_le_mul_of_nonneg_left hβθ' hQ.le
      constructor <;> linarith only [hE, hE', hpos, hneg, mul_pos hQ hθ, mul_pos hQ (inv_pos.mpr hθ)]
    have hY : (y : ℝ) ≤ 2 * r := by
      by_contra! h
      have hdL : (y : ℝ) ^ 2 ≤ 2 * (D : ℝ) := by exact_mod_cast hDlow
      nlinarith only [hr2, hdL, mul_pos (sub_pos.mpr h) (show 0 < (y : ℝ) + 2 * r by positivity), sq_nonneg r]
    rw [abs_mul, abs_mul, abs_of_nonneg hr.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at huB
    have hscaled := mul_le_mul_of_nonneg_left huB hsqrt.le
    have hupper : Real.sqrt (q : ℝ) * (Q * β) ≤ Q * (4 * r) := by
      calc
        _ = Q * u := by dsimp [β]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [u]; linarith only [hY, hr]) hQ.le
    have hroot : Real.sqrt (q : ℝ) * |(V : ℝ)| ≤ 2 * Q := by
      apply le_of_mul_le_mul_right _ hr
      nlinarith only [hscaled.trans hupper]
    have hs := pow_le_pow_left₀ (by positivity) hroot 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hqR.le, sq_abs] at hs
    have hQ2 : Q ^ 2 = (q : ℝ) ^ (2 * n) := by dsimp [Q]; rw [← pow_mul, Nat.mul_comm]
    rw [hQ2] at hs
    norm_num at hs
    exact_mod_cast hs
  have hnorm' : X ^ 2 - (y ^ 2 + ε * q) * V ^ 2 = q ^ (2 * n) := hD ▸ hnorm
  have hcases := small_pell_remainder (by omega : 0 ≤ q) (by omega : 0 ≤ y) hX
    (pow_nonneg (by omega) _) hε hnorm' hsmall hlarge
  have hQ2 : Q ^ 2 = (q : ℝ) ^ (2 * n) := by dsimp [Q]; rw [← pow_mul, Nat.mul_comm]
  have hθchoices : θ = 1 ∨ θ = β ∨ θ = β⁻¹ := by
    by_cases hzero : V = 0
    · left
      rw [hzero] at hE hE' hnorm
      push_cast at hE hE'
      norm_num at hE hE' hnorm
      have hxs : (X : ℝ) ^ 2 = Q ^ 2 := by rw [hQ2]; exact_mod_cast hnorm
      have hXQ : (X : ℝ) = Q := by
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp hxs).resolve_right (by
          have hX0 : (0 : ℝ) ≤ X := by exact_mod_cast hX
          linarith only [hQ, hX0])
      apply mul_left_cancel₀ hQ.ne'
      rw [mul_one, ← hE, hXQ]
    · have hXY := hcases.resolve_left hzero
      have hXs : X ^ 2 = y ^ 2 * V ^ 2 := by rw [hXY, mul_pow, sq_abs]
      rw [hXs] at hnorm'
      have heq : -(ε * (q * V ^ 2)) = q ^ (2 * n) := by linear_combination hnorm'
      have hminus : ε = -1 := hε.resolve_right (by
        intro h
        rw [h, one_mul] at heq
        linarith only [heq, mul_nonneg (show 0 ≤ q by omega) (sq_nonneg V),
          pow_pos (show 0 < q by omega) (2 * n)])
      have hvEq : q * V ^ 2 = q ^ (2 * n) := by simpa [hminus] using heq
      have hvQR : (q : ℝ) * (V : ℝ) ^ 2 = Q ^ 2 := by rw [hQ2]; exact_mod_cast hvEq
      have hvabs : |(V : ℝ)| = Q / Real.sqrt (q : ℝ) := by
        apply (eq_div_iff hsqrt.ne').2
        have hsquares : (|(V : ℝ)| * Real.sqrt (q : ℝ)) ^ 2 = Q ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hqR.le, mul_comm]
          exact hvQR
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsquares).resolve_right (by
          have hp := mul_nonneg (abs_nonneg (V : ℝ)) hsqrt.le
          linarith only [hp, hQ])
      have hXR : (X : ℝ) = (y : ℝ) * |(V : ℝ)| := by exact_mod_cast hXY
      rcases le_total 0 (V : ℝ) with hV | hV
      · right; left
        have hVR : (V : ℝ) = Q / Real.sqrt (q : ℝ) := by simpa [abs_of_nonneg hV] using hvabs
        apply mul_left_cancel₀ hQ.ne'
        rw [← hE, hXR, hvabs, hVR]
        dsimp [β, u]
        ring
      · right; right
        have hVR : (V : ℝ) = -(Q / Real.sqrt (q : ℝ)) := by
          rw [abs_of_nonpos hV] at hvabs
          linarith only [hvabs]
        have hβinv : β⁻¹ = u' / Real.sqrt (q : ℝ) := by
          apply inv_eq_of_mul_eq_one_right
          dsimp [β]
          rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hqR.le, huu, hminus]
          norm_num [hqR.ne']
        apply mul_left_cancel₀ hQ.ne'
        rw [← hE, hXR, hvabs, hVR, hβinv]
        dsimp [u']
        ring
  have hn : 0 < n := by
    by_contra! he
    have hn0 : n = 0 := by omega
    have hXx : X = x := by simp [X, c, b, hn0]
    have hVv : V = v := by simp [V, c, b, hn0]
    rw [hXx, hVv] at hcases
    have hxy := hcases.resolve_left hv.ne'
    rw [abs_of_pos hv] at hxy
    rw [hxy, hD] at hpell
    have heq : -(ε * (q * v ^ 2)) = 1 := by linear_combination hpell
    have hvs : 1 ≤ v ^ 2 := by
      nlinarith only [hv, mul_nonneg (show 0 ≤ v - 1 by omega) (show 0 ≤ v + 1 by omega)]
    have hqv : 2 ≤ q * v ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hvs (show 0 ≤ q by omega), hq]
    rcases hε with h | h <;> rw [h] at heq <;> linarith only [heq, hqv]
  have hpower : ∃ m : ℕ, 0 < m ∧ γ ^ m = η ^ 2 := by
    rcases hθchoices with h | h | h
    · exact ⟨2 * n, by omega, by rw [hηeq, h, one_mul, ← pow_mul γ n 2, Nat.mul_comm n 2]⟩
    · refine ⟨2 * n + 1, by omega, ?_⟩
      rw [hηeq, h, mul_pow, ← pow_mul γ n, pow_succ γ (2 * n), Nat.mul_comm n]
      change γ ^ (2 * n) * γ = γ * γ ^ (2 * n)
      ring
    · refine ⟨2 * n - 1, by omega, ?_⟩
      apply mul_right_cancel₀ hγ.ne'
      rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega,
        hηeq, h, mul_pow, ← pow_mul γ n, Nat.mul_comm n]
      dsimp [γ]
      field_simp
  obtain ⟨m, hm, hpow⟩ := hpower
  exact dvd_offset_of_integral_power (by omega : q ≠ 0) hm hηξ
    (integral_pell_coordinate hDpos.le)
    (by simpa [ξ, r, sub_eq_add_neg, neg_mul] using
      (integral_pell_coordinate (x := x) (v := -v) hDpos.le)) hpow htrace

theorem dvd_offset_of_bounded_pell_unit {q y x v D ε : ℤ} {N : ℕ}
    (hq : 2 ≤ q) (hy : q ≤ y) (hx : 1 < x) (hv : 0 < v)
    (hε : ε = -1 ∨ ε = 1) (hD : D = y ^ 2 + ε * q)
    (hpell : x ^ 2 - D * v ^ 2 = 1) (hlarge : 5 * q ^ (2 * N) < y)
    (hupper :
      let β := ((y : ℝ) + Real.sqrt (D : ℝ)) / Real.sqrt (q : ℝ)
      let η := (x : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)
      η ≤ β * (β ^ 2) ^ N) : q ∣ 4 * y ^ 2 := by
  let β := ((y : ℝ) + Real.sqrt (D : ℝ)) / Real.sqrt (q : ℝ)
  let γ := β ^ 2
  let η := (x : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)
  change η ≤ β * γ ^ N at hupper
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hβ : 1 < β := by
    dsimp [β]
    apply (lt_div_iff₀ (Real.sqrt_pos.2 (by linarith only [hqR]))).2
    have hqY : (q : ℝ) ≤ y := by exact_mod_cast hy
    linarith only [hqY, Real.sqrt_lt_self_iff.mpr hqR, Real.sqrt_nonneg (D : ℝ)]
  have hη : 1 < η := by
    dsimp [η]
    have hxR : (1 : ℝ) < x := by exact_mod_cast hx
    have hvR : (0 : ℝ) ≤ v := by exact_mod_cast hv.le
    linarith only [hxR, mul_nonneg hvR (Real.sqrt_nonneg (D : ℝ))]
  have hex : ∃ n : ℕ, η ≤ β * γ ^ n := ⟨N, hupper⟩
  let n := Nat.find hex
  have hn : n ≤ N := Nat.find_min' hex hupper
  have hle : η ≤ β * γ ^ n := Nat.find_spec hex
  have hge : γ ^ n ≤ β * η := by
    cases h : n with
    | zero =>
      rw [pow_zero]
      nlinarith only [hη, hβ, mul_nonneg (show 0 ≤ β - 1 by linarith)
        (show 0 ≤ η - 1 by linarith)]
    | succ j =>
      have hj := lt_of_not_ge (Nat.find_min hex (m := j) (by change j < n; rw [h]; omega))
      calc
        γ ^ (j + 1) = β * (β * γ ^ j) := by rw [pow_succ]; dsimp [γ]; ring
        _ ≤ β * η := (mul_lt_mul_of_pos_left hj (by linarith only [hβ])).le
  have hbound : q ^ (2 * n) ≤ q ^ (2 * N) :=
    pow_le_pow_right₀ (by omega : 1 ≤ q) (by omega)
  exact dvd_offset_of_small_pell_unit hq hy hx hv hε hD hpell
    (by linarith only [hbound, hlarge]) ⟨hle, hge⟩

/-- The small-unit lemma with the quotient window as it is written in the
manuscript. -/
theorem dvd_offset_of_pell_unit_in_window {q y x v ε : ℤ} {N : ℕ}
    (hq : 2 ≤ q) (hy : q ≤ y) (hx : 1 < x) (hv : 0 < v) (hε : ε = -1 ∨ ε = 1)
    (hp : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1)
    (hlarge : 5 * q ^ (2 * N) < y)
    (hwindow :
      let D := y ^ 2 + ε * q
      let β := ((y : ℝ) + Real.sqrt (D : ℝ)) / Real.sqrt (q : ℝ)
      let γ := β ^ 2
      let u := (x : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)
      β⁻¹ ≤ u / γ ^ N ∧ u / γ ^ N ≤ β) :
    q ∣ 4 * y ^ 2 := by
  let D := y ^ 2 + ε * q
  let β := ((y : ℝ) + Real.sqrt (D : ℝ)) / Real.sqrt (q : ℝ)
  let γ := β ^ 2
  let u := (x : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)
  have hβ : 0 < β := div_pos
    (add_pos_of_pos_of_nonneg (by exact_mod_cast (show 0 < y by omega)) (Real.sqrt_nonneg _))
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega)))
  have hγ : 0 < γ ^ N := pow_pos (pow_pos hβ _) _
  change β⁻¹ ≤ u / γ ^ N ∧ u / γ ^ N ≤ β at hwindow
  refine dvd_offset_of_small_pell_unit hq hy hx hv hε rfl hp hlarge
    ⟨(div_le_iff₀ hγ).mp hwindow.2, ?_⟩
  have hlo := (le_div_iff₀ hγ).mp hwindow.1
  rw [← div_eq_inv_mul, div_le_iff₀ hβ, mul_comm u] at hlo
  exact hlo

end HaiWalsh
