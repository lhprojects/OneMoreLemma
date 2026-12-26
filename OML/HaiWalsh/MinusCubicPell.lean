import OML.HaiWalsh.MovingForm

/-! The Pell parametrization and uniform index bound for the cubic shift. -/

open Polynomial Polynomial.Chebyshev Real UniqueFactorizationMonoid
open scoped Polynomial

namespace HaiWalsh.MinusCubic

def IsSolution (x y z : ℤ) : Prop :=
  1 < x ∧ 2 ≤ y ∧ 0 < z ∧ x ^ 2 - 1 = (y ^ 2 - 1) * (z ^ 3 + 1) ^ 2

/-- The first positive Pell solution for the discriminant `y² - 1`. -/
def unit (y : ℤ) : Pell.Solution₁ (y ^ 2 - 1) :=
  Pell.Solution₁.mk y 1 (by ring)

@[simp] theorem unit_x (y : ℤ) : (unit y).x = y := rfl

@[simp] theorem unit_y (y : ℤ) : (unit y).y = 1 := rfl

theorem unit_isFundamental {y : ℤ} (hy : 2 ≤ y) : Pell.IsFundamental (unit y) := by
  refine ⟨by simpa using (show 1 < y by omega), by simp, ?_⟩
  intro a ha
  have hv : a.y ≠ 0 := Pell.Solution₁.y_ne_zero_of_one_lt_x ha
  have hvsq : 1 ≤ a.y ^ 2 := by
    rcases lt_or_gt_of_ne hv with h | h <;> nlinarith
  have hd : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hsq : y ^ 2 ≤ a.x ^ 2 := by
    nlinarith only [a.prop, mul_nonneg hd (sub_nonneg.mpr hvsq)]
  simpa using le_of_sq_le_sq hsq (show 0 ≤ a.x by omega)

private theorem pow_recurrence {D : ℤ} (a : Pell.Solution₁ D) (n : ℕ) :
    (a ^ (n + 2)).y = 2 * a.x * (a ^ (n + 1)).y - (a ^ n).y := by
  rw [show n + 2 = n + 1 + 1 by omega, pow_succ a (n + 1), Pell.Solution₁.y_mul,
    pow_succ a n, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -(a ^ n).y * a.prop

theorem pow_coeff (y : ℤ) (d : ℕ) :
    ((unit y) ^ (d + 1)).y = (U ℤ (d : ℤ)).eval y := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    change ((unit y) ^ 2).y = _
    rw [pow_two (unit y), Pell.Solution₁.y_mul]
    simp [U_one]
    ring
  | more d ih ih' =>
    change ((unit y) ^ ((d + 1) + 2)).y = (U ℤ (↑(d + 2) : ℤ)).eval y
    rw [pow_recurrence, ih', ih, unit_x, show (↑(d + 2) : ℤ) = (d : ℤ) + 2 by simp,
      U_add_two]
    simp

theorem parameterization {x y z : ℤ} (h : IsSolution x y z) :
    ∃ d : ℕ, x = ((unit y) ^ (d + 1)).x ∧ z ^ 3 + 1 = (U ℤ (d : ℤ)).eval y := by
  obtain ⟨hx, hy, hz, he⟩ := h
  let a := Pell.Solution₁.mk (d := y ^ 2 - 1) x (z ^ 3 + 1) (by linarith only [he])
  obtain ⟨n, hn⟩ := (unit_isFundamental hy).eq_pow_of_nonneg (a := a)
    (by simpa [a] using (show 0 < x by omega)) (by simp [a]; positivity)
  have hx' : x = (unit y ^ n).x := congrArg Pell.Solution₁.x hn
  have hv' : z ^ 3 + 1 = (unit y ^ n).y := congrArg Pell.Solution₁.y hn
  cases n with
  | zero => simp at hx'; omega
  | succ d => exact ⟨d, hx', hv'.trans (pow_coeff y d)⟩

private theorem pell_x_le_y_mul {y : ℤ} {a : Pell.Solution₁ (y ^ 2 - 1)} (hy : 0 ≤ y)
    (ha : 1 ≤ a.y) : a.x ≤ y * a.y := by
  have hvsq : 1 ≤ a.y ^ 2 := by nlinarith
  have hs : a.x ^ 2 ≤ (y * a.y) ^ 2 := by nlinarith only [a.prop, hvsq]
  exact le_of_sq_le_sq hs (mul_nonneg hy (by omega))

theorem coefficient_bounds {y : ℤ} (hy : 2 ≤ y) (d : ℕ) :
    y ^ d ≤ (U ℤ (d : ℤ)).eval y ∧ (U ℤ (d : ℤ)).eval y ≤ (2 * y) ^ d := by
  rw [← pow_coeff]
  have hy0 : 0 < (unit y).x := by simpa using (show 0 < y by omega)
  have hv0 : 0 < (unit y).y := by simp
  induction d with
  | zero => simp
  | succ d ih =>
    let a := unit y ^ (d + 1)
    have hax : 0 < a.x := Pell.Solution₁.x_pow_pos hy0 (d + 1)
    have hay : 0 < a.y := Pell.Solution₁.y_pow_succ_pos hy0 hv0 d
    have hstep : ((unit y) ^ ((d + 1) + 1)).y = a.x + y * a.y := by
      rw [pow_succ (unit y) (d + 1), Pell.Solution₁.y_mul, unit_x, unit_y, mul_one, mul_comm a.y]
    obtain ⟨hlo, hup⟩ : y ^ d ≤ a.y ∧ a.y ≤ (2 * y) ^ d := ih
    have hmax := pell_x_le_y_mul (by omega : 0 ≤ y) (show 1 ≤ a.y by omega)
    change y ^ (d + 1) ≤ _ ∧ _ ≤ (2 * y) ^ (d + 1)
    rw [hstep, pow_succ y d, pow_succ (2 * y) d]
    constructor
    · nlinarith only [hax, mul_le_mul_of_nonneg_left hlo (show 0 ≤ y by omega)]
    · nlinarith only [hmax, mul_le_mul_of_nonneg_left hup (show 0 ≤ 2 * y by omega)]

theorem index_one_family (y : ℤ) : (U ℤ 1).eval y = 2 * y := by
  simp [U_one]

theorem coefficient_two (y : ℤ) : (U ℤ 2).eval y = 4 * y ^ 2 - 1 := by
  change (U ℤ (0 + 2)).eval y = _
  rw [U_add_two, zero_add, U_one, U_zero]
  simp
  ring

theorem exceptional_index_lower {y z : ℤ} (hz : 0 < z) {d : ℕ}
    (hv : z ^ 3 + 1 = (U ℤ (d : ℤ)).eval y) (hex : z ^ 3 + 1 ≠ 2 * y) :
    3 ≤ d := by
  by_contra! hsmall
  interval_cases d
  · simp [U_zero] at hv
    nlinarith [show 0 < z ^ 3 by positivity]
  · exact hex (by simpa [index_one_family] using hv)
  · have hmod : (z : ZMod 4) ^ 3 = 2 := by
      rw [show (↑(2 : ℕ) : ℤ) = 2 by norm_num, coefficient_two] at hv
      have h := congrArg (Int.castRingHom (ZMod 4)) hv
      norm_num at h
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_sub] at h
      exact (eq_sub_of_add_eq h).trans (by decide)
    exact (by decide : ∀ a : ZMod 4, a ^ 3 ≠ 2) _ hmod

theorem log_radical_le_of_dvd_cube {a b : ℤ} (hb : 0 < b) (h : a ∣ b ^ 3) :
    log ((radical a.natAbs : ℕ) : ℝ) ≤ log (b : ℝ) := by
  have hb' : 0 < b.natAbs := Int.natAbs_pos.mpr hb.ne'
  have hdvd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow] at hdvd
  have hr := radical_dvd_radical hdvd (pow_ne_zero 3 hb'.ne')
  rw [radical_pow _ (by decide : (3 : ℕ) ≠ 0)] at hr
  have hle : (radical a.natAbs : ℕ) ≤ b.natAbs :=
    Nat.le_of_dvd hb' (hr.trans radical_dvd_self)
  apply log_le_log (Nat.cast_pos.mpr (Nat.radical_pos _))
  rw [← Int.natAbs_of_nonneg hb.le, Int.cast_natCast]
  exact_mod_cast hle

theorem index_bound {C : ℝ} (hC : 0 ≤ C) (hquartic : QuarticEstimate C)
    {x y z : ℤ} (h : IsSolution x y z) {d : ℕ}
    (hv : z ^ 3 + 1 = (U ℤ (d : ℤ)).eval y) :
    (d : ℝ) ≤ (12 / 5) * (1 + C * (2 + 1 / log 2)) := by
  obtain ⟨hx, hy, hz, he⟩ := h
  let D : ℤ := y ^ 2 - 1
  let v : ℤ := z ^ 3 + 1
  let f := affineCubic D (1 : ℤ)
  have hD : 0 < D := by dsimp [D]; nlinarith
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hrel : (D * v ^ 2 + 1) = x ^ 2 := by dsimp [D, v]; linarith only [he]
  have hf : f.eval v = x ^ 2 * z ^ 3 := by
    have h1 : v - 1 = z ^ 3 := by dsimp [v]; ring
    simp [f, affineCubic, h1, hrel, mul_comm]
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    simpa [f, affineCubic] using affineCubic_separable (s := (1 : ℚ))
      (by exact_mod_cast hD : (0 : ℚ) < (D : ℚ))
  have hcoef : (f.coeff 0).natAbs = 1 := by norm_num [f, affineCubic_coeff]
  have hheight := hquartic f v (affineCubic_degree hD.ne') hsep hcoef hvpos
    (by rw [hf]; positivity)
  have hrad : log ((radical (f.eval v).natAbs : ℕ) : ℝ) ≤ log (x : ℝ) + log (z : ℝ) := by
    have h := log_radical_le_of_dvd_cube (a := f.eval v) (b := x * z)
      (mul_pos (by omega) hz) (by refine ⟨x, ?_⟩; rw [hf]; ring)
    rw [Int.cast_mul, log_mul (by exact_mod_cast (show x ≠ 0 by omega))
      (by exact_mod_cast hz.ne')] at h
    exact h
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have huv : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hlogx : log (x : ℝ) ≤ log (y : ℝ) + log (v : ℝ) := by
    let a := Pell.Solution₁.mk (d := D) x v (by linarith only [hrel])
    have hle : x ≤ y * v := pell_x_le_y_mul (a := a) (by omega) (by simpa [a] using
      (show 1 ≤ v by omega))
    have h := log_le_log (by exact_mod_cast (show 0 < x by omega))
      (by exact_mod_cast hle : (x : ℝ) ≤ (y : ℝ) * (v : ℝ))
    rwa [log_mul (by positivity) huv.ne'] at h
  have hlogz : 3 * log (z : ℝ) ≤ log (v : ℝ) := by
    have hzle : z ^ 3 ≤ v := by dsimp [v]; omega
    have h := log_le_log (by exact_mod_cast (show 0 < z ^ 3 by positivity))
      (by exact_mod_cast hzle : (z : ℝ) ^ 3 ≤ (v : ℝ))
    rw [log_pow] at h
    simpa using h
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogy : log 2 ≤ log (y : ℝ) := log_le_log (by norm_num) hyR
  have hone : 1 ≤ (1 / log 2) * log (y : ℝ) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog2).mpr hlogy
  have hlogD : log (D.natAbs : ℝ) ≤ 2 * log (y : ℝ) := by
    have hcast : (D.natAbs : ℝ) = (y : ℝ) ^ 2 - 1 := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hD.le]
      simp [D]
    rw [hcast]
    have h := log_le_log (by nlinarith : 0 < (y : ℝ) ^ 2 - 1)
      (by linarith : (y : ℝ) ^ 2 - 1 ≤ (y : ℝ) ^ 2)
    rw [log_pow] at h
    simpa using h
  have herr : C * (1 + log (D.natAbs : ℝ)) ≤
      C * ((2 + 1 / log 2) * log (y : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    rw [add_mul]
    linarith only [hone, hlogD]
  have hdeg : (y : ℝ) ^ d ≤ (v : ℝ) := by
    have hb := (coefficient_bounds hy d).1
    rw [← hv] at hb
    exact_mod_cast hb
  have hlow := log_le_log (by positivity : 0 < (y : ℝ) ^ d) hdeg
  rw [log_pow] at hlow
  rw [show coefficientHeight f = D.natAbs from affineCubic_height hD (Or.inr rfl)] at hheight
  apply le_of_mul_le_mul_right _ (hlog2.trans_le hlogy)
  have heq : (12 / 5 * (1 + C * (2 + 1 / log 2))) * log (y : ℝ) =
      12 / 5 * (log (y : ℝ) + C * ((2 + 1 / log 2) * log (y : ℝ))) := by ring
  rw [heq]
  linarith only [hheight, hrad, hlogx, hlogz, herr, hlow]

end HaiWalsh.MinusCubic
