import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OML.HaiWalsh.MinusChebyshev
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

/-! The auxiliary quadratic order for offsets dividing four times the square. -/

namespace HaiWalsh.NearSquarePell

open QuadraticAlgebra

theorem dvd_square_iff {a h b : ℤ} (ha : Squarefree a) (hh : h ≠ 0) :
    a * h ^ 2 ∣ b ^ 2 ↔ a * h ∣ b := by
  constructor
  · intro hd
    have hh' : h ∣ b := (Int.pow_dvd_pow_iff two_ne_zero).mp ((dvd_mul_left _ _).trans hd)
    obtain ⟨c, rfl⟩ := hh'
    have hc : a ∣ c ^ 2 := by
      apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hh)).mp
      simpa only [mul_pow, mul_comm (h ^ 2) a] using hd
    exact mul_dvd_mul (dvd_refl h) ((ha.dvd_pow_iff_dvd two_ne_zero).mp hc)
      |> fun hd' => by rwa [mul_comm h a] at hd'
  · rintro ⟨c, rfl⟩
    refine ⟨a * c ^ 2, by ring⟩

theorem offset_decomposition {q y : ℕ} (hq : 0 < q) (hy : 0 < y)
    (hd : q ∣ 4 * y ^ 2) :
    ∃ a h t : ℕ, Squarefree a ∧ 0 < a ∧ 0 < h ∧ 0 < t ∧
      q = a * h ^ 2 ∧ 2 * y = a * t * h := by
  obtain ⟨h, a, heq, ha⟩ := exists_sq_mul_squarefree q
  have hh : 0 < h := by by_contra! hz; simp [show h = 0 by omega] at heq; omega
  have ha' : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hq' : q = a * h ^ 2 := by rw [mul_comm, heq]
  have hdiv : (a : ℤ) * (h : ℤ) ^ 2 ∣ ((2 : ℤ) * (y : ℤ)) ^ 2 := by
    have hd' : a * h ^ 2 ∣ (2 * y) ^ 2 := by rw [← hq', mul_pow]; exact hd
    exact_mod_cast hd'
  have ha'' : Squarefree (a : ℤ) := by simpa [← Int.squarefree_natAbs] using ha
  have hd' := (dvd_square_iff ha'' (by exact_mod_cast hh.ne')).mp hdiv
  have hd'' : a * h ∣ 2 * y := by exact_mod_cast hd'
  obtain ⟨t, ht⟩ := hd''
  have ht' : 0 < t := by by_contra! hz; simp [show t = 0 by omega] at ht; omega
  exact ⟨a, h, t, ha, ha', hh, ht', hq', by simpa [mul_assoc, mul_comm h t] using ht⟩

/-- The order with integral basis `1, ℓ`, where `ℓ² = at ℓ + εa`. -/
abbrev Order (a t ε : ℤ) := QuadraticAlgebra ℤ (ε * a) (a * t)

def discr (a t ε : ℤ) : ℤ := (a * t) ^ 2 + 4 * ε * a

noncomputable def root (a t ε : ℤ) : ℝ :=
  ((a * t : ℤ) + Real.sqrt (discr a t ε : ℝ)) / 2

private theorem root_relation {a t ε : ℤ} (hd : 0 ≤ discr a t ε) :
    root a t ε * root a t ε =
      (ε * a : ℤ) • (1 : ℝ) + (a * t : ℤ) • root a t ε := by
  have hs := Real.sq_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ discr a t ε)
  unfold root
  rw [zsmul_eq_mul, zsmul_eq_mul]
  simp only [discr, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hs ⊢
  linear_combination hs / 4

noncomputable def toReal {a t ε : ℤ} (hd : 0 ≤ discr a t ε) : Order a t ε →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨root a t ε, root_relation hd⟩

theorem toReal_mk {a t ε : ℤ} (hd : 0 ≤ discr a t ε) (k V : ℤ) :
    toReal hd (⟨k, V⟩ : Order a t ε) =
      (k : ℝ) + (V : ℝ) * root a t ε := by
  simp [toReal, QuadraticAlgebra.lift, zsmul_eq_mul]

theorem toReal_trace_im {a t ε : ℤ} (hd : 0 ≤ discr a t ε) (z : Order a t ε) :
    toReal hd z =
      ((z.trace : ℝ) + (z.im : ℝ) * Real.sqrt (discr a t ε : ℝ)) / 2 := by
  rcases z with ⟨k, V⟩
  rw [toReal_mk]
  simp [root, trace_def]
  ring

theorem toReal_star_trace_im {a t ε : ℤ} (hd : 0 ≤ discr a t ε) (z : Order a t ε) :
    toReal hd (star z) =
      ((z.trace : ℝ) - (z.im : ℝ) * Real.sqrt (discr a t ε : ℝ)) / 2 := by
  rw [toReal_trace_im hd, trace_star, im_star, Int.cast_neg]
  ring

theorem toReal_range {a t ε : ℤ} (hd : 0 ≤ discr a t ε) :
    (toReal hd).range = Algebra.adjoin ℤ {root a t ε} :=
  QuadraticAlgebra.range_lift (root_relation hd)

theorem toReal_injective {a t ε : ℤ} (hd : 0 ≤ discr a t ε)
    (hns : ¬ IsSquare (discr a t ε)) : Function.Injective (toReal hd) := by
  intro z w heq
  rw [toReal_trace_im, toReal_trace_im] at heq
  have him : z.im = w.im := by
    by_contra him
    have himR : (z.im : ℝ) - (w.im : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast him)
    have hrat := (irrational_sqrt_intCast_iff_of_nonneg hd).mpr hns
    apply hrat.ne_rational (w.trace - z.trace) (z.im - w.im)
    push_cast
    apply (eq_div_iff himR).mpr
    linarith only [heq]
  have htrace : z.trace = w.trace := by
    rw [him] at heq
    have hp : (z.trace : ℝ) = w.trace := by linarith only [heq]
    exact_mod_cast hp
  ext
  · rw [trace_def, trace_def, him] at htrace
    omega
  · exact him

theorem trace_sq_sub_discr_mul_im_sq {a t ε : ℤ} (z : Order a t ε) :
    z.trace ^ 2 - discr a t ε * z.im ^ 2 = 4 * z.norm := by
  simp [trace_def, discr, norm_def]
  ring

theorem trace_parity {a t ε : ℤ} (z : Order a t ε) :
    2 ∣ z.trace - a * t * z.im := by
  exact ⟨z.re, by rw [trace_def]; ring⟩

theorem exists_trace_im {a t ε X V : ℤ} (hp : 2 ∣ X - a * t * V) :
    ∃ z : Order a t ε, z.trace = X ∧ z.im = V := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨⟨k, V⟩, by change 2 * k + a * t * V = X; omega, rfl⟩

/-- The norm-one candidate, in the integral basis of the auxiliary order. -/
def unit (a t ε : ℤ) : Order a t ε :=
  if a = 1 ∧ ε = -1 then ⟨0, 1⟩ else ⟨ε, t⟩

theorem unit_norm {a t ε : ℤ} (hε : ε = -1 ∨ ε = 1) : (unit a t ε).norm = 1 := by
  by_cases h : a = 1 ∧ ε = -1
  · simp [unit, h, norm_def]
  · have hs : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp [unit, h, norm_def]
    linear_combination hs

theorem unit_im (a t ε : ℤ) :
    (unit a t ε).im = if a = 1 ∧ ε = -1 then 1 else t := by
  by_cases h : a = 1 ∧ ε = -1 <;> simp [unit, h]

theorem unit_trace (a t ε : ℤ) :
    (unit a t ε).trace = if a = 1 ∧ ε = -1 then t else a * t ^ 2 + 2 * ε := by
  by_cases h : a = 1 ∧ ε = -1
  · simp [unit, h, trace_def]
  · simp [unit, h, trace_def]
    ring

theorem toReal_star_of_norm_one {a t ε : ℤ} {hd : 0 ≤ discr a t ε}
    {z : Order a t ε} (hn : z.norm = 1) :
    toReal hd (star z) = (toReal hd z)⁻¹ := by
  apply (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← map_mul, ← algebraMap_norm_eq_mul_star, hn, map_one, map_one]

private theorem trace_im_pos {a t ε : ℤ} {hd : 0 ≤ discr a t ε}
    {z : Order a t ε} (hn : z.norm = 1) (hz : 1 < toReal hd z) :
    0 < z.trace ∧ 0 < z.im := by
  have hp := inv_pos.mpr (zero_lt_one.trans hz)
  have hl := inv_lt_one_of_one_lt₀ hz
  rw [← toReal_star_of_norm_one hn, toReal_star_trace_im] at hp hl
  rw [toReal_trace_im] at hz
  have htrace : (0 : ℝ) < z.trace := by linarith only [hz, hp]
  have him : 0 < (z.im : ℝ) * Real.sqrt (discr a t ε : ℝ) := by
    linarith only [hz, hl]
  exact ⟨by exact_mod_cast htrace, by
    exact_mod_cast pos_of_mul_pos_left him (Real.sqrt_nonneg _)⟩

private theorem toReal_gt_one_of_trace_im_pos {a t ε : ℤ}
    (hd : 0 < discr a t ε) {z : Order a t ε} (hn : z.norm = 1)
    (hx : 0 < z.trace) (hv : 0 < z.im) : 1 < toReal hd.le z := by
  have hΔ : (0 : ℝ) < discr a t ε := by exact_mod_cast hd
  have hx' : (0 : ℝ) < z.trace := by exact_mod_cast hx
  have hv' : (0 : ℝ) < z.im := by exact_mod_cast hv
  have hprod := mul_pos hv' (Real.sqrt_pos.mpr hΔ)
  have hpos : 0 < toReal hd.le z := by rw [toReal_trace_im]; linarith only [hx', hprod]
  have hstar : toReal hd.le (star z) < toReal hd.le z := by
    rw [toReal_star_trace_im, toReal_trace_im]
    linarith only [hprod]
  by_contra! hle
  have hge := (one_le_inv₀ hpos).mpr hle
  rw [toReal_star_of_norm_one hn] at hstar
  exact hstar.not_ge (hle.trans hge)

theorem unit_trace_pos {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t)
    (hε : ε = -1 ∨ ε = 1) (hd : 0 < discr a t ε) :
    0 < (unit a t ε).trace := by
  rw [unit_trace]
  split_ifs
  · exact ht
  · rcases hε with rfl | rfl
    · have hprod : 0 < a * (a * t ^ 2 - 4) := by
        unfold discr at hd
        nlinarith only [hd]
      nlinarith only [pos_of_mul_pos_right hprod ha.le]
    · positivity

theorem unit_gt_one {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t)
    (hε : ε = -1 ∨ ε = 1) (hd : 0 < discr a t ε) :
    1 < toReal hd.le (unit a t ε) := by
  apply toReal_gt_one_of_trace_im_pos hd (unit_norm hε) (unit_trace_pos ha ht hε hd)
  rw [unit_im]
  split_ifs <;> omega

theorem unit_im_le {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t)
    (hε : ε = -1 ∨ ε = 1) {z : Order a t ε} (hn : z.norm = 1)
    (hx : 0 < z.trace) (hv : 0 < z.im) :
    (unit a t ε).im ≤ z.im := by
  rw [unit_im]
  split_ifs with h
  · omega
  by_contra! hsmall
  let V := z.im
  let X := z.trace
  let B := a * t * V
  change V < t at hsmall
  change 0 < X at hx
  change 0 < V at hv
  have hnorm : X ^ 2 = B ^ 2 + 4 * ε * a * V ^ 2 + 4 := by
    have hc := trace_sq_sub_discr_mul_im_sq z
    rw [hn] at hc
    change X ^ 2 - discr a t ε * V ^ 2 = 4 * 1 at hc
    dsimp [discr] at hc
    dsimp [B]
    linear_combination hc
  obtain ⟨k, hk⟩ := trace_parity z
  change X - B = 2 * k at hk
  have hB : 0 < B := by dsimp [B]; positivity
  have haV : 0 < a * V := by positivity
  have hgap := mul_pos haV (sub_pos.mpr hsmall)
  have havsq : 0 < a * V ^ 2 := by positivity
  rcases hε with he | he
  · have ha2 : 2 ≤ a := by omega
    have hV2 : 1 ≤ V ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ V - 1 by omega) (show 0 ≤ V + 1 by omega)
      nlinarith only [hp]
    have hstrong : 2 ≤ a * V ^ 2 := by
      nlinarith only [ha2, mul_le_mul_of_nonneg_left hV2 ha.le]
    rw [he] at hnorm
    have hlt : X ^ 2 < B ^ 2 := by linarith only [hnorm, hstrong]
    have hXB : X < B := lt_of_not_ge fun hge =>
      hlt.not_ge (pow_le_pow_left₀ hB.le hge 2)
    have hXB' : X ≤ B - 2 := by omega
    have hsq := pow_le_pow_left₀ hx.le hXB' 2
    dsimp [B] at hsq
    dsimp [B] at hnorm
    nlinarith only [hsq, hnorm, hgap]
  · rw [he] at hnorm
    have hlt : B ^ 2 < X ^ 2 := by linarith only [hnorm, havsq]
    have hBX : B < X := lt_of_not_ge fun hge =>
      hlt.not_ge (pow_le_pow_left₀ hx.le hge 2)
    have hBX' : B + 2 ≤ X := by omega
    have hsq := pow_le_pow_left₀ (by omega : 0 ≤ B + 2) hBX' 2
    dsimp [B] at hsq
    dsimp [B] at hnorm
    nlinarith only [hsq, hnorm, hgap]

theorem unit_minimal {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t)
    (hε : ε = -1 ∨ ε = 1) (hd : 0 < discr a t ε) {z : Order a t ε}
    (hn : z.norm = 1) (hz : 1 < toReal hd.le z) :
    toReal hd.le (unit a t ε) ≤ toReal hd.le z := by
  have huv := unit_im_le ha ht hε hn (trace_im_pos hn hz).1 (trace_im_pos hn hz).2
  by_contra! h
  have hInv := inv_strictAnti₀ (zero_lt_one.trans hz) h
  rw [← toReal_star_of_norm_one hn, ← toReal_star_of_norm_one (unit_norm hε),
    toReal_star_trace_im, toReal_star_trace_im] at hInv
  rw [toReal_trace_im, toReal_trace_im] at h
  have huv' : ((unit a t ε).im : ℝ) ≤ z.im := by exact_mod_cast huv
  have hm := mul_le_mul_of_nonneg_right huv' (Real.sqrt_nonneg (discr a t ε : ℝ))
  linarith only [h, hInv, hm]

theorem eq_pow_of_toReal_gt_one {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t)
    (hε : ε = -1 ∨ ε = 1) (hd : 0 < discr a t ε) {z : Order a t ε}
    (hn : z.norm = 1) (hz : 1 < toReal hd.le z) :
    ∃ n : ℕ, 0 < n ∧ z = unit a t ε ^ n := by
  let u := unit a t ε
  let f := toReal hd.le
  have hu : 1 < f u := unit_gt_one ha ht hε hd
  have hun : u.norm = 1 := unit_norm hε
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hz.le hu
  let w := z * star (u ^ n)
  have hun' : (u ^ n).norm = 1 := by rw [map_pow, hun, one_pow]
  have hw : w.norm = 1 := by
    rw [show w = z * star (u ^ n) by rfl, map_mul, QuadraticAlgebra.norm_star, hn, hun', mul_one]
  have hu' := pow_pos (zero_lt_one.trans hu) n
  have hval : f w = f z / f u ^ n := by
    change f (z * star (u ^ n)) = _
    rw [map_mul, show f (star (u ^ n)) = (f (u ^ n))⁻¹ from
      toReal_star_of_norm_one hun', map_pow, div_eq_mul_inv]
  have hlo' : 1 ≤ f w := by rw [hval, le_div_iff₀ hu', one_mul]; exact hlo
  have hhi' : f w < f u := by rw [hval, div_lt_iff₀ hu', ← pow_succ']; exact hhi
  have hw1 : f w = 1 := by
    refine le_antisymm ?_ hlo'
    by_contra! h
    exact hhi'.not_ge (unit_minimal ha ht hε hd hw h)
  have hwstar : f (star w) = 1 := by
    change toReal hd.le (star w) = 1
    rw [toReal_star_of_norm_one hw, show toReal hd.le w = 1 from hw1, inv_one]
  change toReal hd.le w = 1 at hw1
  change toReal hd.le (star w) = 1 at hwstar
  rw [toReal_trace_im] at hw1
  rw [toReal_star_trace_im] at hwstar
  have hΔ : (0 : ℝ) < Real.sqrt (discr a t ε : ℝ) := by
    exact Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have him : w.im = 0 := by
    have hm : (w.im : ℝ) * Real.sqrt (discr a t ε : ℝ) = 0 := by linarith only [hw1, hwstar]
    exact_mod_cast (mul_eq_zero.mp hm).resolve_right hΔ.ne'
  have hre : w.re = 1 := by
    have htr : (w.trace : ℝ) = 2 := by linarith only [hw1, hwstar]
    have htr' : w.trace = 2 := by exact_mod_cast htr
    rw [trace_def, him] at htr'
    omega
  have hweq : w = 1 := by ext <;> simp [hre, him]
  have hcancel : star (u ^ n) * u ^ n = 1 := by
    rw [mul_comm, ← algebraMap_norm_eq_mul_star, hun', map_one]
  have hzn : z = u ^ n := by
    calc
      z = w * u ^ n := by rw [show w = z * star (u ^ n) by rfl, mul_assoc, hcancel, mul_one]
      _ = u ^ n := by rw [hweq, one_mul]
  have hpos : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    rw [hzn, hn0, pow_zero, map_one] at hz
    exact (lt_irrefl 1) hz
  exact ⟨n, hpos, hzn⟩

theorem discr_relation {q y a h t ε : ℤ} (hq : q = a * h ^ 2)
    (hy : 2 * y = a * t * h) : h ^ 2 * discr a t ε = 4 * (y ^ 2 + ε * q) := by
  rw [hq]
  have hs := congrArg (· ^ 2) hy
  unfold discr
  linear_combination -hs

theorem positive_pell_iff {q y a h t ε x v : ℤ} (ha : 0 < a) (hh : 0 < h)
    (ht : 0 < t) (hε : ε = -1 ∨ ε = 1) (hq : q = a * h ^ 2)
    (hy : 2 * y = a * t * h) (hd : 0 < y ^ 2 + ε * q) :
    (0 < x ∧ 0 < v ∧ x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1) ↔
      ∃ n : ℕ, 0 < n ∧ (unit a t ε ^ n).trace = 2 * x ∧ (unit a t ε ^ n).im = h * v := by
  have hrel := discr_relation (ε := ε) hq hy
  have hΔ : 0 < discr a t ε := pos_of_mul_pos_right (by rw [hrel]; positivity) (sq_nonneg h)
  have hnorm (z : Order a t ε) (hx : z.trace = 2 * x) (hv : z.im = h * v) :
      z.norm = x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 := by
    have hs := trace_sq_sub_discr_mul_im_sq z
    rw [hx, hv] at hs
    linarith only [show 4 * z.norm = 4 * (x ^ 2 - (y ^ 2 + ε * q) * v ^ 2) by
      linear_combination -hs - v ^ 2 * hrel]
  constructor
  · rintro ⟨hx, hv, hp⟩
    have hpar : 2 ∣ 2 * x - a * t * (h * v) := by
      refine ⟨x - y * v, ?_⟩
      linear_combination v * hy
    obtain ⟨z, hX, hV⟩ := exists_trace_im hpar
    have hn := (hnorm z hX hV).trans hp
    have hz := toReal_gt_one_of_trace_im_pos hΔ hn
      (by rw [hX]; positivity) (by rw [hV]; positivity)
    obtain ⟨n, hn', rfl⟩ := eq_pow_of_toReal_gt_one ha ht hε hΔ hn hz
    exact ⟨n, hn', hX, hV⟩
  · rintro ⟨n, hn, hX, hV⟩
    have hnorm' : (unit a t ε ^ n).norm = 1 := by rw [map_pow, unit_norm hε, one_pow]
    have hpos : 1 < toReal hΔ.le (unit a t ε ^ n) := by
      rw [map_pow]
      exact one_lt_pow₀ (unit_gt_one ha ht hε hΔ) hn.ne'
    obtain ⟨hx, hv⟩ := trace_im_pos hnorm' hpos
    rw [hX] at hx
    rw [hV] at hv
    exact ⟨by omega, pos_of_mul_pos_right hv hh.le, (hnorm _ hX hV).symm.trans hnorm'⟩

theorem even_trace_of_dvd_im {y a h t ε : ℤ} {z : Order a t ε}
    (hy : 2 * y = a * t * h) (hv : h ∣ z.im) : 2 ∣ z.trace := by
  obtain ⟨v, hV⟩ := hv
  obtain ⟨k, hk⟩ := trace_parity z
  refine ⟨k + y * v, ?_⟩
  rw [hV] at hk
  linear_combination hk - v * hy
open Polynomial Polynomial.Chebyshev
open scoped Polynomial

/-- The integral polynomial giving the numerator in the `(d+1)`-st power. -/
noncomputable def numeratorPoly (a ε : ℤ) (d : ℕ) : ℤ[X] :=
  if a = 1 ∧ ε = -1 then S ℤ (d : ℤ)
  else X * (S ℤ (d : ℤ)).comp (C a * X ^ 2 + C (2 * ε))

theorem im_pow_recurrence {a t ε : ℤ} {z : Order a t ε} (hn : z.norm = 1) (n : ℕ) :
    (z ^ (n + 2)).im = z.trace * (z ^ (n + 1)).im - (z ^ n).im := by
  have heq : z ^ (n + 2) = z.trace • z ^ (n + 1) - z ^ n := by
    rw [pow_add, sq_eq_trace_smul_sub_norm, hn, map_one, mul_sub, mul_smul_comm, ← pow_succ,
      mul_one]
  rw [heq, im_sub, im_smul, smul_eq_mul]

theorem im_pow_eq_eval_S {a t ε : ℤ} {z : Order a t ε} (hn : z.norm = 1) (d : ℕ) :
    (z ^ (d + 1)).im = z.im * (S ℤ (d : ℤ)).eval z.trace := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    change (z ^ 2).im = z.im * (S ℤ 1).eval z.trace
    rw [pow_two, im_mul, S_one, trace_def, eval_X]
    ring
  | more d ih ih' =>
    change (z ^ (d + 1 + 2)).im = _
    rw [im_pow_recurrence hn, ih', ih, show (↑(d + 2) : ℤ) = (d : ℤ) + 2 by simp, S_add_two]
    simp only [eval_sub, eval_mul, eval_X, Nat.cast_succ]
    ring

theorem unit_im_pow (a t ε : ℤ) (hε : ε = -1 ∨ ε = 1) (d : ℕ) :
    (unit a t ε ^ (d + 1)).im = (numeratorPoly a ε d).eval t := by
  rw [im_pow_eq_eval_S (unit_norm hε), unit_im, unit_trace]
  by_cases h : a = 1 ∧ ε = -1 <;> simp [numeratorPoly, h, eval_comp]

theorem unit_im_pow_zero (a t ε : ℤ) : (unit a t ε ^ 0).im = 0 := by simp

theorem numeratorPoly_natDegree {a : ℤ} (ha : a ≠ 0) (ε : ℤ) (d : ℕ) :
    (numeratorPoly a ε d).natDegree = if a = 1 ∧ ε = -1 then d else 2 * d + 1 := by
  obtain ⟨hm, hdegree⟩ := HaiWalsh.monic_degree_S d
  have hn := natDegree_eq_of_degree_eq_some hdegree
  unfold numeratorPoly
  split_ifs
  · exact hn
  · let Q : ℤ[X] := C a * X ^ 2 + C (2 * ε)
    have hquad : (C a * X ^ 2).natDegree = 2 := natDegree_C_mul_X_pow 2 a ha
    have hQ : Q.natDegree = 2 := by
      change (C a * X ^ 2 + C (2 * ε)).natDegree = 2
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hquad]; decide), hquad]
    rw [show (C a * X ^ 2 + C (2 * ε) : ℤ[X]) = Q by rfl, mul_comm, natDegree_mul_X,
      natDegree_comp, hn, hQ, Nat.mul_comm d]
    intro hz
    rcases comp_eq_zero_iff.mp hz with hp | ⟨_, hc⟩
    · exact hm.ne_zero hp
    · have hzero := congrArg natDegree hc
      rw [hQ, natDegree_C] at hzero
      omega

theorem numeratorPoly_eval_rat (a ε : ℤ) (d : ℕ) (T : ℚ) :
    ((numeratorPoly a ε d).map (Int.castRingHom ℚ)).eval T =
      if a = 1 ∧ ε = -1 then (U ℚ (d : ℤ)).eval (T / 2)
      else T * (U ℚ (d : ℤ)).eval (((a : ℚ) * T ^ 2 + 2 * (ε : ℚ)) / 2) := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have he (v : ℚ) : (S ℚ (d : ℤ)).eval v = (U ℚ (d : ℤ)).eval (v / 2) := by
    rw [S_eq_U_comp_half_mul_X, eval_comp, eval_mul, eval_C, eval_X, invOf_eq_inv]
    congr 1
    ring
  by_cases h : a = 1 ∧ ε = -1
  · simp [numeratorPoly, h, map_S, he]
  · simp [numeratorPoly, h, map_comp, map_S, eval_comp, he]

theorem minus_one_index_excluded {q a h t ε : ℤ} (hq : 2 ≤ q)
    (hqh : q = a * h ^ 2) (hh : 0 < h) (hspecial : a = 1 ∧ ε = -1) :
    ¬ h ∣ (unit a t ε).im := by
  simp only [unit_im, hspecial]
  intro hdiv
  have habs : h ≤ 1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
  have hh1 : h = 1 := by omega
  rw [hqh, hspecial.1, hh1] at hq
  norm_num at hq

theorem positive_pell_polynomial_iff {q y a h t ε x v : ℤ} (ha : 0 < a) (hh : 0 < h)
    (ht : 0 < t) (hε : ε = -1 ∨ ε = 1) (hq : q = a * h ^ 2)
    (hy : 2 * y = a * t * h) (hd : 0 < y ^ 2 + ε * q) :
    (0 < x ∧ 0 < v ∧ x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1) ↔
      ∃ d : ℕ, (unit a t ε ^ (d + 1)).trace = 2 * x ∧
        (numeratorPoly a ε d).eval t = h * v := by
  rw [positive_pell_iff ha hh ht hε hq hy hd]
  constructor
  · rintro ⟨_ | d, hn, hX, hV⟩
    · omega
    · exact ⟨d, hX, (unit_im_pow a t ε hε d).symm.trans hV⟩
  · rintro ⟨d, hX, hV⟩
    exact ⟨d + 1, by omega, hX, (unit_im_pow a t ε hε d).trans hV⟩



theorem pell_exists_iff_dvd_numerator {q y a h t ε : ℤ} (ha : 0 < a) (hh : 0 < h)
    (ht : 0 < t) (hε : ε = -1 ∨ ε = 1) (hq : q = a * h ^ 2)
    (hy : 2 * y = a * t * h) (hd : 0 < y ^ 2 + ε * q) (d : ℕ) :
    h ∣ (numeratorPoly a ε d).eval t ↔
      ∃ x v : ℤ, 0 < x ∧ 0 < v ∧ x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1 ∧
        (unit a t ε ^ (d + 1)).trace = 2 * x ∧ (numeratorPoly a ε d).eval t = h * v := by
  constructor
  · rintro ⟨v, hV⟩
    have hdvd : h ∣ (unit a t ε ^ (d + 1)).im := by rw [unit_im_pow a t ε hε d]; exact ⟨v, hV⟩
    obtain ⟨x, hX⟩ := even_trace_of_dvd_im hy hdvd
    obtain ⟨hx, hv, hp⟩ := (positive_pell_polynomial_iff ha hh ht hε hq hy hd).mpr ⟨d, hX, hV⟩
    exact ⟨x, v, hx, hv, hp, hX, hV⟩
  · rintro ⟨x, v, _, _, _, _, hV⟩
    exact ⟨v, hV⟩

theorem unit_toReal {a t ε : ℤ} (ha : 0 < a) (hd : 0 ≤ discr a t ε) :
    toReal hd (unit a t ε) =
      if a = 1 ∧ ε = -1 then root a t ε else root a t ε ^ 2 / (a : ℝ) := by
  by_cases h : a = 1 ∧ ε = -1
  · simp [unit, h, toReal_mk]
  · have hh := root_relation hd
    rw [zsmul_eq_mul, zsmul_eq_mul, ← pow_two] at hh
    push_cast at hh
    simp [unit, h, toReal_mk]
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    apply (eq_div_iff ha').mpr
    linear_combination -hh

theorem discr_nonsquare {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t)
    (hε : ε = -1 ∨ ε = 1) (hd : 0 < discr a t ε) :
    ¬ IsSquare (discr a t ε) := by
  rintro ⟨s, hs⟩
  let X := (unit a t ε).trace
  let V := (unit a t ε).im
  let S := |s|
  have hS : 0 < S := by
    apply abs_pos.mpr
    intro hz
    simp [hz] at hs
    omega
  have hX : 0 < X := unit_trace_pos ha ht hε hd
  have hV : 0 < V := by dsimp [V]; rw [unit_im]; split_ifs <;> omega
  have hprod_pos : 0 < S * V := mul_pos hS hV
  have hnorm := trace_sq_sub_discr_mul_im_sq (unit a t ε)
  rw [unit_norm hε] at hnorm
  change X ^ 2 - discr a t ε * V ^ 2 = 4 * 1 at hnorm
  have hS2 : S ^ 2 = discr a t ε := by dsimp [S]; rw [sq_abs, hs, pow_two]
  rw [← hS2] at hnorm
  let L := X - S * V
  let R := X + S * V
  have hLR : L * R = 4 := by dsimp [L, R]; linear_combination hnorm
  have hR : 0 < R := by dsimp [R]; omega
  have hL : 0 < L := pos_of_mul_pos_left (hLR ▸ (by decide : (0 : ℤ) < 4)) hR.le
  have hdiff : R - L = 2 * (S * V) := by dsimp [R, L]; ring
  by_cases hL1 : L = 1
  · rw [hL1, one_mul] at hLR
    omega
  · have hL2 : 2 ≤ L := by omega
    have hR4 : 4 ≤ R := by omega
    nlinarith only [hLR, mul_le_mul hL2 hR4 (by decide : (0 : ℤ) ≤ 4) hL.le]

theorem sqrt_y_le_trace_half {q y a h t ε : ℤ} (ha : 0 < a) (hh : 0 < h)
    (hε : ε = -1 ∨ ε = 1) (hq : q = a * h ^ 2) (hy : 2 * y = a * t * h)
    (hql : 2 ≤ q) (hqy : q ≤ y) :
    Real.sqrt (y : ℝ) ≤ ((unit a t ε).trace : ℝ) / 2 := by
  have hy2 := hql.trans hqy
  have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast (show 0 ≤ y by omega)
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqyR : (q : ℝ) ≤ y := by exact_mod_cast hqy
  have hyR : 2 * (y : ℝ) = (a : ℝ) * (t : ℝ) * (h : ℝ) := by exact_mod_cast hy
  rw [unit_trace]
  split_ifs with hcase
  · have hh2 : h ^ 2 ≤ y := by simpa [hq, hcase.1] using hqy
    have hh2R : (h : ℝ) ^ 2 ≤ y := by exact_mod_cast hh2
    have hhS : (h : ℝ) ≤ Real.sqrt (y : ℝ) :=
      le_of_sq_le_sq (by rwa [Real.sq_sqrt hy0]) (Real.sqrt_nonneg _)
    have hta : (2 * (y : ℝ)) = (t : ℝ) * (h : ℝ) := by simpa [hcase.1] using hyR
    have hmul := mul_le_mul_of_nonneg_left hhS (Real.sqrt_nonneg (y : ℝ))
    rw [← pow_two, Real.sq_sqrt hy0] at hmul
    apply le_of_mul_le_mul_right _ hhR
    linarith only [hmul, hta]
  · have hqR' : (q : ℝ) = (a : ℝ) * (h : ℝ) ^ 2 := by exact_mod_cast hq
    have hrel : (q : ℝ) * ((a : ℝ) * (t : ℝ) ^ 2) = 4 * (y : ℝ) ^ 2 := by
      rw [hqR']
      linear_combination -(congrArg (· ^ 2) hyR)
    have hineq : 4 * (y : ℝ) ≤ (a : ℝ) * (t : ℝ) ^ 2 := by
      apply le_of_mul_le_mul_left _ hqR
      nlinarith only [hrel, mul_le_mul_of_nonneg_right hqyR (show 0 ≤ 4 * (y : ℝ) by positivity)]
    have hεR : (-1 : ℝ) ≤ ε := by exact_mod_cast (show -1 ≤ ε by omega)
    have hlarge : (y : ℝ) ≤ ((a * t ^ 2 + 2 * ε : ℤ) : ℝ) / 2 := by
      push_cast
      linarith only [hineq, hy1, hεR]
    exact (Real.sqrt_le_self_iff.mpr (Or.inr hy1)).trans hlarge

theorem im_pow_growth {a t ε : ℤ} (ha : 0 < a) (ht : 0 < t) (hε : ε = -1 ∨ ε = 1)
    (hd : 0 < discr a t ε) {b : ℝ} (hb : 0 ≤ b)
    (htrace : b ≤ ((unit a t ε).trace : ℝ) / 2) (d : ℕ) :
    b ^ d ≤ ((unit a t ε ^ (d + 1)).im : ℝ) := by
  let u := unit a t ε
  have hu := unit_gt_one ha ht hε hd
  have hun := unit_norm (a := a) (t := t) hε
  have huV : 1 ≤ u.im := by change 1 ≤ (unit a t ε).im; rw [unit_im]; split_ifs <;> omega
  induction d with
  | zero => simpa [u] using (show (1 : ℝ) ≤ u.im by exact_mod_cast huV)
  | succ d ih =>
    let w := u ^ (d + 1)
    have hw : w.norm = 1 := by rw [map_pow, hun, one_pow]
    have hwo : 1 < toReal hd.le w := by
      change 1 < toReal hd.le (u ^ (d + 1))
      rw [map_pow]
      exact one_lt_pow₀ hu (by omega)
    obtain ⟨hwX, hwV⟩ := trace_im_pos hw hwo
    have hstep : 2 * (w * u).im = w.trace * u.im + u.trace * w.im := by
      rw [im_mul, trace_def, trace_def]
      ring
    have hstepR : 2 * ((w * u).im : ℝ) = (w.trace : ℝ) * (u.im : ℝ) +
        (u.trace : ℝ) * (w.im : ℝ) := by exact_mod_cast hstep
    have hX : (0 : ℝ) ≤ w.trace := by exact_mod_cast hwX.le
    have hV : (0 : ℝ) ≤ w.im := by exact_mod_cast hwV.le
    have hUV : (0 : ℝ) ≤ u.im := by exact_mod_cast (show 0 ≤ u.im by omega)
    have hle1 := mul_le_mul_of_nonneg_right htrace hV
    have hle2 := mul_le_mul_of_nonneg_right ih hb
    change b ^ (d + 1) ≤ ((u ^ (d + 1 + 1)).im : ℝ)
    rw [pow_succ b, pow_succ u (d + 1)]
    change b ^ d * b ≤ ((w * u).im : ℝ)
    change b ^ d * b ≤ (w.im : ℝ) * b at hle2
    nlinarith only [hle1, hle2, hstepR, mul_nonneg hX hUV]

theorem pell_numerator_growth {q y a h t ε : ℤ} (ha : 0 < a) (hh : 0 < h)
    (ht : 0 < t) (hε : ε = -1 ∨ ε = 1) (hq : q = a * h ^ 2)
    (hy : 2 * y = a * t * h) (hql : 2 ≤ q) (hqy : q ≤ y) (hd : 0 < discr a t ε)
    (d : ℕ) : Real.sqrt (y : ℝ) ^ d ≤ (((numeratorPoly a ε d).eval t : ℤ) : ℝ) := by
  rw [← unit_im_pow a t ε hε d]
  exact im_pow_growth ha ht hε hd (Real.sqrt_nonneg _) (sqrt_y_le_trace_half ha hh hε hq hy hql hqy) d

theorem numerator_degree_le_of_log_le {q y a h t ε v : ℤ} {K : ℝ} (ha : 0 < a)
    (hh : 0 < h) (ht : 0 < t) (hε : ε = -1 ∨ ε = 1) (hq : q = a * h ^ 2)
    (hy : 2 * y = a * t * h) (hql : 2 ≤ q) (hqy : q ≤ y) (hd : 0 < discr a t ε)
    (hv : 0 < v) (d : ℕ) (heval : (numeratorPoly a ε d).eval t = h * v)
    (hlog : Real.log (v : ℝ) ≤ K * Real.log (y : ℝ)) :
    ((numeratorPoly a ε d).natDegree : ℝ) ≤ 4 * K + 3 := by
  have hy2 := hql.trans hqy
  have hyR : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hyR0 := zero_lt_one.trans hyR
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hh2 : h ^ 2 ≤ y := by
    have hhq : h ^ 2 ≤ q := by
      rw [hq]
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (sq_nonneg h)
    exact hhq.trans hqy
  have hhs : (h : ℝ) ≤ Real.sqrt (y : ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hyR0.le]
    exact_mod_cast hh2
  have hg := pell_numerator_growth ha hh ht hε hq hy hql hqy hd d
  rw [heval, Int.cast_mul] at hg
  have hl := Real.log_le_log (pow_pos (Real.sqrt_pos.mpr hyR0) d) hg
  rw [Real.log_pow, Real.log_sqrt hyR0.le, Real.log_mul hhR.ne' hvR.ne'] at hl
  have hhl := Real.log_le_log hhR hhs
  rw [Real.log_sqrt hyR0.le] at hhl
  have hdle : (d : ℝ) ≤ 2 * K + 1 := by
    apply le_of_mul_le_mul_right _ (Real.log_pos hyR)
    linarith only [hl, hhl, hlog]
  rw [numeratorPoly_natDegree ha.ne']
  split_ifs
  · have hd0 : (0 : ℝ) ≤ d := by positivity
    linarith only [hd0, hdle]
  · push_cast
    linarith only [hdle]

end HaiWalsh.NearSquarePell
