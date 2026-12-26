import OML.HaiWalsh.RadicalHeight
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Zsqrtd.ToReal

open Real UniqueFactorizationMonoid

namespace HaiWalsh

/-- A weighted power of exponent at least `j` satisfies the radical condition
with `B=b` and `θ=1/j`. -/
theorem weighted_power_radical_le_rpow {b z k j : ℕ}
    (hb : 1 ≤ b) (hz : 1 ≤ z) (hj : 0 < j) (hjk : j ≤ k) :
    ((radical (b * z ^ k) : ℕ) : ℝ) ≤
      (b : ℝ) * ((b * z ^ k : ℕ) : ℝ) ^ (1 / (j : ℝ)) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hbase : (z : ℝ) ^ j ≤ ((b * z ^ k : ℕ) : ℝ) := by
    push_cast
    exact (pow_le_pow_right₀ hzR hjk).trans (le_mul_of_one_le_left (by positivity) hbR)
  have hroot := rpow_le_rpow (show 0 ≤ (z : ℝ) ^ j by positivity) hbase
    (show 0 ≤ 1 / (j : ℝ) by positivity)
  have he : ((z : ℝ) ^ j) ^ (1 / (j : ℝ)) = z := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), mul_one_div_cancel hjR.ne', rpow_one]
  rw [he] at hroot
  have hr := weighted_power_radical_le (Nat.ne_of_gt hb) (Nat.ne_of_gt hz)
    (Nat.ne_of_gt (hj.trans_le hjk))
  exact (by exact_mod_cast hr : ((radical (b * z ^ k) : ℕ) : ℝ) ≤ (b : ℝ) * z).trans
    (mul_le_mul_of_nonneg_left hroot (by positivity))

/-- The retained low degrees when the squarefree part has full degree. -/
theorem squarefree_weighted_low_degree {d : ℕ} (h : 0 < d)
    (hsmall : (d : ℝ) - 1 ≤ (1 / 2 : ℝ) * d) : d = 1 ∨ d = 2 := by
  have hd : d ≤ 2 := by exact_mod_cast (show (d : ℝ) ≤ 2 by linarith)
  omega

theorem squarefree_weighted_low_degree_of_cube_bound {d : ℕ} (h : 0 < d)
    (hsmall : (d : ℝ) - 1 ≤ (1 / 3 : ℝ) * d) : d = 1 := by
  have hd : d < 2 := by exact_mod_cast (show (d : ℝ) < 2 by linarith)
  omega

/-- The retained even degrees when removal of a double root lowers the degree by one. -/
theorem repeated_root_weighted_low_degree {d : ℕ} (h : 0 < d) (he : Even d)
    (hsmall : (d : ℝ) - 2 ≤ (1 / 2 : ℝ) * d) : d = 2 ∨ d = 4 := by
  have hd : d ≤ 4 := by exact_mod_cast (show (d : ℝ) ≤ 4 by linarith)
  obtain ⟨j, hj⟩ := he
  omega

theorem repeated_root_weighted_low_degree_of_cube_bound {d : ℕ} (h : 0 < d) (he : Even d)
    (hsmall : (d : ℝ) - 2 ≤ (1 / 3 : ℝ) * d) : d = 2 := by
  have hd : d ≤ 3 := by exact_mod_cast (show (d : ℝ) ≤ 3 by linarith)
  obtain ⟨j, hj⟩ := he
  omega

/-- The nonzero square-factor case of the degree-two equation in Section 6. -/
theorem degree_two_square_factor_bound {t z c h s : ℤ}
    (ht : 0 < t) (hz : 0 < z) (hc : 0 < c)
    (he : t ^ 2 - (c * z) ^ 2 = 1 + h * s) (hne : 1 + h * s ≠ 0) :
    t + c * z ≤ (1 + h * s).natAbs := by
  have hp : (t - c * z) * (t + c * z) = 1 + h * s := by nlinarith only [he]
  have hv : 0 < t + c * z := by positivity
  have hd : (t + c * z).natAbs ∣ (1 + h * s).natAbs := by
    rw [← hp, Int.natAbs_mul]
    exact dvd_mul_left _ _
  have hb : ((t + c * z).natAbs : ℤ) ≤ (1 + h * s).natAbs := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
  rwa [Int.natAbs_of_nonneg hv.le] at hb

/-- After decomposing the weight as `b₀*c²`, the exceptional degree-four
equation gives exactly the auxiliary equation and divisibility in family (iv). -/
theorem degree_four_auxiliary_iff {b₀ c y z : ℤ}
    (hb : Squarefree b₀) (hy : 2 ≤ y) (hc : 0 < c) (hz : 0 < z) :
    b₀ * (c * z) ^ 2 = (2 * y) ^ 2 * (4 * y ^ 2 - 3) ↔
      ∃ u : ℤ, 0 < u ∧ c * z = 2 * y * u ∧ 4 * y ^ 2 - b₀ * u ^ 2 = 3 := by
  constructor
  · intro he
    have hd : 2 * y ∣ c * z := by
      have hh : (2 * y) ^ 2 ∣ b₀ * (c * z) ^ 2 := ⟨_, he⟩
      have ha : (2 * y).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
      have hb₀ : b₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.ne_zero
      have hz₀ : (c * z).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_pos hc hz).ne'
      have hd' := Int.natAbs_dvd_natAbs.mpr hh
      simp only [Int.natAbs_pow, Int.natAbs_mul b₀] at hd'
      have hval := (Nat.factorization_le_iff_dvd (pow_ne_zero _ ha)
        (mul_ne_zero hb₀ (pow_ne_zero _ hz₀))).mpr hd'
      apply Int.natAbs_dvd_natAbs.mp
      apply (Nat.factorization_le_iff_dvd ha hz₀).mp
      intro p
      have hp := hval p
      rw [Nat.factorization_mul hb₀ (pow_ne_zero _ hz₀)] at hp
      simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
      have hb' := (Nat.squarefree_iff_factorization_le_one hb₀).mp
        (Int.squarefree_natAbs.mpr hb) p
      omega
    obtain ⟨u, hu⟩ := hd
    have hu0 : 0 < u := by
      have hp : 0 < c * z := mul_pos hc hz
      rw [hu] at hp
      exact pos_of_mul_pos_right hp (by omega)
    refine ⟨u, hu0, hu, ?_⟩
    rw [hu] at he
    have hcanc : (2 * y) ^ 2 * (b₀ * u ^ 2) = (2 * y) ^ 2 * (4 * y ^ 2 - 3) := by
      linear_combination he
    have hh := mul_left_cancel₀ (pow_ne_zero 2 (show 2 * y ≠ 0 by omega)) hcanc
    linarith only [hh]
  · rintro ⟨u, _, hu, he⟩
    rw [hu]
    linear_combination -(2 * y) ^ 2 * he

theorem degree_four_squarefree_weight_ne_one {y u : ℤ}
    (hy : 2 ≤ y) (hu : 0 < u) (he : 4 * y ^ 2 - u ^ 2 = 3) : False := by
  have hp : (2 * y - u) * (2 * y + u) = 3 := by nlinarith only [he]
  have hdiv : (2 * y + u).natAbs ∣ 3 := by
    have hd : 2 * y + u ∣ (3 : ℤ) := ⟨2 * y - u, by rw [mul_comm]; exact hp.symm⟩
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  have hle : ((2 * y + u).natAbs : ℤ) ≤ 3 := by
    exact_mod_cast Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) hdiv
  rw [Int.natAbs_of_nonneg (by omega)] at hle
  omega

/-- A positive Pell solution has a positive integer index. The index is
bounded by the logarithm of twice its first coordinate. -/
theorem pell_index_log_bound {D x v : ℤ} (hD : 0 < D) (hx : 1 < x) (hv : 0 < v)
    (hp : x ^ 2 - D * v ^ 2 = 1) :
    ∃ (u : Pell.Solution₁ D) (m : ℕ), Pell.IsFundamental u ∧ 0 < m ∧
      (u ^ m).x = x ∧ (u ^ m).y = v ∧ (m : ℝ) * log 2 ≤ log (2 * (x : ℝ)) := by
  have hn := (Pell.exists_iff_not_isSquare hD).mp ⟨x, v, hp, hv.ne'⟩
  obtain ⟨u, hu⟩ := Pell.IsFundamental.exists_of_not_isSquare hD hn
  let a := Pell.Solution₁.mk x v hp
  obtain ⟨m, hm⟩ := hu.eq_pow_of_nonneg (a := a)
    (by simpa [a] using (show 0 < x by omega)) (by simpa [a] using hv.le)
  have hxm : (u ^ m).x = x := (congrArg Pell.Solution₁.x hm).symm
  have hvm : (u ^ m).y = v := (congrArg Pell.Solution₁.y hm).symm
  have hm0 : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hxm; omega
  let F := Zsqrtd.toReal hD.le
  have hFuel (b : Pell.Solution₁ D) :
      F (b : ℤ√D) = (b.x : ℝ) + (b.y : ℝ) * sqrt (D : ℝ) := by
    simp [F, Pell.Solution₁.x, Pell.Solution₁.y]
  have huR : (2 : ℝ) ≤ u.x := by exact_mod_cast (show 2 ≤ u.x from hu.1)
  have huvR : (0 : ℝ) ≤ u.y := by exact_mod_cast hu.2.1.le
  have hu2 : 2 ≤ F (u : ℤ√D) := by
    rw [hFuel]
    exact huR.trans (le_add_of_nonneg_right (by positivity))
  have hmR : F (u : ℤ√D) ^ m = (x : ℝ) + (v : ℝ) * sqrt (D : ℝ) := by
    rw [← map_pow]
    change F ((u ^ m : Pell.Solution₁ D) : ℤ√D) = _
    rw [hFuel, hxm, hvm]
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hpR : (x : ℝ) ^ 2 - (D : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hp
  have hvx : (v : ℝ) * sqrt (D : ℝ) ≤ x := by
    apply le_of_sq_le_sq _ hxR.le
    rw [mul_pow, sq_sqrt (by exact_mod_cast hD.le)]
    nlinarith only [hpR]
  have hle : (2 : ℝ) ^ m ≤ 2 * x := by
    calc
      _ ≤ F (u : ℤ√D) ^ m := pow_le_pow_left₀ (by norm_num) hu2 m
      _ ≤ _ := by rw [hmR]; linarith only [hvx]
  have hl := log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) m) hle
  rw [log_pow] at hl
  exact ⟨u, m, hu, hm0, hxm, hvm, hl⟩

/-- The weighted-power exponent is bounded by the height of the weighted power. -/
theorem weighted_exponent_log_bound {b z k : ℕ} (hb : 1 ≤ b) (hz : 2 ≤ z) :
    (k : ℝ) * log 2 ≤ log ((b * z ^ k : ℕ) : ℝ) := by
  have h : 2 ^ k ≤ b * z ^ k :=
    (Nat.pow_le_pow_left hz k).trans (le_mul_of_one_le_left (Nat.zero_le _) hb)
  have hl := log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) k)
    (show (2 : ℝ) ^ k ≤ ((b * z ^ k : ℕ) : ℝ) by exact_mod_cast h)
  rwa [log_pow] at hl

/-- The two coordinates in degree one follow from the coefficient identity
and the positive branch of the Pell equation. -/
theorem degree_one_pell_coordinates {q y x v ε : ℤ} (hq : 0 < q)
    (hx : 0 < x) (hD : 0 < y ^ 2 + ε * q)
    (hε : ε = -1 ∨ ε = 1) (hv : q * v = 2 * y)
    (hp : x ^ 2 - (y ^ 2 + ε * q) * v ^ 2 = 1) :
    q * x = 2 * y ^ 2 + ε * q := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have he : (q * x) ^ 2 = (2 * y ^ 2 + ε * q) ^ 2 := by
    linear_combination q ^ 2 * hp + (y ^ 2 + ε * q) * (q * v + 2 * y) * hv - q ^ 2 * hε2
  have hr : 0 < 2 * y ^ 2 + ε * q := by linarith only [hD, sq_nonneg y]
  exact le_antisymm (le_of_sq_le_sq he.le hr.le)
    (le_of_sq_le_sq he.ge (mul_pos hq hx).le)

/-- The first coordinate in the cubic-unit case of a negative square offset. -/
theorem degree_two_pell_coordinate {h t y x v : ℤ} (ht : 2 < t) (hx : 0 < x)
    (hy : 2 * y = h * t) (hv : h * v = t ^ 2 - 1)
    (hp : x ^ 2 - (y ^ 2 - h ^ 2) * v ^ 2 = 1) :
    2 * x = t ^ 3 - 3 * t := by
  have hD : 4 * (y ^ 2 - h ^ 2) = h ^ 2 * (t ^ 2 - 4) := by
    linear_combination (2 * y + h * t) * hy
  have he : (2 * x) ^ 2 = (t ^ 3 - 3 * t) ^ 2 := by
    linear_combination 4 * hp + v ^ 2 * hD + (t ^ 2 - 4) * (h * v + t ^ 2 - 1) * hv
  have ht2 : 4 < t ^ 2 := by
    nlinarith only [ht, mul_pos (show 0 < t - 2 by omega) (show 0 < t + 2 by omega)]
  have hr : 0 < t ^ 3 - 3 * t := by
    nlinarith only [mul_pos (show 0 < t ^ 2 - 3 by omega) (show 0 < t by omega)]
  have hl : 0 ≤ 2 * x := by positivity
  exact le_antisymm (le_of_sq_le_sq he.le hr.le) (le_of_sq_le_sq he.ge hl)

open Polynomial Polynomial.Chebyshev

/-- The fourth-degree exceptional coefficient and its positive first coordinate. -/
theorem degree_four_pell_coordinates {y x v : ℤ} (hy : 2 ≤ y) (hx : 0 < x)
    (hv : v = (U ℤ 4).eval y) (hp : x ^ 2 - (y ^ 2 - 1) * v ^ 2 = 1) :
    v = 4 * y ^ 2 * (4 * y ^ 2 - 3) + 1 ∧ x = 16 * y ^ 5 - 20 * y ^ 3 + 5 * y := by
  have hU : (U ℤ 4).eval y = 4 * y ^ 2 * (4 * y ^ 2 - 3) + 1 := by
    rw [show (4 : ℤ) = 2 + 2 by norm_num, U_add_two, show (2 : ℤ) + 1 = 1 + 2 by norm_num,
      U_add_two, show (1 : ℤ) + 1 = 2 by norm_num, U_two, U_one]
    simp
    ring
  have hv' := hv.trans hU
  refine ⟨hv', ?_⟩
  rw [hv'] at hp
  have he : x ^ 2 = (16 * y ^ 5 - 20 * y ^ 3 + 5 * y) ^ 2 := by linear_combination hp
  have hy2 : 4 ≤ y ^ 2 := by nlinarith only [hy, sq_nonneg (y - 2)]
  have hr : 0 < 16 * y ^ 5 - 20 * y ^ 3 + 5 * y := by
    have h := mul_pos (show 0 < y ^ 3 by positivity) (show 0 < 16 * y ^ 2 - 20 by linarith)
    nlinarith only [h, hy]
  exact le_antisymm (le_of_sq_le_sq he.le hr.le) (le_of_sq_le_sq he.ge hx.le)

end HaiWalsh
