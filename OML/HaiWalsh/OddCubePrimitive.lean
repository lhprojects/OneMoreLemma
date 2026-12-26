import OML.HaiWalsh.TwoAdicLogLinearTerm
import OML.HaiWalsh.OddPlusPolynomial
import Mathlib.RingTheory.PowerSeries.Basic

/-! The leading term of the vanishing primitive on the even two-adic disk. -/

namespace HaiWalsh

local instance primeTwoCubePrimitive : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem two_pow_pred_gt {n : ℕ} (hn : 3 ≤ n) : n < 2^(n-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3+(k+1)-1 = (3+k-1)+1 by omega, pow_succ]
    omega

private theorem cube_primitive_denominator_norm_lower {n : ℕ} (hn : 3 ≤ n) :
    (1/2 : ℝ)^(n-2) ≤ ‖(n : ℚ_[2])‖ := by
  by_contra! h
  have H := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (p := 2)
    ((n : ℤ) : ℚ_[2]) (-(n : ℤ)+2)).mp
  have hcast : ((2 : ℕ) : ℝ)^(-(n : ℤ)+2) = (1/2 : ℝ)^(n-2) := by
    rw [show -(n : ℤ)+2 = -((n-2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    norm_num
  rw [hcast, Int.cast_natCast, show -(n : ℤ)+2-1 = -((n-1 : ℕ) : ℤ) by omega] at H
  have hd := (Padic.norm_int_le_pow_iff_dvd (p := 2) (n : ℤ) (n-1)).mp (H h)
  exact (two_pow_pred_gt hn).not_ge (Nat.le_of_dvd (by omega) (by exact_mod_cast hd))

private theorem cube_primitive_higher_term_bound (coeff : ℤ_[2]) {t : ℚ_[2]}
    (ht : ‖t‖ ≤ 1/2) {n : ℕ} (hn : 3 ≤ n) :
    ‖(coeff : ℚ_[2])*t^n/(n : ℚ_[2])‖ ≤ ‖t‖/2 := by
  have hp := pow_le_pow_left₀ (norm_nonneg t) ht (n-1)
  have hc : ‖(coeff : ℚ_[2])‖ ≤ 1 := coeff.2
  have hden := cube_primitive_denominator_norm_lower hn
  have hq : 0 < ‖(n : ℚ_[2])‖ := norm_pos_iff.mpr (by exact_mod_cast (show n ≠ 0 by omega))
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ hq]
  calc
    ‖(coeff : ℚ_[2])‖*‖t‖^n ≤ ‖t‖^n := mul_le_of_le_one_left (by positivity) hc
    _ ≤ ‖t‖*((1/2 : ℝ)^(n-1)) := by
      rw [show n = 1+(n-1) by omega, pow_add, pow_one]
      simpa only [show 1+(n-1)-1 = n-1 by omega] using
        mul_le_mul_of_nonneg_left hp (norm_nonneg t)
    _ = ‖t‖/2*((1/2 : ℝ)^(n-2)) := by
      have h := pow_succ (1/2 : ℝ) (n-2)
      rw [show n-2+1 = n-1 by omega] at h
      rw [h]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The primitive with unit constant coefficient and even linear coefficient
does not vanish away from the center of the even disk. The summation
hypothesis specifies the primitive of the given differential. -/
theorem odd_cube_primitive_zero_implies_center (c : ℕ → ℤ_[2]) {t tail : ℚ_[2]}
    (ht : ‖t‖ ≤ 1/2) (hc₀ : ‖(c 0 : ℚ_[2])‖ = 1)
    (hc₁ : ∃ v : ℤ_[2], (c 1 : ℚ_[2]) = 2*(v : ℚ_[2]))
    (hs : HasSum (fun n : ℕ => (c (n+1) : ℚ_[2])*t^(n+2)/((n+2 : ℕ) : ℚ_[2])) tail)
    (hzero : (c 0 : ℚ_[2])*t+tail = 0) : t = 0 := by
  let f (n : ℕ) := (c (n+1) : ℚ_[2])*t^(n+2)/((n+2 : ℕ) : ℚ_[2])
  have hterm (n : ℕ) : ‖f n‖ ≤ ‖t‖/2 := by
    cases n with
    | zero =>
      obtain ⟨u, hu⟩ := hc₁
      change ‖(c 1 : ℚ_[2])*t^2/2‖ ≤ _
      rw [hu, show 2*(u : ℚ_[2])*t^2/2 = (u : ℚ_[2])*t^2 by ring, norm_mul, norm_pow]
      have hU : ‖(u : ℚ_[2])‖ ≤ 1 := u.2
      have hu' := mul_le_of_le_one_left (pow_nonneg (norm_nonneg t) 2) hU
      nlinarith only [hu', mul_le_mul_of_nonneg_left ht (norm_nonneg t)]
    | succ n => exact cube_primitive_higher_term_bound _ ht (by omega)
  have H (S : Finset ℕ) : ‖∑ n ∈ S, f n‖ ≤ ‖t‖/2 := by
    induction S using Finset.induction_on with
    | empty => simp; positivity
    | insert n S hn ih =>
      rw [Finset.sum_insert hn]
      exact (Padic.nonarchimedean _ _).trans (max_le (hterm _) ih)
  have htail : ‖tail‖ ≤ ‖t‖/2 :=
    (isClosed_le continuous_norm continuous_const).mem_of_tendsto hs (Filter.Eventually.of_forall H)
  have htnorm : ‖t‖ ≤ ‖t‖/2 := by
    have h : tail = -((c 0 : ℚ_[2])*t) := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hzero)
    rw [h, norm_neg, norm_mul, hc₀, one_mul] at htail
    exact htail
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))

/-- The reduction of the normalized cofactor vector forces the constant
and linear coefficients of the annihilating differential on the disk. -/
theorem odd_cube_differential_coefficients {R : Type*} [CommRing R]
    (u : PowerSeries R) (hu : PowerSeries.constantCoeff u = 1)
    {a₀ a₁ a₂ a₃ : R} (h₀ : (2 : R) ∣ a₀) (h₁ : (2 : R) ∣ a₁-1)
    (h₂ : (2 : R) ∣ a₂) :
    let b := PowerSeries.C a₀*u+PowerSeries.C a₁*(u*u)+
      PowerSeries.C a₂*(PowerSeries.X*(u*u))+PowerSeries.C a₃*(PowerSeries.X^2*(u*u))
    (2 : R) ∣ PowerSeries.constantCoeff b-1 ∧ (2 : R) ∣ PowerSeries.coeff 1 b := by
  intro b
  have hC : PowerSeries.constantCoeff b = a₀+a₁ := by
    simp [b, hu, map_add, map_mul, map_pow]
  have hXu : PowerSeries.coeff 1 (PowerSeries.X*(u*u)) = 1 := by
    simp [hu]
  have hX₂ : PowerSeries.coeff 1 (PowerSeries.X^2*(u*u)) = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ⟨i,j⟩ hmem
    have H := Finset.mem_antidiagonal.mp hmem
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
  have hb : PowerSeries.coeff 1 b =
      a₀*PowerSeries.coeff 1 u+a₁*(2*PowerSeries.coeff 1 u)+a₂ := by
    simp only [b, map_add, PowerSeries.coeff_C_mul, hXu, hX₂, mul_one, mul_zero, add_zero]
    rw [PowerSeries.coeff_one_mul, hu, mul_one, ← two_mul]
  rw [hC, hb, add_sub_assoc]
  refine ⟨dvd_add h₀ h₁, ?_⟩
  apply dvd_add (dvd_add (dvd_mul_of_dvd_left h₀ _) ?_) h₂
  exact ⟨a₁*PowerSeries.coeff 1 u, by ring⟩

/-- The remaining integral comparison at the index-three disk. Its
coefficients represent the annihilating differential on the given disk. -/
def OddCubeThreeIntegralData : Prop :=
  ∃ c : ℕ → ℤ_[2], ‖(c 0 : ℚ_[2])‖ = 1 ∧
    (∃ v : ℤ_[2], (c 1 : ℚ_[2]) = 2*(v : ℚ_[2])) ∧
    ∀ {t w : ℚ}, (∃ a : ℤ_[2], (t : ℚ_[2]) = 2*(a : ℚ_[2])) →
      (shiftedPellCurve 3).eval₂ (Int.castRingHom ℚ) t = w^3 →
      ∃ tail : ℚ_[2], HasSum (fun n : ℕ =>
        (c (n+1) : ℚ_[2])*(t : ℚ_[2])^(n+2)/((n+2 : ℕ) : ℚ_[2])) tail ∧
        (c 0 : ℚ_[2])*(t : ℚ_[2])+tail = 0

/-- The rational point conclusion from the integral comparison in the
index-three disk, using the checked leading-term dominance. -/
theorem odd_cube_three_disk_of_integral_data (H : OddCubeThreeIntegralData) {t w : ℚ}
    (ht : ∃ a : ℤ_[2], (t : ℚ_[2]) = 2*(a : ℚ_[2]))
    (he : (shiftedPellCurve 3).eval₂ (Int.castRingHom ℚ) t = w^3) :
    t = 0 ∧ w = 1 := by
  obtain ⟨c, hc₀, hc₁, hdata⟩ := H
  obtain ⟨tail, hsum, hzero⟩ := hdata ht he
  have hn : ‖(t : ℚ_[2])‖ ≤ 1/2 := by
    obtain ⟨a, ha⟩ := ht
    have H₂ : ‖(2 : ℚ_[2])‖ = 1/2 := by simpa using Padic.norm_p_pow (p := 2) 1
    rw [ha, norm_mul, H₂]
    exact mul_le_of_le_one_right (by norm_num) a.2
  have ht0 : t = 0 := by
    exact_mod_cast (odd_cube_primitive_zero_implies_center c hn hc₀ hc₁ hsum hzero)
  subst t
  refine ⟨rfl, (Odd.pow_injective (by decide : Odd (3 : ℕ))) ?_⟩
  change w^3 = (1 : ℚ)^3
  rw [← he]
  norm_num [shiftedPellCurve_binomial_expansion (by decide : 0 < (3 : ℕ)),
    Finset.sum_range_succ]

end HaiWalsh
