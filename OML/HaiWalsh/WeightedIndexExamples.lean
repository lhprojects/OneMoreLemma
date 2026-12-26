import OML.HaiWalsh.WeightedIndexHeight
import Mathlib.Data.ZMod.Basic

/-! The four unbounded families in the weighted-power corollary. -/

namespace HaiWalsh

/-- Arbitrarily large parameters with unit offset, fixed sign and shift,
fixed weight, and a prescribed fundamental Pell index. -/
def UnboundedWeightedSquareFamily (ε s : ℤ) (b m : ℕ) : Prop :=
  ∀ L : ℤ, ∃ y z : ℤ, L < y ∧ 2 ≤ y ∧ 2 ≤ z ∧
    ∃ u : Pell.Solution₁ (y ^ 2 + ε), Pell.IsFundamental u ∧
      1 < (u ^ m).x ∧ (u ^ m).y = (b : ℤ) * z ^ 2 + s

theorem fundamental_power_x_gt_one {D : ℤ} {u : Pell.Solution₁ D}
    (hu : Pell.IsFundamental u) {m : ℕ} (hm : 0 < m) : 1 < (u ^ m).x := by
  have hx := Pell.Solution₁.x_pow_pos hu.x_pos m
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hv := Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 j
  have hD := hu.d_pos
  have hp := (u ^ j.succ).prop
  change 0 < (u ^ j.succ).x at hx
  by_contra! h
  have he : (u ^ j.succ).x = 1 := by omega
  rw [he] at hp
  have hn := mul_pos hD (sq_pos_of_pos hv)
  linarith

private theorem large_odd_shift_parameter (L : ℤ) :
    ∃ y z : ℤ, L < y ∧ 2 ≤ y ∧ 2 ≤ z ∧ z ^ 2 + 1 = 2 * y := by
  let t := max (L + 1) 1
  have ht : 1 ≤ t := le_max_right ..
  have htL : L < t := (lt_add_one L).trans_le (le_max_left ..)
  refine ⟨2 * t ^ 2 + 2 * t + 1, 2 * t + 1, ?_, ?_, by omega, by ring⟩
  · nlinarith only [htL, ht, sq_nonneg t]
  · nlinarith only [ht, sq_nonneg t]

theorem weighted_square_index_one_unbounded : UnboundedWeightedSquareFamily 1 1 1 1 := by
  intro L
  obtain ⟨y, z, hL, hy, hz, he⟩ := large_odd_shift_parameter L
  have hu := fundamental_isFundamental (by omega : 0 < y)
  refine ⟨y, z, hL, hy, hz, fundamental y, hu, fundamental_power_x_gt_one hu (by decide), ?_⟩
  rw [(fundamental_pow y 1).2, V_one]
  simpa using he.symm

theorem weighted_square_index_two_unbounded : UnboundedWeightedSquareFamily (-1) 1 1 2 := by
  intro L
  obtain ⟨y, z, hL, hy, hz, he⟩ := large_odd_shift_parameter L
  have hu := MinusCubic.unit_isFundamental hy
  refine ⟨y, z, hL, hy, hz, MinusCubic.unit y, hu, fundamental_power_x_gt_one hu (by decide), ?_⟩
  change (MinusCubic.unit y ^ (1 + 1)).y = 1 * z ^ 2 + 1
  rw [MinusCubic.pow_coeff]
  change (Polynomial.Chebyshev.U ℤ 1).eval y = _
  rw [Polynomial.Chebyshev.U_one]
  simpa using he.symm

theorem weighted_square_index_three_unbounded : UnboundedWeightedSquareFamily (-1) (-1) 1 3 := by
  intro L
  let y := max (L + 1) 2
  have hy : 2 ≤ y := le_max_right ..
  have hu := MinusCubic.unit_isFundamental hy
  refine ⟨y, 2 * y, (lt_add_one L).trans_le (le_max_left ..), hy, by omega,
    MinusCubic.unit y, hu, fundamental_power_x_gt_one hu (by decide), ?_⟩
  change (MinusCubic.unit y ^ (2 + 1)).y = 1 * (2 * y) ^ 2 + (-1)
  rw [MinusCubic.pow_coeff]
  change (Polynomial.Chebyshev.U ℤ 2).eval y = _
  rw [MinusCubic.coefficient_two]
  ring

/-- The two coefficients of `(4+√13)(649+180√13)^j`. -/
private def fifthIndexCoefficients : ℕ → ℤ × ℤ
  | 0 => (4, 1)
  | j + 1 =>
    let c := fifthIndexCoefficients j
    (649 * c.1 + 2340 * c.2, 180 * c.1 + 649 * c.2)

private theorem fifth_coefficients_norm (j : ℕ) :
    (fifthIndexCoefficients j).1 ^ 2 - 13 * (fifthIndexCoefficients j).2 ^ 2 = 3 := by
  induction j with
  | zero => norm_num [fifthIndexCoefficients]
  | succ j ih =>
    simp only [fifthIndexCoefficients]
    linear_combination ih

private theorem fifth_coefficients_growth (j : ℕ) :
    (j : ℤ) + 4 ≤ (fifthIndexCoefficients j).1 ∧ 1 ≤ (fifthIndexCoefficients j).2 := by
  induction j with
  | zero => norm_num [fifthIndexCoefficients]
  | succ j ih =>
    simp only [fifthIndexCoefficients, Nat.cast_succ]
    have hj : (0 : ℤ) ≤ j := by positivity
    constructor <;> linarith only [ih.1, ih.2, hj]

private theorem fifth_first_coefficient_mod_four (j : ℕ) :
    ((fifthIndexCoefficients j).1 : ZMod 4) = 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [fifthIndexCoefficients, Int.cast_add, Int.cast_mul, ih, mul_zero, zero_add]
    rw [show ((2340 : ℤ) : ZMod 4) = 0 by decide, zero_mul]

private theorem fifth_coefficients_mod_thirteen (j : ℕ) :
    ((fifthIndexCoefficients j).1 : ZMod 13) = 4 * (-1) ^ j ∧
    ((fifthIndexCoefficients j).2 : ZMod 13) = (-1) ^ j * (1 + 8 * (j : ZMod 13)) := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [fifthIndexCoefficients, Int.cast_add, Int.cast_mul, Nat.cast_succ, ih.1, ih.2]
    rw [show ((649 : ℤ) : ZMod 13) = -1 by decide,
      show ((2340 : ℤ) : ZMod 13) = 0 by decide,
      show ((180 : ℤ) : ZMod 13) = -2 by decide]
    constructor <;> rw [pow_succ] <;> ring

theorem weighted_square_index_five_unbounded : UnboundedWeightedSquareFamily (-1) 1 (13 ^ 3) 5 := by
  intro L
  let n := L.natAbs
  let j := 13 * n + 8
  let R := (fifthIndexCoefficients j).1
  let U := (fifthIndexCoefficients j).2
  have hnorm : R ^ 2 - 13 * U ^ 2 = 3 := fifth_coefficients_norm j
  have ⟨hR, hU⟩ := fifth_coefficients_growth j
  change (j : ℤ) + 4 ≤ R at hR
  change 1 ≤ U at hU
  have hRdvd : (4 : ℤ) ∣ R :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd R 4).mp (fifth_first_coefficient_mod_four j)
  have hJ : (j : ZMod 13) = 8 := by
    dsimp [j]
    push_cast
    rw [show (13 : ZMod 13) = 0 by decide, zero_mul, zero_add]
  have hUdvd : (13 : ℤ) ∣ U := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd U 13).mp
    change ((fifthIndexCoefficients j).2 : ZMod 13) = 0
    rw [(fifth_coefficients_mod_thirteen j).2, hJ,
      show (1 + 8 * 8 : ZMod 13) = 0 by decide, mul_zero]
  obtain ⟨a, ha⟩ := hRdvd
  obtain ⟨b, hb⟩ := hUdvd
  let y := 2 * a
  let z := R * b
  have hRy : R = 2 * y := by dsimp [y]; linarith only [ha]
  have hnL : L ≤ (n : ℤ) := by
    dsimp [n]
    rw [Int.natCast_natAbs]
    exact le_abs_self L
  have hJ' : (j : ℤ) = 13 * (n : ℤ) + 8 := by simp [j]
  have hy : 2 ≤ y := by omega
  have hyL : L < y := by omega
  have hb₁ : 1 ≤ b := by omega
  have hz : 2 ≤ z := by
    dsimp [z]
    exact (by omega : 2 ≤ R).trans (le_mul_of_one_le_right (by omega) hb₁)
  have hcoef : (13 : ℤ) ^ 3 * z ^ 2 + 1 = 4 * y ^ 2 * (4 * y ^ 2 - 3) + 1 := by
    have hv : 13 * (R * U) ^ 2 = R ^ 2 * (R ^ 2 - 3) := by
      linear_combination -R ^ 2 * hnorm
    rw [hb, hRy] at hv
    dsimp [z]
    rw [hRy]
    linear_combination hv
  have hu := MinusCubic.unit_isFundamental hy
  have hx := fundamental_power_x_gt_one hu (show 0 < (5 : ℕ) by decide)
  let a := MinusCubic.unit y ^ 5
  have hxa : 0 < a.x := zero_lt_one.trans hx
  have hcoeff := (degree_four_pell_coordinates hy hxa
    (MinusCubic.pow_coeff y 4) a.prop).1
  refine ⟨y, z, hyL, hy, hz, MinusCubic.unit y, hu, hx, ?_⟩
  change a.y = ((13 ^ 3 : ℕ) : ℤ) * z ^ 2 + 1
  rw [hcoeff]
  exact_mod_cast hcoef.symm

theorem weighted_square_sharpness :
    ∀ m ∈ ({1, 2, 3, 5} : Set ℕ),
      ∃ (ε s : ℤ) (b : ℕ), (ε = -1 ∨ ε = 1) ∧ 1 ≤ b ∧
        (∀ p : ℕ, p.Prime → p ∣ b → p ^ 2 ∣ b) ∧
        UnboundedWeightedSquareFamily ε s b m := by
  have hone (p : ℕ) (hp : p.Prime) (hd : p ∣ 1) : p ^ 2 ∣ 1 :=
    (hp.ne_one (Nat.dvd_one.mp hd)).elim
  intro m hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨1, 1, 1, Or.inr rfl, le_rfl, hone, weighted_square_index_one_unbounded⟩
  · exact ⟨-1, 1, 1, Or.inl rfl, le_rfl, hone, weighted_square_index_two_unbounded⟩
  · exact ⟨-1, -1, 1, Or.inl rfl, le_rfl, hone, weighted_square_index_three_unbounded⟩
  · refine ⟨-1, 1, 13 ^ 3, Or.inl rfl, by decide, ?_, weighted_square_index_five_unbounded⟩
    intro p hp hd
    have hp13 : p ∣ 13 := hp.dvd_of_dvd_pow hd
    have he := ((by decide : Nat.Prime 13).dvd_iff_eq hp.ne_one).mp hp13
    subst p
    decide

end HaiWalsh
