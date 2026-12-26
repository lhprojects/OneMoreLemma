import OML.HaiWalsh.RadicalThresholdConstruction
import OML.HaiWalsh.RadicalThresholdPellFamily
import OML.HaiWalsh.WeightedIndexExamples

/-! Assembly of the sharpness construction at a fixed Pell index. -/

open Polynomial Real UniqueFactorizationMonoid

namespace HaiWalsh

private theorem thresholdPolynomial_fundamental_coefficient {q T ε s : ℤ} {j : ℕ}
    (hq : 1 ≤ q) (hT : 2 ≤ T) (hε : ε = -1 ∨ ε = 1) :
    ∃ u : Pell.Solution₁ ((q * T) ^ 2 + ε * q), Pell.IsFundamental u ∧
      (u ^ (j + 1)).y = (thresholdPolynomial q ε s j).eval T + s := by
  by_cases hq1 : q = 1
  · subst q
    rcases hε with rfl | rfl
    · have hD : ((1 : ℤ) * T) ^ 2 + (-1) * 1 = T ^ 2 - 1 := by ring
      rw [hD]
      exact ⟨MinusCubic.unit T, MinusCubic.unit_isFundamental hT, by rw [thresholdPolynomial_eval_minus]; ring⟩
    · have hD : ((1 : ℤ) * T) ^ 2 + 1 * 1 = T ^ 2 + 1 := by ring
      rw [hD]
      exact ⟨fundamental T, fundamental_isFundamental (by omega), by rw [thresholdPolynomial_eval_plus]; ring⟩
  · refine ⟨thresholdPellUnit q T ε hε,
      thresholdPellUnit_fundamental_of_two_le (by omega) (by omega) hε, ?_⟩
    rw [thresholdPolynomial_eval_of_not_negative_unit hε (fun h => hq1 h.1)]
    ring

/-- At every prescribed positive degree, the manuscript's threshold is
attained by an unbounded family with fixed offset, sign, shift, and index. -/
theorem radical_threshold_sharpness {q ε s : ℤ} {m : ℕ}
    (hq : 1 ≤ q) (hε : ε = -1 ∨ ε = 1) (hm : 0 < m)
    (hd : 0 < integerPellIndexDegree q ε m) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ L : ℤ, ∃ y x w : ℤ, L < y ∧ 1 ≤ y ∧ 1 < x ∧ 2 ≤ w ∧
      x ^ 2 - (y ^ 2 + ε * q) * (w + s) ^ 2 = 1 ∧
      ((radical w.natAbs : ℕ) : ℝ) ≤
        B * (w : ℝ) ^ (1 - (pellIndexRootAllowance q ε s m : ℝ) / integerPellIndexDegree q ε m) ∧
      ∃ u : Pell.Solution₁ (y ^ 2 + ε * q), Pell.IsFundamental u ∧
        (u ^ m).x = x ∧ (u ^ m).y = |w + s| := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let f := thresholdPolynomial q ε s j
  let d := integerPellIndexDegree q ε (j + 1)
  let k := pellIndexRootAllowance q ε s (j + 1)
  have ⟨hdeg, hlead⟩ := thresholdPolynomial_degree_and_leadingCoeff (s := s) hq hd
  have hdeg' : f.natDegree = d := hdeg
  have hfd : 0 < f.natDegree := hdeg'.symm ▸ hd
  have hconstruction : ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℤ, ∃ T ≥ max 1 N, 2 ≤ f.eval T ∧
      ((radical (f.eval T).natAbs : ℕ) : ℝ) ≤ B * ((f.eval T : ℤ) : ℝ) ^ (1 - (k : ℝ) / d) := by
    rcases thresholdPolynomial_factor_case (s := s) hq hε hd with ⟨hk, hsep⟩ | ⟨hk, hdouble⟩
    · simpa only [k, hk, Nat.cast_one, hdeg'] using
        squarefree_radical_exponent_at_threshold hfd hlead hsep
    · simpa only [k, hk, Nat.cast_ofNat, hdeg'] using
        double_root_radical_exponent_at_threshold hfd hlead hdouble
  obtain ⟨B, hB, h⟩ := hconstruction
  refine ⟨B, hB, fun L => ?_⟩
  obtain ⟨T, hT, hw, hr⟩ := h (max 2 (L + 1))
  have hT2 : 2 ≤ T := (le_max_left ..).trans ((le_max_right ..).trans hT)
  have hTL : L < T := (lt_add_one L).trans_le ((le_max_right ..).trans ((le_max_right ..).trans hT))
  obtain ⟨u, hu, hcoef⟩ := thresholdPolynomial_fundamental_coefficient (s := s) (j := j) hq hT2 hε
  have hy : T ≤ q * T := le_mul_of_one_le_left (by omega) hq
  have hV : 0 < (u ^ (j + 1)).y := Pell.Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 j
  have hX := fundamental_power_x_gt_one hu (show 0 < j + 1 by omega)
  have hp := (u ^ (j + 1)).prop
  rw [hcoef] at hp
  refine ⟨q * T, (u ^ (j + 1)).x, f.eval T, hTL.trans_le hy, by omega, hX, hw, hp, hr,
    u, hu, rfl, ?_⟩
  rw [hcoef, abs_of_pos (hcoef ▸ hV)]

end HaiWalsh
