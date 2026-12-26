import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-! The local domination estimate for the appendix's integration tests at three. -/

open Filter
open scoped BigOperators Topology

namespace HaiWalsh

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem three_pow_gt_succ (n : ℕ) (hn : 0 < n) : n + 1 < 3 ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ 3 (j + 1)]
    omega

private theorem norm_three_adic_denominator (j : ℕ) :
    (3 : ℝ) ^ (-(j : ℤ)) ≤ ‖((j + 2 : ℕ) : ℚ_[3])‖ := by
  by_contra! h
  have hl := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one ((j + 2 : ℕ) : ℚ_[3])
    (-(j : ℤ))).mp h
  rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring] at hl
  have hd := (Padic.norm_int_le_pow_iff_dvd (p := 3) (j + 2 : ℤ) (j + 1)).mp (by
    push_cast at hl ⊢
    simpa using hl)
  have hd' : 3 ^ (j + 1) ∣ j + 2 := by exact_mod_cast hd
  exact (not_le_of_gt (three_pow_gt_succ (j + 1) (by omega)))
    (Nat.le_of_dvd (by omega) hd')

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[3] K]

/-- Every higher term in the integrated power series is smaller by at
least a factor of three than a unit linear term on the residue disk. -/
theorem chabauty_higher_term_norm (t c : K) (ht : ‖t‖ ≤ 1 / 3) (hc : ‖c‖ ≤ 1) (j : ℕ) :
    ‖c * t ^ (j + 2) / ((j + 2 : ℕ) : K)‖ ≤ ‖t‖ / 3 := by
  have hn : (3 : ℝ) ^ (-(j : ℤ)) ≤ ‖((j + 2 : ℕ) : K)‖ := by
    rw [← map_natCast (algebraMap ℚ_[3] K), norm_algebraMap']
    exact norm_three_adic_denominator j
  have hn0 := (zpow_pos (by norm_num : (0 : ℝ) < 3) (-(j : ℤ))).trans_le hn
  rw [norm_div, norm_mul, norm_pow]
  apply (div_le_iff₀ hn0).mpr
  calc
    _ ≤ ‖t‖ ^ (j + 2) := mul_le_of_le_one_left (by positivity) hc
    _ = ‖t‖ * ‖t‖ ^ (j + 1) := by rw [pow_succ, mul_comm]
    _ ≤ ‖t‖ * (1 / 3 : ℝ) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht _) (norm_nonneg _)
    _ = ‖t‖ / 3 * (3 : ℝ) ^ (-(j : ℤ)) := by
      rw [zpow_neg, zpow_natCast, pow_succ, div_pow]
      simp [div_eq_mul_inv, mul_comm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- The local integral of a differential with unit constant coefficient
cannot vanish at a nonzero parameter in the disk. `HasSum` represents
the convergent higher part of the expansion. -/
theorem chabauty_local_integral_ne_zero [IsUltrametricDist K] {t c₀ rest : K}
    (ht₀ : t ≠ 0) (ht : ‖t‖ ≤ 1 / 3) (hc₀ : ‖c₀‖ = 1)
    (c : ℕ → K) (hc : ∀ j, ‖c j‖ ≤ 1)
    (hs : HasSum (fun j => c j * t ^ (j + 2) / ((j + 2 : ℕ) : K)) rest) :
    c₀ * t + rest ≠ 0 := by
  let F := fun j : ℕ => c j * t ^ (j + 2) / ((j + 2 : ℕ) : K)
  have hsum (S : Finset ℕ) : ‖∑ j ∈ S, F j‖ ≤ ‖t‖ / 3 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, norm_zero]; positivity
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (chabauty_higher_term_norm t (c j) ht (hc j) j) ih)
  have hrest : ‖rest‖ ≤ ‖t‖ / 3 :=
    le_of_tendsto hs.norm (Eventually.of_forall hsum)
  have hlead : ‖c₀ * t‖ = ‖t‖ := by rw [norm_mul, hc₀, one_mul]
  intro he
  have he' : c₀ * t = -rest := eq_neg_of_add_eq_zero_left he
  have hnorm : ‖t‖ = ‖rest‖ := by rw [← hlead, he', norm_neg]
  have htpos := norm_pos_iff.mpr ht₀
  linarith

end HaiWalsh
