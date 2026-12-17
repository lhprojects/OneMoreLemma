import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OML.EulerFibonacci.FixedParity
import OML.EulerFibonacci.MobiusPullback
import OML.EulerFibonacci.MovingLimits

/-! # The initial logarithmic expansion of the two-pole specialization -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology Polynomial MovingLetter

theorem tendsto_mul_abs_log_pow (n : ℕ) :
    Tendsto (fun z : ℝ => z * |Real.log z| ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (show (-1 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  rw [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

private theorem tendsto_log_shift_pow_sub (n : ℕ) :
    Tendsto (fun z : ℝ => (Real.log z - Real.log (1 + z)) ^ n - (Real.log z) ^ n)
      (𝓝[>] 0) (𝓝 0) := by
  have hbound := (tendsto_mul_abs_log_pow (n - 1)).const_mul ((n : ℝ) * 2 ^ (n - 1))
  apply squeeze_zero_norm' _ (by simpa using hbound)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1 : ℝ)] with z hz hlog
  have h₀ : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith [hz.1])
  have h₁ : Real.log (1 + z) ≤ z := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith [hz.1])
    linarith
  have h₂ : |Real.log z - Real.log (1 + z)| ≤ 2 * |Real.log z| := by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith [hz.2]
  have h₃ : |Real.log z| ≤ 2 * |Real.log z| := by linarith [abs_nonneg (Real.log z)]
  rw [Real.norm_eq_abs]
  calc
    _ ≤ (n : ℝ) * |Real.log z - Real.log (1 + z) - Real.log z| *
        max |Real.log z - Real.log (1 + z)| |Real.log z| ^ (n - 1) :=
      by
        have h := abs_pow_sub_pow_le (Real.log z - Real.log (1 + z)) (Real.log z) n
        rwa [mul_comm _ (n : ℝ)] at h
    _ ≤ (n : ℝ) * z * (2 * |Real.log z|) ^ (n - 1) := by
      have hh : |Real.log z - Real.log (1 + z) - Real.log z| ≤ z := by
        rw [show Real.log z - Real.log (1 + z) - Real.log z = -Real.log (1 + z) by ring,
          abs_neg, abs_of_nonneg h₀]
        exact h₁
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      · exact pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le h₂ h₃) _
      · positivity
      · exact mul_nonneg (Nat.cast_nonneg _) hz.1.le
    _ = _ := by rw [mul_pow]; ring

/-- Subtracting the small term log (1 + z) from the coordinate preserves the
polynomial expansion modulo a remainder tending to zero. -/
theorem tendsto_eval_log_shift_sub (p : ℝ[X]) :
    Tendsto (fun z : ℝ => p.eval (Real.log z - Real.log (1 + z)) - p.eval (Real.log z))
      (𝓝[>] 0) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    apply (by simpa only [add_zero] using h : Tendsto _ _ (𝓝 (0 : ℝ))).congr'
    exact .of_forall fun z => by simp only [eval_add]; ring
  | monomial n a =>
    have h := (tendsto_log_shift_pow_sub n).const_mul a
    apply (by simpa only [mul_zero] using h : Tendsto _ _ (𝓝 (0 : ℝ))).congr'
    exact .of_forall fun z => by simp only [eval_monomial]; ring

private theorem tendsto_mobius_upper :
    Tendsto (fun z : ℝ => 1 / (1 + z)) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : ContinuousAt (fun z : ℝ => 1 / (1 + z)) 0 :=
      continuousAt_const.div (continuous_const.add continuous_id).continuousAt (by norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z at hz
    exact (div_lt_iff₀ (show 0 < 1 + z by linarith)).mpr (by linarith)

/-- The upper expansion of the fixed word gives the same constant in
the lower logarithm after the squared-alphabet substitution. -/
theorem fixedInterior_mobius_logExpansion (w : List DeletionPoint) :
    ∃ p : ℝ[X], p.coeff 0 = fixedValue w ∧
      HasLogExpansion (𝓝[>] 0) Real.log (fun z => fixedInterior w (1 / (1 + z))) p := by
  obtain ⟨p, hp, he⟩ := fixedInterior_upper_expansion w
  refine ⟨p, hp, ?_⟩
  have h := he.comp tendsto_mobius_upper
  change Tendsto (fun z : ℝ => fixedInterior w (1 / (1 + z)) -
    p.eval (Real.log (1 - 1 / (1 + z)))) (𝓝[>] 0) (𝓝 0) at h
  have hsum := h.add (tendsto_eval_log_shift_sub p)
  apply (by simpa only [add_zero] using hsum :
    Tendsto (fun z : ℝ =>
      (fixedInterior w (1 / (1 + z)) - p.eval (Real.log (1 - 1 / (1 + z)))) +
        (p.eval (Real.log z - Real.log (1 + z)) - p.eval (Real.log z))) (𝓝[>] 0) (𝓝 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  rw [(squaredAlphabet_endpoint hz).2]
  ring

theorem fixedInterior_mobius_sum_logExpansion (l : List (ℤ × List DeletionPoint)) :
    ∃ p : ℝ[X], p.coeff 0 = (l.map fun x => (x.1 : ℝ) * fixedValue x.2).sum ∧
      HasLogExpansion (𝓝[>] 0) Real.log
        (fun z => (l.map fun x => (x.1 : ℝ) * fixedInterior x.2 (1 / (1 + z))).sum) p := by
  induction l with
  | nil => exact ⟨0, by simp, by simpa using HasLogExpansion.const (0 : ℝ)⟩
  | cons a l ih =>
    obtain ⟨p, hp, he⟩ := fixedInterior_mobius_logExpansion a.2
    obtain ⟨q, hq, hf⟩ := ih
    refine ⟨C (a.1 : ℝ) * p + q, ?_, ?_⟩
    · simp [coeff_add, hp, hq]
    · simpa only [List.map_cons, List.sum_cons] using (he.const_mul a.1).add hf

open scoped Pointwise

/-- With no minus-one letter in the squared alphabet, the paper's cutoff
limit has a lower logarithmic expansion whose constant belongs to twice
the Euler module. The last letter must be the moving negative pole. -/
theorem squaredMovingValue_without_negative_logExpansion {w : MovingWord}
    (hw : A ∉ w) (hadm : w.getLast? = some D) :
    ∃ p : ℝ[X],
      p.coeff 0 ∈ (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length ∧
      HasLogExpansion (𝓝[>] 0) Real.log (squaredMovingValue w) p := by
  let l := pullbackWords squaredPullbackLetters w
  let S := (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length
  obtain ⟨p, hcoeff, hp⟩ := fixedInterior_mobius_sum_logExpansion l
  refine ⟨p, ?_, ?_⟩
  · rw [hcoeff]
    change (l.map fun x => (x.1 : ℝ) * fixedValue x.2).sum ∈ S
    have hm (x : ℤ × List DeletionPoint) (hx : x ∈ l) :
        (x.1 : ℝ) * fixedValue x.2 ∈ S := by
      have hlast := squaredPullbackWords_last hadm hx
      have hlen := mem_pullbackWords_length hx
      have hxne : x.2 ≠ [] := by intro h; simp [h] at hlast
      have he := fixedValue_mem_twice_eulerModule hxne (squaredPullbackWords_letters hx)
      rw [hlen] at he
      have ht := Submodule.smul_mem _ (x.1 : OddDenominator) he
      change oddDenominatorToReal (x.1 : OddDenominator) * fixedValue x.2 ∈ S at ht
      rwa [map_intCast] at ht
    clear hcoeff hp
    clear_value l
    induction l with
    | nil => apply zero_mem
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_mem (hm x List.mem_cons_self) (ih fun y hy => hm y (List.mem_cons_of_mem _ hy))
  · apply hp.congr
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact (squaredMovingValue_without_negative w hw hadm hz.1 hz.2).symm

private theorem tendsto_mul_eval_log (p : ℝ[X]) :
    Tendsto (fun z : ℝ => z * p.eval (Real.log z)) (𝓝[>] 0) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, mul_add, add_zero] using hp.add hq
  | monomial n a =>
    apply squeeze_zero_norm' _ (by simpa using (tendsto_mul_abs_log_pow n).const_mul |a|)
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z at hz
    rw [Real.norm_eq_abs, eval_monomial, abs_mul, abs_mul, abs_pow, abs_of_nonneg hz.le]
    exact le_of_eq (by ring)

private theorem tendsto_mul_abs_of_logExpansion {F : ℝ → ℝ} {p : ℝ[X]}
    (h : HasLogExpansion (𝓝[>] 0) Real.log F p) :
    Tendsto (fun z : ℝ => z * |F z|) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (hid.mul h).add (tendsto_mul_eval_log p)
  have he' : Tendsto (fun z : ℝ => z * F z) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [mul_zero, add_zero] using he : Tendsto _ _ (𝓝 (0 : ℝ))).congr'
      (.of_forall fun z => by ring)
  apply (by simpa only [abs_zero] using he'.abs : Tendsto _ _ (𝓝 (0 : ℝ))).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  rw [abs_mul, abs_of_nonneg hz.le]

theorem tendsto_squaredMovingValue_zero_of_negative (w : MovingWord)
    (hw : squaredMovingAdmissible w) (hA : A ∈ w) :
    Tendsto (squaredMovingValue w) (𝓝[>] 0) (𝓝 0) := by
  have hn : w ≠ [] := List.ne_nil_of_mem hA
  obtain ⟨p, _, hp⟩ :=
    squaredMovingValue_without_negative_logExpansion (replaceFixedNegative_no_negative w)
      (replaceFixedNegative_last hw hn)
  have hlim := tendsto_mul_abs_of_logExpansion hp
  apply squeeze_zero_norm' _ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
  rw [Real.norm_eq_abs]
  have hk : z ^ w.count A ≤ z := by
    have hn : 1 ≤ w.count A := List.count_pos_iff.mpr hA
    simpa only [pow_one] using pow_le_pow_of_le_one hz.1.le hz.2.le hn
  exact (squaredMovingValue_abs_le_replacement w hw hz).trans
    (mul_le_mul_of_nonneg_right hk (abs_nonneg _))

theorem firstMovingValue_empty (z : ℝ) : firstMovingValue [] z = 1 := by
  unfold firstMovingValue
  exact (show Tendsto (fun h => firstMovingCutoff [] z h) (𝓝[>] 0) (𝓝 1) from tendsto_const_nhds).limUnder_eq

theorem squaredMovingValue_empty (z : ℝ) : squaredMovingValue [] z = 1 := by
  unfold squaredMovingValue
  exact (show Tendsto (fun h => squaredMovingCutoff [] z h) (𝓝[>] 0) (𝓝 1) from tendsto_const_nhds).limUnder_eq

/-- All first-alphabet admissible words have the required initial expansion. -/
theorem firstMovingValue_lower_expansion (w : MovingWord) (hw : firstMovingAdmissible w) :
    ∃ p : ℝ[X], HasLogExpansion (𝓝[>] 0) Real.log (firstMovingValue w) p ∧
      (w = [] → p.coeff 0 = 1) ∧
      (w ≠ [] → p.coeff 0 ∈
        (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length) := by
  by_cases hn : w = []
  · subst w
    refine ⟨C 1, (HasLogExpansion.const 1).congr (.of_forall fun z => (firstMovingValue_empty z).symm),
      by simp, by simp⟩
  by_cases hA : A ∈ w
  · have hlim := tendsto_firstMovingValue_zero_of_negative w hw hA
    exact ⟨0, by simpa [HasLogExpansion] using hlim, (fun he => (hn he).elim),
      fun _ => by simp⟩
  · obtain ⟨c, hc, he⟩ := firstMovingValue_without_negative_logExpansion hn hA hw
    exact ⟨C c, he, (fun ha => (hn ha).elim), fun _ => by simpa using hc⟩

/-- All squared-alphabet admissible words have the required initial expansion. -/
theorem squaredMovingValue_lower_expansion (w : MovingWord) (hw : squaredMovingAdmissible w) :
    ∃ p : ℝ[X], HasLogExpansion (𝓝[>] 0) Real.log (squaredMovingValue w) p ∧
      (w = [] → p.coeff 0 = 1) ∧
      (w ≠ [] → p.coeff 0 ∈
        (Ideal.span {(2 : OddDenominator)} : Ideal OddDenominator) • eulerModule w.length) := by
  by_cases hn : w = []
  · subst w
    refine ⟨C 1, (HasLogExpansion.const 1).congr (.of_forall fun z => (squaredMovingValue_empty z).symm),
      by simp, by simp⟩
  by_cases hA : A ∈ w
  · have hlim := tendsto_squaredMovingValue_zero_of_negative w hw hA
    exact ⟨0, by simpa [HasLogExpansion] using hlim, (fun he => (hn he).elim),
      fun _ => by simp⟩
  · have hmap : w.map replaceFixedNegative = w := by
      conv_rhs => rw [← List.map_id w]
      apply List.map_congr_left
      intro c hc
      cases c
      · rfl
      · exact (hA hc).elim
      · rfl
    have hl := replaceFixedNegative_last hw hn
    rw [hmap] at hl
    obtain ⟨p, hp, he⟩ := squaredMovingValue_without_negative_logExpansion hA hl
    exact ⟨p, he, (fun ha => (hn ha).elim), fun _ => hp⟩

end

end EulerFibonacci
