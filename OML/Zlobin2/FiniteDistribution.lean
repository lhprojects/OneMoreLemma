import OML.Zlobin2.OuterCutoff
import OML.Zlobin2.FiniteRelations

namespace Zlobin2

open Filter

/-- Sum all choices of signs for a fixed composition at a common outer cutoff. -/
noncomputable def signedCutoffSum (N : ℕ) (ps : List ℕ) : ℝ :=
  ((signedChoices ps).map (outerCutoff N)).sum

private theorem signedChoices_sum_cons (f : List Block → ℝ) (p : ℕ) (ps : List ℕ) :
    ((signedChoices (p :: ps)).map f).sum =
      ((signedChoices ps).map fun v => f ((p, false) :: v) + f ((p, true) :: v)).sum := by
  rw [signedChoices]
  generalize signedChoices ps = us
  induction us with
  | nil => simp
  | cons u us ih => simp [ih, add_assoc]

private theorem signedCutoffSum_succ (N p : ℕ) (ps : List ℕ) :
    signedCutoffSum (N + 1) (p :: ps) = signedCutoffSum N (p :: ps) +
      (indexFactor (p, false) (N + 1) + indexFactor (p, true) (N + 1)) * signedCutoffSum N ps := by
  unfold signedCutoffSum
  rw [signedChoices_sum_cons, signedChoices_sum_cons]
  generalize signedChoices ps = us
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, outerCutoff_succ_cons N _ u, ih]
    ring

private theorem signedFactor_even (p k : ℕ) :
    indexFactor (p, false) (2 * (k + 1)) + indexFactor (p, true) (2 * (k + 1)) =
      (2 : ℝ)⁻¹ ^ p * indexFactor (p, false) (k + 1) := by
  have he : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simp only [indexFactor, signValue, Bool.false_eq_true, ite_false, ite_true, one_pow,
    he.neg_one_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_pow, pow_succ (2 : ℝ) p, inv_pow]
  field_simp [hk.ne']
  ring

private theorem signedFactor_odd (p n : ℕ) (hn : Odd n) :
    indexFactor (p, false) n + indexFactor (p, true) n = 0 := by
  simp [indexFactor, signValue, hn.neg_one_pow, neg_div]

/-- Finite distribution holds at every outer cutoff. Sign summation keeps the
positive even indices, so the positive-sign sum on the right has cutoff `N / 2`.
The sum of predecessor exponents is the weight minus the depth. -/
theorem signedCutoffSum_eq (N : ℕ) (ps : List ℕ) :
    signedCutoffSum N ps = (2 : ℝ)⁻¹ ^ ps.sum *
      outerCutoff (N / 2) (ps.map (·, false)) := by
  induction N generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [signedCutoffSum, signedChoices]
    | cons p ps => simp [signedCutoffSum, signedChoices_sum_cons]
  | succ N ih =>
    cases ps with
    | nil => simp [signedCutoffSum, signedChoices]
    | cons p ps =>
      rw [signedCutoffSum_succ, ih, ih]
      simp only [List.sum_cons, List.map_cons]
      by_cases h : Even (N + 1)
      · have hm := Nat.even_iff.mp h
        have he : N + 1 = 2 * (N / 2 + 1) := by omega
        have hd : (N + 1) / 2 = N / 2 + 1 := by omega
        rw [hd, outerCutoff_succ_cons]
        rw [he, signedFactor_even] at ⊢
        rw [pow_add]
        ring
      · have hm : (N + 1) % 2 ≠ 0 := fun he => h (Nat.even_iff.mpr he)
        have hd : (N + 1) / 2 = N / 2 := by omega
        rw [hd, signedFactor_odd _ _ (Nat.not_even_iff_odd.mp h), zero_mul, add_zero]

/-- The convergent finite distribution identity in all depths, with first
exponent at least two and evaluation defined by the common outer cutoff. -/
theorem outerCutoffValue_distribution (p : ℕ) (ps : List ℕ) (hp : 0 < p) :
    outerCutoffValue ((p :: ps).map (·, false)) =
      (2 : ℝ) ^ (p :: ps).sum * ((signedChoices (p :: ps)).map outerCutoffValue).sum := by
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.div_le_div_right h)
    intro b
    exact ⟨2 * b, by simp⟩
  have hpos : AdmissibleBlocks ((p :: ps).map (·, false)) := by
    simp [AdmissibleBlocks, hp.ne']
  have he := (tendsto_outerCutoffValue _ (.inr hpos)).comp hdiv
  have hl := tendsto_list_sum_atTop (signedChoices (p :: ps)) outerCutoff outerCutoffValue
    (fun u hu => tendsto_outerCutoffValue u (.inr (by
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [AdmissibleBlocks, hp.ne'])))
  change Tendsto (fun n => signedCutoffSum n (p :: ps)) atTop _ at hl
  simp_rw [signedCutoffSum_eq] at hl
  have hh := tendsto_nhds_unique hl (he.const_mul ((2 : ℝ)⁻¹ ^ (p :: ps).sum))
  rw [hh, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Zlobin2
