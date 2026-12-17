module

public import OML.PolylogDepth.OrdinaryHarmonic

/-!
# Alternating outer sign in Lemma (realcoords)

The first index can be one at the signed interval. The ratio of the
inner sum to the outer index tends to zero and has absolutely summable
successive differences. Summation by parts gives convergence in the
cutoff order of the paper.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Ordinary

open Filter Finset
open scoped Topology

variable {d : ℕ} {s : Fin d → ℕ} {z : Fin d → ℂ}

/-- H_j / j with j = n+1. -/
def dividedInner (s : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  partialSum s z n / (↑(n+1 : ℕ) : ℂ)

theorem inner_limit (hs : ∀ i, 0 < s i) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Tendsto (dividedInner s z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (harm_div_tendsto_zero d)
  intro n
  rw [dividedInner,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (partial_bound hs hz n) (by positivity)

theorem inner_increment (hs : ∀ i, 0 < s i) (hz : ∀ i, ‖z i‖ ≤ 1) (n : ℕ) :
    ‖partialSum s z (n+1) - partialSum s z n‖ ≤ harm n ^ (d-1) / ↑(n+1 : ℕ) := by
  cases d with
  | zero => simp [partial_nil]; positivity
  | succ d => exact increment_bound hs hz n

theorem inner_differences (hs : ∀ i, 0 < s i) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Summable fun n => ‖dividedInner s z n - dividedInner s z (n+1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((harm_div_summable (d-1)).add (harm_div_summable d))
  intro n
  have he : dividedInner s z (n+1) - dividedInner s z n =
      (partialSum s z (n+1) - partialSum s z n) / ↑(n+1+1 : ℕ) -
      partialSum s z n / ((↑(n+1 : ℕ) : ℂ) * ↑(n+1+1 : ℕ)) := by
    unfold dividedInner
    have h₁ : (↑(n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h₂ : (↑(n+1+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    push_cast
    ring
  have hpos : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
  have hle : (↑(n+1 : ℕ) : ℝ) ≤ ↑(n+1+1 : ℕ) := by exact_mod_cast Nat.le_succ _
  rw [norm_sub_rev,he]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_div,Complex.norm_natCast,sq,← div_div]
    exact div_le_div₀ (by have := harm_nonneg n; positivity) (inner_increment hs hz n) hpos hle
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,sq]
    exact div_le_div₀ (by have := harm_nonneg n; positivity) (partial_bound hs hz n)
      (by positivity) (mul_le_mul_of_nonneg_left hle hpos.le)

/-- Finite summation by parts, using the two consecutive opposite signs. -/
theorem alternating_sum (u : ℕ → ℂ) (N : ℕ) :
    2 * (∑ i ∈ range N, (-1 : ℂ)^(i+1) * u i) =
      -u 0 + (-1 : ℂ)^N * u N +
      ∑ i ∈ range N, (-1 : ℂ)^(i+1) * (u i - u (i+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem alternating_limit {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0))
    (hd : Summable fun n => ‖u n - u (n+1)‖) :
    ∃ z, Tendsto (fun N => ∑ i ∈ range N, (-1 : ℂ)^(i+1) * u i) atTop (𝓝 z) := by
  have hm : Tendsto (fun N => (-1 : ℂ)^N * u N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [norm_mul] using tendsto_zero_iff_norm_tendsto_zero.mp hu
  have hs : Summable (fun i => (-1 : ℂ)^(i+1) * (u i - u (i+1))) :=
    hd.of_norm_bounded fun i => by simp
  have ht := ((hm.const_add (-u 0)).add hs.hasSum.tendsto_sum_nat).div_const 2
  refine ⟨_,ht.congr' (.of_forall fun n => ?_)⟩
  rw [← alternating_sum,mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

theorem converges_alternating {s : Fin (d+1) → ℕ} {z : Fin (d+1) → ℂ}
    (hs : ∀ i, 0 < s i) (hz : ∀ i, ‖z i‖ ≤ 1) (hs₀ : s 0 = 1) (hz₀ : z 0 = -1) :
    Converges s z := by
  have hs' (i) : 0 < Fin.tail s i := hs i.succ
  have hz' (i) : ‖Fin.tail z i‖ ≤ 1 := hz i.succ
  obtain ⟨u,hu⟩ := alternating_limit (inner_limit hs' hz') (inner_differences hs' hz')
  refine ⟨u,hu.congr' (.of_forall fun n => ?_)⟩
  rw [partial_range,hs₀,hz₀]
  exact sum_congr rfl fun _ _ => by rw [pow_one,dividedInner,div_mul_eq_mul_div,mul_div_assoc]

end PolylogDepth.Ordinary
