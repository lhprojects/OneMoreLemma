module

public import OML.ZetaBeta.Values
import OML.ZetaBeta.Specialization
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Real partial sums of the even beta values and Catalan's constant -/

public section

open Filter Topology

namespace ZetaBeta

/-- Every positive even beta value is the sum of its real Dirichlet series. -/
theorem beta_hasSum_real (j : ℕ) :
    HasSum (fun k : ℕ => (-1 : ℝ)^k / (2*k + 1)^(2*j + 2)) (beta (2*j + 2)) := by
  apply Complex.hasSum_ofReal.mp
  rw [← beta_val j]
  push_cast
  exact beta_hasSum j

/-- The first N terms in their natural order converge to the same value. -/
theorem beta_partial_sums_tendsto (j : ℕ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, (-1 : ℝ)^k / (2*k + 1)^(2*j + 2))
      atTop (𝓝 (beta (2*j + 2))) :=
  (beta_hasSum_real j).tendsto_sum_nat

theorem catalan_of_independent (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) family) :
    Transcendental ℚ (beta 2) := by
  have ht : Transcendental (algebraicClosure ℚ ℂ) (beta 2 : ℂ) :=
    h.transcendental (.inl (.inr 0))
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  exact ht.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

/-- Characterize Catalan's constant solely by the limit of finite sums. -/
theorem catalan_transcendental_of_tendsto
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) family) {G : ℝ}
    (hG : Tendsto (fun N => ∑ k ∈ Finset.range N, (-1 : ℝ)^k / (2*k + 1)^2)
      atTop (𝓝 G)) : Transcendental ℚ G := by
  have he : G = beta 2 := tendsto_nhds_unique hG (beta_partial_sums_tendsto 0)
  rw [he]
  exact catalan_of_independent h

end ZetaBeta
