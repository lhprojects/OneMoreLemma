import OML.HaiWalsh.SpectralOrderMasses

/-! The exact pairing table and its numerical contributions to Appendix C. -/

namespace HaiWalsh

open Real

/-- One interval in the paired-slot schedule. The multiplier is recorded as
a quotient so the component congruence can be checked after clearing denominators. -/
structure SpectralSlotPair where
  prime : ℕ
  lower : ℚ
  upper : ℚ
  numerator : ℕ
  denominator : ℕ
  embedding : ℕ

namespace SpectralSlotPair

def multiplier (row : SpectralSlotPair) : ℚ := row.numerator/row.denominator

def componentModulus (row : SpectralSlotPair) : ℕ :=
  if row.prime = 3 then 5 else if row.prime = 5 then 3 else 15

def relativeRamification (row : SpectralSlotPair) : ℕ :=
  if row.prime = 3 then 2 else if row.prime = 5 then 4 else 1

def reciprocalSaving (row : SpectralSlotPair) : ℚ :=
  min 1 row.multiplier⁻¹ * (row.lower⁻¹-row.upper⁻¹) / row.relativeRamification

end SpectralSlotPair

/-- The order-two source intervals and the corresponding order-one slots. -/
def spectralSlotPairs : List SpectralSlotPair :=
  [⟨2,2.53,3.49,1,16,1⟩, ⟨2,0.49,2.53/4,4,1,11⟩, ⟨2,1.755/2,2.26/2,2,1,13⟩,
   ⟨3,1.215,1.49,1,9,1⟩, ⟨3,2.53,3.49,1,9,1⟩, ⟨3,0.49,3.065/3,3,1,7⟩,
   ⟨5,0.675,1.49,1,5,1⟩]

theorem spectral_pair_frequency_and_component {row : SpectralSlotPair}
    (hrow : row ∈ spectralSlotPairs) :
    (∃ I ∈ spectralOrderProfile 1,
      I.order = 2 ∧ I.lower ≤ row.lower ∧ row.upper ≤ I.upper) ∧
    (∃ I ∈ spectralOrderProfile row.embedding,
      I.order = 1 ∧ I.lower ≤ row.lower*row.multiplier ∧ row.upper*row.multiplier ≤ I.upper) ∧
    ((row.embedding*row.denominator) % row.componentModulus = row.numerator % row.componentModulus ∨
      (row.embedding*row.denominator+row.numerator) % row.componentModulus = 0) := by
  simp only [spectralSlotPairs, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [spectralOrderProfile, SpectralSlotPair.multiplier,
      SpectralSlotPair.componentModulus, List.exists_mem_cons_iff]

/-- At each prime the source intervals have disjoint interiors, and the
target intervals have disjoint interiors whenever they share an embedding. -/
theorem spectral_paired_frequencies_disjoint :
    spectralSlotPairs.Pairwise (fun A B =>
      A.prime = B.prime →
        (A.upper ≤ B.lower ∨ B.upper ≤ A.lower) ∧
        (A.embedding = B.embedding →
          A.upper*A.multiplier ≤ B.lower*B.multiplier ∨
            B.upper*B.multiplier ≤ A.lower*A.multiplier)) := by
  norm_num [spectralSlotPairs, List.pairwise_cons, List.forall_mem_cons,
    SpectralSlotPair.multiplier]

/-- The gain in a fixed ramification row is its rational reciprocal measure
times the logarithm of the prime. -/
noncomputable def spectralPairedGain (p : ℕ) : ℝ :=
  ((((spectralSlotPairs.filter fun row => row.prime = p).map
    SpectralSlotPair.reciprocalSaving).sum : ℚ) : ℝ) * log p

theorem spectral_paired_gain_enclosures :
    (0.243 < spectralPairedGain 2 ∧ spectralPairedGain 2 < 0.244) ∧
    (0.337 < spectralPairedGain 3 ∧ spectralPairedGain 3 < 0.338) ∧
    (0.326 < spectralPairedGain 5 ∧ spectralPairedGain 5 < 0.327) := by
  norm_num [spectralPairedGain, spectralSlotPairs, SpectralSlotPair.reciprocalSaving,
    SpectralSlotPair.relativeRamification, SpectralSlotPair.multiplier, min_def]
  exact ⟨⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩,
    ⟨by linarith only [log_three_gt_d9], by linarith only [log_three_lt_d9]⟩,
    ⟨by linarith only [log_five_gt_d9], by linarith only [log_five_lt_d9]⟩⟩

end HaiWalsh
