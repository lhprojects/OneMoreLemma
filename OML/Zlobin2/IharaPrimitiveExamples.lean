import OML.Zlobin2.SeparatorCoproduct
import OML.Zlobin2.WeightElevenProductChecks

namespace Zlobin2

/-- The specific weight-eleven linear combination of Ihara brackets is
primitive for the coproduct with all three shuffle letters primitive. -/
theorem weightEleven_primitive_shuffle :
    PrimitiveCoproduct (none : Option (Letter → Letter → Letter)) weightElevenCoefficient := by
  apply (primitiveCoproduct_iff _ _).mpr
  exact ⟨rfl, weightEleven_shuffle_vanishes⟩

/-- The same polynomial has primitive harmonic projection for the signed
merge. The depth-one check makes the correction term vanish. -/
theorem weightEleven_primitive_harmonic :
    PrimitiveCoproduct (some mergeBlock) (weightElevenCoefficient ∘ encode) := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  simpa only [dualCoproduct, List.map_map] using weightEleven_stuffle_vanishes u v hu hv

/-- Three times the corrected harmonic projection of the level-two cubic
used to construct the weight-eleven separator. -/
def cubicCorrectedProjection (u : List Block) : ℤ :=
  if signedWeight u = 3 then
    3 * zhaoCubic (encode u) + (if u = List.replicate 3 (0, false) then 8 else 0)
  else 0

private def signedCompositions (n : ℕ) : List (List Block) :=
  (compositions n).flatMap signedChoices

private theorem mem_signedCompositions (u : List Block) :
    u ∈ signedCompositions (signedWeight u) :=
  List.mem_flatMap.mpr ⟨u.map Prod.fst, mem_compositions _, mem_signedChoices u⟩

set_option maxHeartbeats 0 in
private theorem cubicCorrected_checks :
    ([1, 2] : List ℕ).all (fun n => (signedCompositions n).all fun u =>
      (signedCompositions (3 - n)).all fun v => dualCoproduct (some mergeBlock)
        cubicCorrectedProjection u v == 0) = true := by
  decide +kernel

/-- The corrected cubic projection meets the signed harmonic primitivity
hypothesis used in the paper's application of the Ihara bracket theorem. -/
theorem cubicCorrected_primitive :
    PrimitiveCoproduct (some mergeBlock) cubicCorrectedProjection := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  by_cases h : signedWeight u + signedWeight v = 3
  · have hu' : 0 < signedWeight u := by
      rw [signedWeight_eq_length]
      exact List.length_pos_iff.mpr ((encode_ne_nil false u).mpr hu)
    have hv' : 0 < signedWeight v := by
      rw [signedWeight_eq_length]
      exact List.length_pos_iff.mpr ((encode_ne_nil false v).mpr hv)
    have hm : signedWeight u ∈ ([1, 2] : List ℕ) := by simp; omega
    have hv'' : v ∈ signedCompositions (3 - signedWeight u) := by
      convert mem_signedCompositions v using 2; omega
    have h₁ := List.all_eq_true.mp cubicCorrected_checks _ hm
    exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h₁ u (mem_signedCompositions u)) v hv'')
  · unfold dualCoproduct
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    have hwt := products_weight (some mergeBlock) (fun b => b.1 + 1) (by
      simp only [Option.mem_some_iff]
      rintro f rfl a b
      simp only [mergeBlock, mergeSize]
      omega) u v w hw
    have hn : signedWeight w ≠ 3 := by
      have he : signedWeight w = signedWeight u + signedWeight v := by
        simpa only [signedWeight, blockWeight, List.map_map, Function.comp_def] using hwt
      exact he ▸ h
    simp [cubicCorrectedProjection, hn]

end Zlobin2
