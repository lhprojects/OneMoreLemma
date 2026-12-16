import OML.Zlobin2.SeparatorCoproduct
import OML.Zlobin2.WeightElevenCoefficients
import OML.Zlobin2.FiniteRelations

namespace Zlobin2

/-- Three times the binary cubic's corrected projection. -/
def binaryCubicCorrectedProjection (u : List ℕ) : ℤ :=
  if blockWeight u = 3 then
    3 * zhaoBinaryCubic (zhaoBinaryRepresentative (encodeBinary u)) +
      (if u = [0, 0, 0] then 1 else 0)
  else 0

private theorem binaryCubicCorrectedChecks :
    ([1, 2] : List ℕ).all (fun n => (compositions n).all fun u =>
      (compositions (3 - n)).all fun v =>
        dualCoproduct (some mergeSize) binaryCubicCorrectedProjection u v == 0) = true := by
  decide +kernel

theorem binaryCubicCorrected_primitive :
    PrimitiveCoproduct (some mergeSize) binaryCubicCorrectedProjection := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  by_cases h : blockWeight u + blockWeight v = 3
  · have hu' : 0 < blockWeight u := by
      cases u with
      | nil => contradiction
      | cons a u => simp [blockWeight]
    have hv' : 0 < blockWeight v := by
      cases v with
      | nil => contradiction
      | cons a v => simp [blockWeight]
    have hm : blockWeight u ∈ ([1, 2] : List ℕ) := by simp; omega
    have hv'' : v ∈ compositions (3 - blockWeight u) := by
      have he : 3 - blockWeight u = blockWeight v := by omega
      rw [he]
      exact mem_compositions v
    have h₁ := List.all_eq_true.mp binaryCubicCorrectedChecks _ hm
    exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h₁ u (mem_compositions u)) v hv'')
  · unfold dualCoproduct
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    have hwt := products_weight (some mergeSize) (fun n => n + 1) (by
      simp only [Option.mem_some_iff]
      rintro f rfl a b
      simp only [mergeSize]
      omega) u v w hw
    have he : blockWeight w = blockWeight u + blockWeight v := by
      simpa only [blockWeight] using hwt
    simp [binaryCubicCorrectedProjection, he, h]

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

/-- Substituting the sum of the signed letters preserves shuffle primitivity. -/
theorem inflatedSeparator_primitive_shuffle :
    PrimitiveCoproduct (none : Option (Letter → Letter → Letter))
      (fun w => coefficient (w.map eraseSign)) := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  change ((shuffle u v).map (coefficient ∘ List.map eraseSign)).sum = 0
  rw [← List.map_map, erase_shuffle]
  exact sum_shuffle _ _ (by simpa using hu) (by simpa using hv)

/-- Sign erasure intertwines the two harmonic coproducts on the inflated separator. -/
theorem inflatedSeparator_primitive_harmonic :
    PrimitiveCoproduct (some mergeBlock)
      (fun w => coefficient ((encode w).map eraseSign)) := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  change (((stuffle u v).map fun w => coefficient ((encode w).map eraseSign))).sum = 0
  calc
    _ = ((((stuffle u v).map encode).map (List.map eraseSign)).map coefficient).sum := by
      simp [List.map_map, Function.comp_def]
    _ = 0 := by
      rw [erase_stuffle]
      exact sum_stuffle _ _ (by simpa using hu) (by simpa using hv)

end Zlobin2
