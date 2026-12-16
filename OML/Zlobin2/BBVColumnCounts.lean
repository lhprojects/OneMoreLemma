import OML.Zlobin2.LowerCoordinates
import OML.Zlobin2.RestrictedRows

namespace Zlobin2

/-- Exponents in the full selected alphabet, with all coordinates of weight
at least n required to be zero. -/
def bbvLowerExponents (n : ℕ) : List (List ℕ) :=
  (selectedExponents n).filter fun es =>
    (List.finRange 18).all fun i => decide (selectedWeight i < n) || es[i.val]?.getD 0 == 0

private def lowerEmbedding (n : ℕ) : LowerLabel n ↪ Fin 18 :=
  Function.Embedding.subtype _

private noncomputable def lowerMonomialEmbedded (n : ℕ)
    (d : WeightedMonomial (presentationWeight ∘ @lowerLabel n) n) : SelectedMonomial n :=
  ⟨d.val.embDomain (lowerEmbedding n), by
    rw [Finsupp.weight_apply, Finsupp.sum_embDomain]
    exact d.property⟩

private theorem lowerMonomialEmbedded_injective (n : ℕ) :
    Function.Injective (lowerMonomialEmbedded n) := by
  intro x y h
  apply Subtype.ext
  exact Finsupp.embDomain_injective _ (congrArg Subtype.val h)

private noncomputable def lowerExponentIndex (n : ℕ)
    (d : WeightedMonomial (presentationWeight ∘ @lowerLabel n) n) :
    ↥(bbvLowerExponents n).toFinset := by
  let e := selectedExponentEquiv n (lowerMonomialEmbedded n d)
  refine ⟨e.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp e.property, ?_⟩)⟩
  apply List.all_eq_true.mpr
  intro i _
  by_cases h : selectedWeight i < n
  · simp [h]
  · have hi : e.val[i.val]?.getD 0 = d.val.embDomain (lowerEmbedding n) i := by
      change ((List.ofFn (d.val.embDomain (lowerEmbedding n)))[i.val]?).getD 0 = _
      rw [List.getElem?_eq_getElem (by simp [i.isLt])]
      simp only [Option.getD_some, List.getElem_ofFn]
    rw [hi, Finsupp.embDomain_of_notMem_range]
    · simp [h]
    · intro he
      obtain ⟨j, rfl⟩ := he
      exact h j.property

private theorem lowerExponentIndex_injective (n : ℕ) :
    Function.Injective (lowerExponentIndex n) := by
  intro x y h
  apply lowerMonomialEmbedded_injective n
  apply (selectedExponentEquiv n).injective
  apply Subtype.ext
  have he := congrArg (fun e : ↥(bbvLowerExponents n).toFinset => e.val) h
  exact he

noncomputable instance bbvLowerMonomialFintype (n : ℕ) :
    Fintype (WeightedMonomial (presentationWeight ∘ @lowerLabel n) n) :=
  Fintype.ofInjective (lowerExponentIndex n) (lowerExponentIndex_injective n)

theorem bbvLowerMonomial_card_le (n : ℕ) :
    Fintype.card (WeightedMonomial (presentationWeight ∘ @lowerLabel n) n) ≤
      (bbvLowerExponents n).length := by
  have h := Fintype.card_le_of_injective (lowerExponentIndex n) (lowerExponentIndex_injective n)
  rw [Fintype.card_coe] at h
  exact h.trans (List.toFinset_card_le _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem bbvLowerExponents_counts :
    (List.range 8).map (fun i => (bbvLowerExponents (i + 1)).length) =
      [0, 1, 2, 4, 6, 11, 17, 29] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem bbvWordColumn_counts :
    (List.range 8).map (fun i => (admissibleColumns (i + 1)).length) =
      [1, 4, 12, 36, 108, 324, 972, 2916] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem bbvColumnBalance (n : ℕ) (hn : 0 < n) (h₈ : n ≤ 8) :
    (admissibleColumns n).length + (bbvLowerExponents n).length =
      (selectedExponents n).length + [0, 0, 3, 11, 35, 106, 322, 968, 2910][n]?.getD 0 := by
  have h : (List.range 8).all (fun i =>
      (admissibleColumns (i + 1)).length + (bbvLowerExponents (i + 1)).length ==
        (selectedExponents (i + 1)).length + [0, 0, 3, 11, 35, 106, 322, 968, 2910][i + 1]?.getD 0)
      = true := by decide +kernel
  have hc := List.all_eq_true.mp h (n - 1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hn, beq_iff_eq] using hc

end Zlobin2
