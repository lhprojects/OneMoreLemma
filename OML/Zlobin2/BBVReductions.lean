import OML.Zlobin2.BBVCoordinates

namespace Zlobin2

/-- The selected variable for (6,2), which is eliminated by ordinary doubling. -/
private def bbvDoublingLabel : ℕ := 17

def bbvDistributionPolynomial : CoordinatePolynomial :=
  coordinateDistribution bbvCoordinateTable [5, 1]

private def bbvDistributionPivot : ℚ := bbvDistributionPolynomial.coeffAt [bbvDoublingLabel]

private def bbvExtraCoefficient (w : List ℤ) : ℚ :=
  (bbvCoordinateTable.atBlocks (blocksOfSignedIndices w)).coeffAt [bbvDoublingLabel]

private def bbvNoDoublingCoefficient (w : List ℤ) : ℚ :=
  bbvExtraCoefficient w / bbvExtraCoefficient [-6, 2]

/-- Subtract the multiple of the (6,2) distribution equation that eliminates
the selected weight-eight variable. -/
def bbvAfterDoubling (p : CoordinatePolynomial) : CoordinatePolynomial :=
  p ++ bbvDistributionPolynomial.scale (-(p.coeffAt [bbvDoublingLabel] / bbvDistributionPivot))

private abbrev PublishedRow := List Block × CoordinatePolynomial

private def bbvPublishedRows : Except String (Array (Option PublishedRow)) := do
  let rows ← decodeCoordinateRows (include_str "ComparisonData/bbv-reductions.json")
  rows.foldlM (fun (t : Array (Option PublishedRow)) row =>
    let i := wordAddress (encode row.1)
    if i < t.size then
      if t[i]?.join.isNone then pure (t.set! i (some row)) else throw "Duplicate published word"
    else throw "Published word address out of range") (Array.replicate (2 * 3 ^ 8) none)

def bbvPublishedAt (u : List Block) : Option CoordinatePolynomial := do
  let rows ← bbvPublishedRows.toOption
  let (w, p) ← rows[wordAddress (encode u)]?.join
  if w = u then some p else none

private def checkBBVReduction (u : List Block) : Bool :=
  match bbvPublishedAt u with
  | none => false
  | some p =>
    p.all (fun (_, m) => !m.contains bbvDoublingLabel) &&
      p.equivalent (bbvAfterDoubling (bbvCoordinateTable.atBlocks u))

private def checkBBVReductions : Bool :=
  bbvPublishedRows.toOption.isSome && bbvDistributionPivot == -(7695 / 49) &&
    bbvExtraCoefficient [-6, 2] == 9 / 49 &&
    [[6, 2], [6, -2], [-6, 2], [-6, -2]].map bbvNoDoublingCoefficient == [49 / 9, 6, 1, 1] &&
    (List.range 8).all fun i => (admissibleColumns (i + 1)).all checkBBVReduction

set_option maxHeartbeats 0 in
/-- The archived published reductions agree with the exact coordinates after
imposing the single (6,2) doubling relation. -/
private theorem bbvPublishedChecks : checkBBVReductions = true := by
  decide +native

/-- The four coefficients in the basis used by FORM before doubling. -/
theorem bbvNoDoublingCoefficients :
    [[6, 2], [6, -2], [-6, 2], [-6, -2]].map bbvNoDoublingCoefficient = [49 / 9, 6, 1, 1] := by
  have h := bbvPublishedChecks
  simp only [checkBBVReductions, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- In the no-doubling basis, the (6,2) equation eliminates the extra variable
with coefficient -855. -/
theorem bbvNoDoublingDistributionCoefficient :
    bbvDistributionPivot / bbvExtraCoefficient [-6, 2] = -855 := by
  have h := bbvPublishedChecks
  simp only [checkBBVReductions, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1.2, h.1.1.2]
  norm_num

theorem bbvPublished_reduction (u : List Block) (hu : AdmissibleBlocks u)
    (h₁ : 0 < signedWeight u) (h₈ : signedWeight u ≤ 8) :
    ∃ p, bbvPublishedAt u = some p ∧
      p.value = (bbvAfterDoubling (bbvCoordinateTable.atBlocks u)).value := by
  have hc := (Bool.and_eq_true_iff.mp bbvPublishedChecks).2
  have h := List.all_eq_true.mp hc (signedWeight u - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h₁] at h
  have hw := List.all_eq_true.mp h u (mem_admissibleColumns u hu)
  unfold checkBBVReduction at hw
  cases hval : bbvPublishedAt u with
  | none => simp [hval] at hw
  | some p =>
    rw [hval] at hw
    exact ⟨p, rfl, CoordinatePolynomial.value_eq_of_equivalent _ _ (Bool.and_eq_true_iff.mp hw).2⟩

/-- The published word image agrees with the checked word coordinates in the
coordinate quotient by the ordinary doubling equation. -/
theorem bbvPublished_reduction_in_quotient (u : List Block) (hu : AdmissibleBlocks u)
    (h₁ : 0 < signedWeight u) (h₈ : signedWeight u ≤ 8)
    (p : CoordinatePolynomial) (hp : bbvPublishedAt u = some p) :
    Ideal.Quotient.mk (Ideal.span {bbvDistributionPolynomial.value}) p.value =
      Ideal.Quotient.mk (Ideal.span {bbvDistributionPolynomial.value})
        (bbvCoordinateTable.atBlocks u).value := by
  obtain ⟨q, hq, he⟩ := bbvPublished_reduction u hu h₁ h₈
  rw [hp, Option.some.injEq] at hq
  subst q
  rw [he, bbvAfterDoubling, CoordinatePolynomial.value_append, CoordinatePolynomial.value_scale,
    map_add, map_mul]
  have hz : Ideal.Quotient.mk (Ideal.span {bbvDistributionPolynomial.value})
      bbvDistributionPolynomial.value = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [hz, mul_zero, add_zero]

end Zlobin2
