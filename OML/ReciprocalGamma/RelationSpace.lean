import OML.ReciprocalGamma.Rank

/-! Every finite relation is a combination of the three relations at small denominators. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence.Exponential

abbrev AllDen := {n : ℕ // 3 ≤ n}

private def den3 : AllDen := ⟨3, by decide⟩
private def den4 : AllDen := ⟨4, by decide⟩
private def den5 : AllDen := ⟨5, by decide⟩
private def den6 : AllDen := ⟨6, by decide⟩
private def den12 : AllDen := ⟨12, by decide⟩
private def den30 : AllDen := ⟨30, by decide⟩

def relationSix : AllDen →₀ ℚ :=
  Finsupp.single den6 1 - Finsupp.single den3 2

def relationTwelve : AllDen →₀ ℚ :=
  Finsupp.single den12 1 - Finsupp.single den3 1 - Finsupp.single den4 1

def relationThirty : AllDen →₀ ℚ :=
  Finsupp.single den30 1 - Finsupp.single den3 1 - Finsupp.single den5 1

def evaluateRelation : (AllDen →₀ ℚ) →ₗ[ℚ] (GammaGal → ℚ) :=
  Finsupp.linearCombination ℚ (fun i : AllDen => reciprocalColumn i.val)

private theorem evaluate_small :
    evaluateRelation relationSix = 0 ∧ evaluateRelation relationTwelve = 0 ∧
      evaluateRelation relationThirty = 0 := by
  simp only [evaluateRelation, relationSix, relationTwelve, relationThirty, map_sub,
    Finsupp.linearCombination_single, den3, den4, den5, den6, den12, den30, one_smul,
    small_relations.1, small_relations.2.1, small_relations.2.2, sub_self, add_sub_cancel_left, and_self]

theorem finite_relations (v : AllDen →₀ ℚ) :
    evaluateRelation v = 0 ↔
      ∃ (a b c : ℚ), v = a • relationSix + b • relationTwelve + c • relationThirty := by
  classical
  have ⟨h₆, h₁₂, h₃₀⟩ := evaluate_small
  constructor
  · intro hv
    let reduction := v den6 • relationSix + v den12 • relationTwelve + v den30 • relationThirty
    let w := v - reduction
    have hw : evaluateRelation w = 0 := by simp [w, reduction, hv, h₆, h₁₂, h₃₀]
    have hz6 : w den6 = 0 := by
      simp [w, reduction, relationSix, relationTwelve, relationThirty,
        den3, den4, den5, den6, den12, den30, Subtype.ext_iff]
    have hz12 : w den12 = 0 := by
      simp [w, reduction, relationSix, relationTwelve, relationThirty,
        den3, den4, den5, den6, den12, den30, Subtype.ext_iff]
    have hz30 : w den30 = 0 := by
      simp [w, reduction, relationSix, relationTwelve, relationThirty,
        den3, den4, den5, den6, den12, den30, Subtype.ext_iff]
    let keep (i : AllDen) : Prop := i ≠ den6 ∧ i ≠ den12 ∧ i ≠ den30
    let e : {i : AllDen // keep i} ↪ AllDen := Function.Embedding.subtype _
    let trimmed := Finsupp.subtypeDomain keep w
    have he : Finsupp.embDomain e trimmed = w := by
      ext i
      by_cases hi : keep i
      · exact Finsupp.embDomain_apply_self e trimmed ⟨i, hi⟩
      · have hr : i ∉ Set.range e := by
          rintro ⟨j, rfl⟩
          exact hi j.property
        rw [Finsupp.embDomain_of_notMem_range e trimmed i hr]
        rcases not_and_or.mp hi with hi | hi
        · rw [not_not.mp hi, hz6]
        · rcases not_and_or.mp hi with hi | hi
          · rw [not_not.mp hi, hz12]
          · rw [not_not.mp hi, hz30]
    let idx (i : {i : AllDen // keep i}) : BasisDen :=
      ⟨i.val.val, i.val.property, fun h => i.property.1 (Subtype.ext h),
        fun h => i.property.2.1 (Subtype.ext h), fun h => i.property.2.2 (Subtype.ext h)⟩
    have hi : Function.Injective idx := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun i : BasisDen => i.val) h))
    have hli : LinearIndependent ℚ (fun i : {i : AllDen // keep i} => reciprocalColumn (e i).val) :=
      basis_independent.comp idx hi
    have htrimmed : trimmed = 0 := (linearIndependent_iff.mp hli) _ (by
      change (Finsupp.linearCombination ℚ ((fun i : AllDen => reciprocalColumn i.val) ∘ e)) trimmed = 0
      rw [← Finsupp.linearCombination_embDomain ℚ e trimmed, he]
      exact hw)
    rw [htrimmed, Finsupp.embDomain_zero] at he
    exact ⟨v den6, v den12, v den30, sub_eq_zero.mp he.symm⟩
  · rintro ⟨a, b, c, rfl⟩
    simp [h₆, h₁₂, h₃₀]

end ReciprocalGamma
