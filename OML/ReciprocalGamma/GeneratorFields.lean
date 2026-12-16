import OML.ReciprocalGamma.GammaRelations

/-! The two triples generate algebraic extensions of each other's fields after adjoining π. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence

def smallField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {(Real.pi : ℂ), gammaReciprocal 3, gammaReciprocal 4, gammaReciprocal 5}

def replacedField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {(Real.pi : ℂ), gammaReciprocal 6, gammaReciprocal 12, gammaReciprocal 30}

private theorem power_mem_of_relation {K : IntermediateField qbar ℂ} {a b x : ℂ} {j : ℕ}
    (ha : a ∈ K) (hb : b ∈ K) (ha₀ : a ≠ 0) (h : a * x ^ j = b) : x ^ j ∈ K := by
  have he : x ^ j = b / a := (eq_div_iff ha₀).mpr (by simpa only [mul_comm] using h)
  rw [he]
  exact K.div_mem hb ha

private theorem pow_algebraic_of_mem {K : IntermediateField qbar ℂ} {x : ℂ} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n ∈ K) : IsAlgebraic K x :=
  IsAlgebraic.of_pow hn (isAlgebraic_algebraMap (A := ℂ) (⟨_, hx⟩ : K))

theorem triples_algebraic_of_gauss (gauss : GaussMultiplication) :
    (IsAlgebraic smallField (gammaReciprocal 6) ∧
      IsAlgebraic smallField (gammaReciprocal 12) ∧ IsAlgebraic smallField (gammaReciprocal 30)) ∧
    (IsAlgebraic replacedField (gammaReciprocal 3) ∧
      IsAlgebraic replacedField (gammaReciprocal 4) ∧ IsAlgebraic replacedField (gammaReciprocal 5)) := by
  obtain ⟨a, b, c, ha₀, hb₀, hc₀, ha, hb, hc⟩ := gamma_monomial_relations_of_gauss gauss
  have hp₀ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · let F := (algebraicClosure smallField ℂ).restrictScalars qbar
    have lift {x : ℂ} (hx : x ∈ smallField) : x ∈ F :=
      mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A := ℂ) (⟨x, hx⟩ : smallField))
    have hp : (Real.pi : ℂ) ∈ F := lift (IntermediateField.subset_adjoin qbar _ (by simp))
    have hg₃ : gammaReciprocal 3 ∈ F := lift (IntermediateField.subset_adjoin qbar _ (by simp))
    have hg₄ : gammaReciprocal 4 ∈ F := lift (IntermediateField.subset_adjoin qbar _ (by simp))
    have hg₅ : gammaReciprocal 5 ∈ F := lift (IntermediateField.subset_adjoin qbar _ (by simp))
    have alg {x : ℂ} {j : ℕ} (hj : 0 < j) (hx : x ^ j ∈ F) : IsAlgebraic smallField x :=
      IsAlgebraic.of_pow hj (mem_algebraicClosure_iff.mp hx)
    have h₆ : IsAlgebraic smallField (gammaReciprocal 6) := alg (by decide : 0 < 2)
      (power_mem_of_relation hp (F.mul_mem (F.algebraMap_mem a) (F.pow_mem hg₃ 4)) hp₀ ha)
    have hg₆ : gammaReciprocal 6 ∈ F := mem_algebraicClosure_iff.mpr h₆
    exact ⟨h₆,
      alg (by decide : 0 < 4) (power_mem_of_relation hp
        (F.mul_mem (F.algebraMap_mem b) (F.mul_mem (F.pow_mem hg₆ 2) (F.pow_mem hg₄ 4))) hp₀ hb),
      alg (by decide : 0 < 4) (power_mem_of_relation hp
        (F.mul_mem (F.algebraMap_mem c) (F.mul_mem (F.pow_mem hg₆ 2) (F.pow_mem hg₅ 4))) hp₀ hc)⟩
  · have hp : (Real.pi : ℂ) ∈ replacedField := IntermediateField.subset_adjoin qbar _ (by simp)
    have hg₆ : gammaReciprocal 6 ∈ replacedField := IntermediateField.subset_adjoin qbar _ (by simp)
    have hg₁₂ : gammaReciprocal 12 ∈ replacedField := IntermediateField.subset_adjoin qbar _ (by simp)
    have hg₃₀ : gammaReciprocal 30 ∈ replacedField := IntermediateField.subset_adjoin qbar _ (by simp)
    have coeff_ne {r : qbar} (h : r ≠ 0) : (r : ℂ) ≠ 0 :=
      (map_ne_zero (algebraMap qbar ℂ)).mpr h
    have h₆ : gammaReciprocal 6 ^ 2 ≠ 0 := pow_ne_zero _ (gammaReciprocal_ne_zero (by decide))
    refine ⟨pow_algebraic_of_mem (by decide : 0 < 4) (power_mem_of_relation
      (replacedField.algebraMap_mem a) (replacedField.mul_mem hp (replacedField.pow_mem hg₆ 2))
      (coeff_ne ha₀) ha.symm), ?_, ?_⟩
    · apply pow_algebraic_of_mem (n := 4) (by decide)
      apply power_mem_of_relation
        (replacedField.mul_mem (replacedField.algebraMap_mem b) (replacedField.pow_mem hg₆ 2))
        (replacedField.mul_mem hp (replacedField.pow_mem hg₁₂ 4))
        (mul_ne_zero (coeff_ne hb₀) h₆)
      exact (mul_assoc _ _ _).trans hb.symm
    · apply pow_algebraic_of_mem (n := 4) (by decide)
      apply power_mem_of_relation
        (replacedField.mul_mem (replacedField.algebraMap_mem c) (replacedField.pow_mem hg₆ 2))
        (replacedField.mul_mem hp (replacedField.pow_mem hg₃₀ 4))
        (mul_ne_zero (coeff_ne hc₀) h₆)
      exact (mul_assoc _ _ _).trans hc.symm

end ReciprocalGamma
