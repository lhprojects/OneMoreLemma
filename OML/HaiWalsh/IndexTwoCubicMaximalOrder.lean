import OML.HaiWalsh.IndexTwoCubicModel

/-! The cubic order is maximal because its basis discriminant is squarefree. -/

namespace HaiWalsh.IndexTwoCubic

open NumberField
open scoped NumberField Matrix

private theorem trace_integerEmbedding (z : Order) :
    Algebra.trace ℤ (𝓞 Model) (integerEmbedding z) = Algebra.trace ℤ Order z := by
  let : Module.Free ℤ Order := definingPolynomial_monic.free_adjoinRoot
  let : Module.Finite ℤ Order := definingPolynomial_monic.finite_adjoinRoot
  apply Int.cast_injective (α := ℚ)
  have H₁ : Algebra.trace ℚ Model (fieldEmbedding z) = (Algebra.trace ℤ Order z : ℚ) :=
    Algebra.trace_localization ℤ (nonZeroDivisors ℤ) z
  have H₂ : Algebra.trace ℚ Model (fieldEmbedding z) =
      (Algebra.trace ℤ (𝓞 Model) (integerEmbedding z) : ℚ) :=
    Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (integerEmbedding z)
  exact H₂.symm.trans H₁

private theorem discr_integerEmbedding :
    Algebra.discr ℤ (integerEmbedding ∘ cubicBasis) = -59 := by
  rw [← integral_basis_discr, Algebra.discr_def, Algebra.discr_def]
  congr 1
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,
    Algebra.traceForm_apply]
  change Algebra.trace ℤ (𝓞 Model) (integerEmbedding (cubicBasis i)*integerEmbedding (cubicBasis j)) = _
  rw [← map_mul, trace_integerEmbedding]

private noncomputable def targetBasis : Module.Basis (Fin 3) ℤ (𝓞 Model) := by
  classical
  exact (RingOfIntegers.basis Model).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, degree_model,
      Fintype.card_fin]))

private theorem det_integerEmbedding_isUnit :
    IsUnit (LinearMap.toMatrix cubicBasis targetBasis integerEmbedding.toLinearMap).det := by
  let A := targetBasis.toMatrix (integerEmbedding ∘ cubicBasis)
  have hA : A = LinearMap.toMatrix cubicBasis targetBasis integerEmbedding.toLinearMap := by
    ext i j
    change targetBasis.toMatrix (integerEmbedding ∘ cubicBasis) i j = _
    rw [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    rfl
  have hd : (A.det)^2 * NumberField.discr Model = -59 := by
    rw [← NumberField.discr_eq_discr Model targetBasis, ← Algebra.discr_of_matrix_vecMul]
    rw [show (targetBasis ᵥ* A.map (algebraMap ℤ (𝓞 Model))) = integerEmbedding ∘ cubicBasis
      from targetBasis.toMatrix_map_vecMul _, discr_integerEmbedding]
  have Hsq : Squarefree (-59 : ℤ) := definingPolynomial_discr ▸ cubic_discr_squarefree
  rw [← hA]
  exact Hsq A.det ⟨NumberField.discr Model, by rw [← pow_two]; exact hd.symm⟩

/-- The order map is an isomorphism onto the full ring of integers. -/
noncomputable def ringOfIntegersModel : Order ≃+* 𝓞 Model :=
  RingEquiv.ofBijective integerEmbedding
    ⟨integerEmbedding_injective, (LinearEquiv.ofIsUnitDet det_integerEmbedding_isUnit).surjective⟩

end HaiWalsh.IndexTwoCubic
