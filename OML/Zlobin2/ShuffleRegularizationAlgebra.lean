import OML.Zlobin2.ShufflePolynomial
import OML.Zlobin2.Regularization
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Zlobin2.ShuffleAlgebra

open Polynomial
open scoped ShuffleAlgebra

/-- The shuffle subspace on the empty word and words ending in a signed letter. -/
noncomputable def regularizationSpace : Submodule ℚ WordSpace :=
  Submodule.span ℚ {p | ∃ w : Word, RegularizationWord w ∧ p = basis w}

private theorem regularizationSpace_word (w : Word) (hw : RegularizationWord w) :
    basis w ∈ regularizationSpace := Submodule.subset_span ⟨w, hw, rfl⟩

private theorem regularizationSpace_wordSum (ws : List Word)
    (h : ∀ w ∈ ws, RegularizationWord w) : wordSum ws ∈ regularizationSpace := by
  unfold wordSum
  apply list_sum_mem
  intro p hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  exact regularizationSpace_word w (h w hw)

private theorem regularizationSpace_mul (p q : WordSpace)
    (hp : p ∈ regularizationSpace) (hq : q ∈ regularizationSpace) :
    p * q ∈ regularizationSpace := by
  change shuffleProduct p q ∈ regularizationSpace
  induction hp, hq using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [shuffleProduct_basis]
    exact regularizationSpace_wordSum _ (fun t ht => shuffle_valid_end u v t hu hv ht)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z hx hy hz h₁ h₂ =>
    simpa only [map_add, LinearMap.add_apply] using regularizationSpace.add_mem h₁ h₂
  | add_right x y z hx hy hz h₁ h₂ =>
    simpa only [map_add] using regularizationSpace.add_mem h₁ h₂
  | smul_left r x y hx hy h =>
    simpa only [map_smul, LinearMap.smul_apply] using regularizationSpace.smul_mem r h
  | smul_right r x y hx hy h =>
    simpa only [map_smul] using regularizationSpace.smul_mem r h

noncomputable def regularizationAlgebra : Subalgebra ℚ WordSpace where
  carrier := regularizationSpace
  add_mem' := fun hx hy => regularizationSpace.add_mem hx hy
  mul_mem' := fun hx hy => regularizationSpace_mul _ _ hx hy
  algebraMap_mem' r := regularizationSpace.smul_mem r
    (regularizationSpace_word [] (Or.inl rfl))

private theorem admissibleSpace_le_regularizationSpace : admissibleSpace ≤ regularizationSpace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact regularizationSpace_word w (hw.imp id And.left)

private noncomputable def includeConstant : admissibleAlgebra →ₐ[ℚ] BoundaryPolynomial where
  __ := MvPolynomial.C
  commutes' := RingHom.map_rat_algebraMap _

private noncomputable def includePositive : admissibleAlgebra[X] →ₐ[ℚ] BoundaryPolynomial :=
  Polynomial.eval₂AlgHom includeConstant (MvPolynomial.X 0) (fun _ => Commute.all _ _)

private noncomputable def keepPositive : BoundaryPolynomial →ₐ[ℚ] admissibleAlgebra[X] :=
  MvPolynomial.aevalTower Polynomial.CAlgHom (fun i : Fin 2 => if i = 0 then X else 0)

private theorem includePositive_injective : Function.Injective includePositive := by
  have h : keepPositive.comp includePositive = AlgHom.id ℚ admissibleAlgebra[X] := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro x
      simp [includePositive, includeConstant, keepPositive]
    · simp [includePositive, keepPositive]
  exact (show Function.LeftInverse keepPositive includePositive from AlgHom.congr_fun h).injective

private noncomputable def positiveEval : admissibleAlgebra[X] →ₐ[ℚ] WordSpace :=
  boundaryEval.comp includePositive

private theorem positiveEval_C (x : admissibleAlgebra) : positiveEval (C x) = x.val := by
  simp [positiveEval, includePositive, includeConstant, boundaryEval]

private theorem positiveEval_X : positiveEval X = basis [positiveLetter] := by
  simp [positiveEval, includePositive, boundaryEval]
  rfl

private theorem positiveEval_mem (p : admissibleAlgebra[X]) :
    positiveEval p ∈ regularizationAlgebra := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using regularizationAlgebra.add_mem hp hq
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, positiveEval_C, positiveEval_X]
    exact regularizationAlgebra.mul_mem (admissibleSpace_le_regularizationSpace x.property)
      (regularizationAlgebra.pow_mem (regularizationSpace_word _ (Or.inr (.last _))) n)

private theorem basis_mem_positiveEval (w : Word) (hw : RegularizationWord w) :
    basis w ∈ positiveEval.range := by
  suffices H : ∀ n w, leadingCopies positiveLetter w = n → RegularizationWord w →
      basis w ∈ positiveEval.range from H _ _ rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hw
    cases w with
    | nil =>
      let a : admissibleAlgebra := ⟨basis [], Submodule.subset_span ⟨[], Or.inl rfl, rfl⟩⟩
      exact ⟨C a, positiveEval_C a⟩
    | cons a w =>
      by_cases he : a = positiveLetter
      · subst a
        let R := positiveEval.range.toSubmodule
        have hn : leadingCopies positiveLetter w + 1 = n := by simpa [leadingCopies] using hlen
        have htail := regularizationWord_tail positiveLetter w hw
        have hw' := ih _ (by omega) w rfl htail
        have hb : basis [positiveLetter] ∈ positiveEval.range := ⟨X, positiveEval_X⟩
        have hmul := positiveEval.range.mul_mem hb hw'
        obtain ⟨rest, he, hr⟩ :=
          singleton_products_leading positiveLetter none (by simp) w
        change shuffle [positiveLetter] w = _ at he
        have hrest : wordSum rest ∈ R := by
          unfold wordSum
          apply list_sum_mem
          intro p hp
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
          have hmem : u ∈ shuffle [positiveLetter] w := he ▸ List.mem_append_right _ hu
          exact ih _ ((hr u hu).trans_lt (by omega)) u rfl
            (shuffle_valid_end _ _ _ (Or.inr (.last _)) htail hmem)
        change shuffleProduct (basis [positiveLetter]) (basis w) ∈ R at hmul
        rw [shuffleProduct_basis, he] at hmul
        have hsplit :
            wordSum (List.replicate (leadingCopies positiveLetter w + 1) (positiveLetter :: w) ++ rest) =
              (n : ℚ) • basis (positiveLetter :: w) + wordSum rest := by
          rw [hn, Nat.cast_smul_eq_nsmul]
          simp only [wordSum, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]
        rw [hsplit] at hmul
        have hz : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hdiff := R.sub_mem hmul hrest
        rw [add_sub_cancel_right] at hdiff
        change basis (positiveLetter :: w) ∈ R
        simpa [smul_smul, inv_mul_cancel₀ hz] using R.smul_mem (n : ℚ)⁻¹ hdiff
      · have ha : AdmissibleWord (a :: w) := ⟨hw.resolve_left (by simp), by simpa using he⟩
        let x : admissibleAlgebra := ⟨basis (a :: w), Submodule.subset_span ⟨_, Or.inr ha, rfl⟩⟩
        exact ⟨C x, positiveEval_C x⟩

/-- The shuffle algebra on the regularization domain is polynomial over the
admissible shuffle algebra in the divergent singleton alone. -/
noncomputable def regularizationPolynomialEquiv :
    admissibleAlgebra[X] ≃ₐ[ℚ] regularizationAlgebra :=
  AlgEquiv.ofBijective (positiveEval.codRestrict regularizationAlgebra positiveEval_mem) (by
    constructor
    · intro p q h
      have he : boundaryEval (includePositive p) = boundaryEval (includePositive q) :=
        congrArg Subtype.val h
      exact includePositive_injective (boundaryPolynomialEquiv.injective he)
    · intro x
      have h : x.val ∈ positiveEval.range.toSubmodule := by
        apply Submodule.span_le.mpr _ x.property
        rintro _ ⟨w, hw, rfl⟩
        exact basis_mem_positiveEval w hw
      obtain ⟨p, hp⟩ := h
      exact ⟨p, Subtype.ext hp⟩)

theorem regularizationPolynomialEquiv_C (x : admissibleAlgebra) :
    (regularizationPolynomialEquiv (C x)).val = x.val :=
  positiveEval_C x

theorem regularizationPolynomialEquiv_X :
    (regularizationPolynomialEquiv X).val = basis [positiveLetter] :=
  positiveEval_X

end Zlobin2.ShuffleAlgebra
