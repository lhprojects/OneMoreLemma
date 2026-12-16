import OML.Zlobin2.IharaIntegerCoefficients
import OML.Zlobin2.IharaPrimitiveInputs
import OML.Zlobin2.IharaTails

namespace Zlobin2
namespace Ihara

private abbrev b : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ (Letter.sign false)

private theorem coeff_projection (w : List Block) (p : IntegralAlgebra ℚ) :
    wordCoefficient w (harmonicProject p) = wordCoefficient (encode w) p := by
  simpa only [tailPart_zero, List.replicate_zero, List.append_nil] using wordCoefficient_tailPart 0 w p

private theorem wordCoefficient_coloredCorrection (w : List Block) :
    wordCoefficient w (harmonicProject (coloredG + (8 / 3 : ℚ) • b ^ 3)) =
      (1 / 3 : ℚ) * (cubicCorrectedProjection w : ℚ) := by
  have hb : b ^ 3 = monomial (encode (List.replicate 3 (0, false))) := by
    simp [encode, encodeFrom, pow_succ]
    noncomm_ring
  have hproj : harmonicProject (b ^ 3) = monomial (List.replicate 3 (0, false)) := by
    rw [hb, harmonicProject_encode]
  rw [map_add, map_smul, map_add, map_smul, coeff_projection, wordCoefficient_coloredG, hproj,
    wordCoefficient_monomial]
  by_cases hw : signedWeight w = 3
  · by_cases he : w = List.replicate 3 (0, false)
    · subst w
      have hw' : signedWeight (List.replicate 3 (0, false)) = 3 := rfl
      simp only [cubicCorrectedProjection, hw', eq_self, ite_true, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_ofNat]
      ring
    · simp only [cubicCorrectedProjection, hw, he, ite_true, ite_false, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
      ring
  · have hn : w ≠ List.replicate 3 (0, false) := by
      intro he
      subst w
      exact hw rfl
    have hz : zhaoCubic (encode w) = 0 := by
      have h := coloredG_homogeneous (encode w) (by rwa [← signedWeight_eq_length])
      rw [wordCoefficient_coloredG] at h
      exact_mod_cast h
    simp only [cubicCorrectedProjection, hw, hn, hz, ite_false, Int.cast_zero, smul_zero, add_zero, mul_zero]

private theorem harmonicPrimitive_coloredCorrection :
    HarmonicPrimitive (harmonicProject (coloredG + (8 / 3 : ℚ) • b ^ 3)) := by
  let p := harmonicProject (coloredG + (8 / 3 : ℚ) • b ^ 3)
  have h : HarmonicPrimitive ((3 : ℚ) • p) := by
    apply harmonicPrimitive_of_intCoefficients (f := cubicCorrectedProjection) _ cubicCorrected_primitive
    intro w
    rw [map_smul, smul_eq_mul, wordCoefficient_coloredCorrection]
    ring
  simpa only [smul_smul, show (1 / 3 : ℚ) * 3 = 1 by norm_num, one_smul] using h.smul (1 / 3 : ℚ)

private theorem harmonicPrimitive_inflate_binaryP :
    HarmonicPrimitive (harmonicProject (inflate binaryP)) := by
  apply harmonicPrimitive_of_intCoefficients (f := fun w => coefficient ((encode w).map eraseSign))
    _ inflatedSeparator_primitive_harmonic
  intro w
  rw [coeff_projection, wordCoefficient_inflate_binaryP]
  rfl

private theorem inflate_binaryP_no_singletons (i : ℕ) (x : Block) :
    wordCoefficient [x] (tailPart i (inflate binaryP)) = 0 := by
  rw [wordCoefficient_tailPart, wordCoefficient_inflate_binaryP]
  obtain ⟨k, s⟩ := x
  have hz : inflatedSeparator (encode [(k, s)] ++ List.replicate i Letter.zero) = 0 := by
    apply coefficient_eq_zero_of_depth_lt_two
    simp [encode, encodeFrom, List.map_append, List.filter_append, eraseSign]
  simp [hz]

private theorem harmonicPrimitive_mixedBracket : HarmonicPrimitive (harmonicProject mixedBracket) := by
  have hp := harmonicPrimitive_inflate_binaryP
  have bp := boundaryDataOfHomogeneous binaryP_homogeneous.inflate
    (by simp [zeroDerivative_inflate, binaryP_zeroDerivative])
    hp 1 (by norm_num)
    (by simp [reverseWords_inflate, binaryP_reverse])
    (Or.inr inflate_binaryP_no_singletons)
  let g := coloredG + (8 / 3 : ℚ) • b ^ 3
  have hb : WordHomogeneous 3 (b ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      ((wordHomogeneous_letter (R := ℚ) (Letter.sign false)).mul
        (wordHomogeneous_letter (R := ℚ) (Letter.sign false))).mul
        (wordHomogeneous_letter (R := ℚ) (Letter.sign false))
  have hg := harmonicPrimitive_coloredCorrection
  have bg := boundaryDataOfHomogeneous (coloredG_homogeneous.add (hb.smul _))
    (f := g) (by simp [g, pow_succ, zeroDerivative_mul, coloredG_zeroDerivative])
    hg (-1) (by norm_num)
    (by simp [g, pow_succ, reverseWords_mul, coloredG_reverse, mul_assoc, add_comm])
    (Or.inl rfl)
  have hpc := harmonicAction_isCoderivation_of_harmonicDer hp bp.harmonicDer_isCoderivation
  have hgc := harmonicAction_isCoderivation_of_harmonicDer hg bg.harmonicDer_isCoderivation
  exact harmonicPrimitive_bracket_of_correctedActions _ _ 0 (8 / 3) 8 3 (by simpa using hpc) hgc

private theorem includePositive_monomial (w : Word) :
    includePositive (monomial (R := ℚ) w) =
      if Letter.sign true ∈ w then 0 else monomial w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [monomial_cons, map_mul, ih]
    cases x with
    | zero => by_cases hw : Letter.sign true ∈ w <;> simp [hw]
    | sign s => cases s <;> by_cases hw : Letter.sign true ∈ w <;> simp [hw]

private theorem wordCoefficient_includePositive (w : Word) (p : IntegralAlgebra ℚ) :
    wordCoefficient w (includePositive p) =
      if Letter.sign true ∈ w then 0 else wordCoefficient w p := by
  induction p using induction_words with
  | hzero => simp
  | hadd p q hp hq => simp only [map_add, hp, hq]; split <;> simp
  | hsmul r p hp => simp only [map_smul, hp]; split <;> simp
  | hword v =>
    rw [includePositive_monomial]
    by_cases h : w = v
    · subst v
      by_cases hw : Letter.sign true ∈ w <;> simp [hw]
    · by_cases hv : Letter.sign true ∈ v <;> simp [hv, h, ite_self]

private theorem includePositive_binaryP : includePositive binaryP = binaryP := by
  apply wordCoefficient_ext
  intro w
  rw [wordCoefficient_includePositive, wordCoefficient_binaryP, binaryPCoefficient]
  split <;> rfl

private theorem includePositive_binaryA : includePositive binaryA = binaryA := by
  simp [binaryA, cubicFirstTerm, cubicSecondTerm, cubicCommutator, commutator, map_add, map_mul, map_sub]

private theorem includePositive_coloredG : includePositive coloredG = (8 : ℚ) • binaryA := by
  simp [coloredG, binaryA, cubicFirstTerm, cubicSecondTerm, cubicCommutator, commutator, map_sub, map_mul, map_add, smul_add]

private theorem bracket_smul_right (p q : IntegralAlgebra ℚ) (r : ℚ) :
    bracket p (r • q) = r • bracket p q := by
  have hd : der (r • q) = r • der q := by
    apply freeDerivation_ext (der_mul _)
    · intro a b
      simp only [LinearMap.smul_apply, der_mul, smul_add, smul_mul_assoc, mul_smul_comm]
    · intro x
      cases x with
      | zero => simp
      | sign s => simp [smul_sub, smul_mul_assoc, mul_smul_comm]
  simp [bracket, hd, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]

private theorem inflate_mixedBracket : inflate mixedBracket = (8 : ℚ) • inflate binaryBracket := by
  rw [← inflate_includePositive mixedBracket, mixedBracket, includePositive_bracket,
    includePositive_inflate, includePositive_binaryP, includePositive_coloredG,
    bracket_smul_right, map_smul, binaryBracket]

private theorem harmonicPrimitive_inflatedBinaryBracket :
    HarmonicPrimitive (harmonicProject (inflate binaryBracket)) := by
  have h := harmonicPrimitive_mixedBracket.inflate
  rw [← harmonicProject_inflate, inflate_mixedBracket, map_smul] at h
  simpa only [smul_smul, show (1 / 8 : ℚ) * 8 = 1 by norm_num, one_smul] using h.smul (1 / 8 : ℚ)

theorem separatorPolynomial_harmonicPrimitive :
    HarmonicPrimitive (harmonicProject separatorPolynomial) := by
  have h := (harmonicPrimitive_mixedBracket.smul (2047 : ℚ)).sub
    (harmonicPrimitive_inflatedBinaryBracket.smul (2040 : ℚ))
  simpa only [separatorPolynomial, map_sub, map_smul] using h

end Ihara

theorem weightEleven_shuffle_vanishes_structural (u v : Word) (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffle u v).map weightElevenCoefficient).sum = 0 := by
  have h := (Ihara.shufflePrimitive_iff _).mp Ihara.separatorPolynomial_shufflePrimitive
  have hz := h.2 u v hu hv
  simp only [Ihara.wordCoefficient_separatorPolynomial, Ihara.sum_int_coefficients] at hz
  exact_mod_cast hz

theorem weightEleven_stuffle_vanishes_structural (u v : List Block) (hu : u ≠ []) (hv : v ≠ []) :
    (((stuffle u v).map encode).map weightElevenCoefficient).sum = 0 := by
  rw [List.map_map]
  change ((stuffle u v).map fun w => weightElevenCoefficient (encode w)).sum = 0
  have h := (Ihara.harmonicPrimitive_iff _).mp Ihara.separatorPolynomial_harmonicPrimitive
  have hz := h.2 u v hu hv
  simp only [Ihara.coeff_projection, Ihara.wordCoefficient_separatorPolynomial,
    Ihara.sum_int_coefficients] at hz
  exact_mod_cast hz

end Zlobin2
