import OML.Zlobin2.IharaProjection

namespace Zlobin2
namespace Ihara

open scoped BigOperators

variable {R : Type*} [CommRing R]

private abbrev zeroLetter : IntegralAlgebra R := FreeAlgebra.ι R Letter.zero

/-- Project to a fixed total color in the signed block alphabet. -/
noncomputable def colorPart (e : Bool) : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  extendOnWords (fun w => if blockColor w = e then monomial w else 0)

/-- The integral section followed by a fixed run of zeros. -/
noncomputable def terminalZeros (i : ℕ) : HarmonicAlgebra R →ₗ[R] IntegralAlgebra R :=
  (LinearMap.mulRight R (zeroLetter ^ i)).comp integralLift

/-- The reversal of the section of a reversed block word, preceded by zeros. -/
noncomputable def initialZeros (i : ℕ) : HarmonicAlgebra R →ₗ[R] IntegralAlgebra R :=
  (LinearMap.mulLeft R (zeroLetter ^ i)).comp
    (extendOnWords (fun w => monomial (encode w.reverse).reverse))

private theorem monomial_zeros (n : ℕ) :
    monomial (R := R) (List.replicate n Letter.zero) = zeroLetter ^ n := by
  simp [monomial, List.prod_replicate]

private theorem project_terminalZeros_colorPart (p : HarmonicAlgebra R) (i n : ℕ) (e c : Bool) :
    harmonicProject ((terminalZeros i (colorPart e p) * zeroLetter ^ n) *
      FreeAlgebra.ι R (Letter.sign c)) = colorPart e p * harmonicLetter (i + n + 1) (c ^^ e) := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, smul_mul_assoc, ha]
  | hword w =>
    simp only [colorPart, extendOnWords_monomial]
    by_cases h : blockColor w = e
    · have hencode : encode (w ++ [(i + n, c ^^ e)]) =
          encode w ++ (List.replicate (i + n) .zero ++ [Letter.sign c]) := by
        change encodeFrom false (_ ++ [_]) = _
        rw [encodeFrom_append, encodeFrom]
        simp only [Bool.false_xor, h, encodeFrom]
        cases c <;> cases e <;> rfl
      have hpoly : monomial (R := R) (encode (w ++ [(i + n, c ^^ e)])) =
          monomial (encode w) * zeroLetter ^ i * zeroLetter ^ n * FreeAlgebra.ι R (Letter.sign c) := by
        simp only [hencode, monomial_append, monomial_zeros, monomial_cons, monomial_nil,
          mul_one, pow_add, mul_assoc]
      simp only [ite_eq_left h, terminalZeros, LinearMap.comp_apply, LinearMap.mulRight_apply,
        integralLift_word, harmonicLetter]
      rw [← hpoly, harmonicProject_encode, monomial_append, monomial_cons, monomial_nil, mul_one]
    · simp [h]

private theorem project_initialZeros_colorPart (p : HarmonicAlgebra R) (i n : ℕ) (e c : Bool) :
    harmonicProject ((zeroLetter ^ n * twist c (initialZeros i (colorPart e p))) *
      FreeAlgebra.ι R (Letter.sign c)) = harmonicLetter (i + n + 1) (c ^^ e) * colorPart e p := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, mul_smul_comm, smul_mul_assoc, ha]
  | hword w =>
    simp only [colorPart, extendOnWords_monomial]
    by_cases h : blockColor w = e
    · have hrev := reverse_encodeFrom c false w.reverse
      simp only [Bool.xor_false, List.reverse_reverse, blockColor_reverse, h] at hrev
      have hencode : encode ((n + i, c ^^ e) :: w) = List.replicate (n + i) .zero ++
          ((encode w.reverse).reverse.map (twistLetter c) ++ [Letter.sign c]) := by
        rw [hrev]
        simp only [encodeFrom, Bool.false_xor]
      simp only [ite_eq_left h, initialZeros, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        extendOnWords_monomial, map_mul, map_pow, twist_zeroLetter, twist_monomial, ← mul_assoc,
        ← pow_add]
      rw [← monomial_zeros, ← show monomial (R := R) [Letter.sign c] = FreeAlgebra.ι R _ by simp,
        ← monomial_append, ← monomial_append, List.append_assoc, ← hencode, harmonicProject_encode,
        monomial_cons, show n + i = i + n by omega]
      rfl
    · simp [h]

/-- The data for the generator formula and the boundary cancellation in
Racinet §§4.3.4–4.3.9. The two polynomial identities record the trailing
and reversed leading decompositions of the corrected integral input. -/
structure BoundaryExpansion (f : IntegralAlgebra R) where
  bound : ℕ
  left : ℕ → Bool → HarmonicAlgebra R
  right : ℕ → Bool → HarmonicAlgebra R
  leftColor : ∀ i c, colorPart c (left i c) = left i c
  rightColor : ∀ i c, colorPart c (right i c) = right i c
  leftPrimitive : ∀ i < bound, ∀ c, HarmonicPrimitive (left i c)
  rightPrimitive : ∀ i < bound, ∀ c, HarmonicPrimitive (right i c)
  terminalExpansion : f = ∑ i ∈ Finset.range bound, ∑ c : Bool, terminalZeros i (left i c)
  initialExpansion : f = -(∑ i ∈ Finset.range bound, ∑ c : Bool, initialZeros i (right i c))

structure BoundaryData (f : IntegralAlgebra R) extends BoundaryExpansion f where
  atZero : ∀ c, (∑ i ∈ Finset.range bound, signedBoundary left right i i c) = 0
  belowZero : ∀ j c,
    (∑ i ∈ Finset.range bound, if j < i then signedBoundary left right i (i - 1 - j) c else 0) = 0

theorem BoundaryExpansion.harmonicDer_letter {f : IntegralAlgebra R} (data : BoundaryExpansion f)
    (n : ℕ) (c : Bool) :
    harmonicDer f (harmonicLetter (n + 1) c) =
      ∑ i ∈ Finset.range data.bound, signedBoundary data.left data.right i (i + (n + 1)) c := by
  rw [Ihara.harmonicDer_letter, map_sub]
  have ht : harmonicProject (f * (zeroLetter ^ n * FreeAlgebra.ι R (Letter.sign c))) =
      ∑ i ∈ Finset.range data.bound, ∑ e : Bool,
        data.left i e * harmonicLetter (i + (n + 1)) (c ^^ e) := by
    conv_lhs => rw [data.terminalExpansion, ← mul_assoc]
    simp only [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro e _
    simpa only [data.leftColor i e, Nat.add_assoc] using
      project_terminalZeros_colorPart (data.left i e) i n e c
  have hi : harmonicProject ((zeroLetter ^ n * twist c f) * FreeAlgebra.ι R (Letter.sign c)) =
      -(∑ i ∈ Finset.range data.bound, ∑ e : Bool,
        harmonicLetter (i + (n + 1)) (c ^^ e) * data.right i e) := by
    conv_lhs => rw [data.initialExpansion, map_neg, mul_neg, neg_mul, map_neg]
    congr 1
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro e _
    simpa only [data.rightColor i e, Nat.add_assoc] using
      project_initialZeros_colorPart (data.right i e) i n e c
  rw [ht, hi, sub_neg_eq_add]
  simp only [signedBoundary, boundaryTerm, Finset.sum_add_distrib]

theorem BoundaryData.harmonicDer_isCoderivation {f : IntegralAlgebra R} (data : BoundaryData f) :
    IsCoderivation harmonicComul.toLinearMap (harmonicDer f) := by
  apply shiftedBoundary_isCoderivation (harmonicDer_leibniz f)
    data.bound data.left data.right data.leftPrimitive data.rightPrimitive _ data.belowZero
  intro n c
  cases n with
  | zero =>
    simp only [Nat.add_zero, data.atZero]
    cases c <;> simp [harmonicLetter, harmonicDer]
  | succ n => exact data.toBoundaryExpansion.harmonicDer_letter n c

end Ihara
end Zlobin2
