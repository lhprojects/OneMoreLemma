import OML.Zlobin2.IharaInflation
import OML.Zlobin2.WeightElevenCoefficients

namespace Zlobin2
namespace Ihara

open scoped BigOperators

private theorem coe_coefficientLetter {R : Type*} [Ring R] (x : Letter) (w : Word) :
    (if w = [x] then (1 : R) else 0) = (coefficientLetter x w : R) := by
  by_cases h : w = [x]
  · simp only [coefficientLetter, h, ite_true, Int.cast_one]
  · simp only [coefficientLetter, h, ite_false, Int.cast_zero]

private theorem coeff_letter (x : Letter) (w : Word) :
    wordCoefficient w (FreeAlgebra.ι ℚ x) = (coefficientLetter x w : ℚ) := by
  have he := (wordCoefficient_monomial (R := ℚ) w [x]).trans
    (coe_coefficientLetter (R := ℚ) x w)
  simpa only [monomial_cons, monomial_nil, mul_one] using he

private theorem coeff_commutator (m n : ℕ) {p q : IntegralAlgebra ℚ}
    (hp : WordHomogeneous m p) (hq : WordHomogeneous n q)
    {f g : WordCoefficient}
    (hf : ∀ w, wordCoefficient w p = (f w : ℚ))
    (hg : ∀ w, wordCoefficient w q = (g w : ℚ)) (w : Word) :
    wordCoefficient w (commutator p q) = (bracketCoefficient m n f g w : ℚ) := by
  simp only [commutator, map_sub, hp.wordCoefficient_mul, hq.wordCoefficient_mul, hf, hg,
    bracketCoefficient, concatCoefficient, Int.cast_sub, Int.cast_mul]

private abbrev letter (x : Letter) : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ x

private theorem coeff_commutator_letters (x y : Letter) :
    ∀ w, wordCoefficient w (commutator (letter x) (letter y)) =
      (bracketCoefficient 1 1 (coefficientLetter x) (coefficientLetter y) w : ℚ) :=
  coeff_commutator 1 1 (wordHomogeneous_letter _) (wordHomogeneous_letter _)
    (coeff_letter _) (coeff_letter _)

private theorem coeff_commutator_letter_left (x y z : Letter) :
    ∀ w, wordCoefficient w (commutator (letter x) (commutator (letter y) (letter z))) =
      (bracketCoefficient 1 2 (coefficientLetter x)
        (bracketCoefficient 1 1 (coefficientLetter y) (coefficientLetter z)) w : ℚ) :=
  coeff_commutator 1 2 (wordHomogeneous_letter _)
    (homogeneous_commutator (wordHomogeneous_letter _) (wordHomogeneous_letter _))
    (coeff_letter _) (coeff_commutator_letters _ _)

private theorem coeff_commutator_letter_right (x y z : Letter) :
    ∀ w, wordCoefficient w (commutator (commutator (letter x) (letter y)) (letter z)) =
      (bracketCoefficient 2 1 (bracketCoefficient 1 1 (coefficientLetter x) (coefficientLetter y))
        (coefficientLetter z) w : ℚ) :=
  coeff_commutator 2 1
    (homogeneous_commutator (wordHomogeneous_letter _) (wordHomogeneous_letter _))
    (wordHomogeneous_letter _) (coeff_commutator_letters _ _) (coeff_letter _)

theorem wordCoefficient_binaryA (w : Word) :
    wordCoefficient w binaryA = (zhaoBinaryCubic w : ℚ) := by
  change wordCoefficient w
    (commutator (letter .zero) (commutator (letter .zero) (letter (.sign false))) +
      commutator (commutator (letter .zero) (letter (.sign false))) (letter (.sign false))) = _
  simp only [map_add, coeff_commutator_letter_left, coeff_commutator_letter_right,
    zhaoBinaryCubic, Int.cast_add]
  rfl

theorem wordCoefficient_coloredG (w : Word) :
    wordCoefficient w coloredG = (zhaoCubic w : ℚ) := by
  unfold coloredG cubicFirstTerm cubicSecondTerm cubicCommutator
  simp only [map_add, map_sub, map_smul, smul_eq_mul,
    zhaoCubic, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    coeff_commutator_letter_left, coeff_commutator_letter_right]
  rfl

private theorem representative_cons (x : Letter) (w : Word) :
    zhaoBinaryRepresentative ((x :: w).map eraseSign) =
      (if eraseSign x then Letter.sign false else Letter.zero) ::
        zhaoBinaryRepresentative (w.map eraseSign) := rfl

theorem wordCoefficient_inflate (w : Word) (p : IntegralAlgebra ℚ) :
    wordCoefficient w (inflate p) =
      wordCoefficient (zhaoBinaryRepresentative (w.map eraseSign)) p := by
  induction p using induction_words generalizing w with
  | hzero => simp
  | hadd p q hp hq => simp [hp, hq]
  | hsmul r p hp => simp [hp]
  | hword v =>
    induction v generalizing w with
    | nil =>
      rw [monomial_nil, map_one]
      cases w <;> simp [zhaoBinaryRepresentative]
    | cons x v ih =>
      rw [monomial_cons, map_mul]
      cases w with
      | nil =>
        cases x with
        | zero => simp [wordCoefficient_ι_mul_nil, zhaoBinaryRepresentative]
        | sign t => cases t <;> simp [add_mul, wordCoefficient_ι_mul_nil, zhaoBinaryRepresentative]
      | cons y w =>
        rw [representative_cons]
        cases x with
        | zero => cases y with
          | zero => simpa [wordCoefficient_ι_mul_cons, eraseSign] using ih w
          | sign t => simp [wordCoefficient_ι_mul_cons, eraseSign]
        | sign s =>
          cases s <;> cases y <;> simp [add_mul, wordCoefficient_ι_mul_cons, eraseSign, ih]
          rename_i t
          cases t <;> simp

private theorem representative_erase (w : BinaryWord) :
    (zhaoBinaryRepresentative w).map eraseSign = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s
    · change false :: (zhaoBinaryRepresentative w).map eraseSign = false :: w
      rw [ih]
    · change true :: (zhaoBinaryRepresentative w).map eraseSign = true :: w
      rw [ih]

private theorem representative_no_neg (w : BinaryWord) :
    Letter.sign true ∉ zhaoBinaryRepresentative w := by
  induction w with
  | nil => simp [zhaoBinaryRepresentative]
  | cons s w ih =>
    cases s
    · change Letter.sign true ∉ Letter.zero :: zhaoBinaryRepresentative w
      simp [ih]
    · change Letter.sign true ∉ Letter.sign false :: zhaoBinaryRepresentative w
      simp [ih]

theorem wordCoefficient_inflate_binaryP (w : Word) :
    wordCoefficient w (inflate binaryP) = (inflatedSeparator w : ℚ) := by
  simp [wordCoefficient_inflate, wordCoefficient_binaryP, binaryPCoefficient, representative_no_neg,
    representative_erase, inflatedSeparator]

private theorem sum_range_eq_list (n : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.range n, f j) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private theorem coeff_der {m n : ℕ} {p q : IntegralAlgebra ℚ}
    (hp : WordHomogeneous m p) (hq : WordHomogeneous n q)
    {f g : WordCoefficient}
    (hf : ∀ w, wordCoefficient w p = (f w : ℚ))
    (hg : ∀ w, wordCoefficient w q = (g w : ℚ))
    (w : Word) (hw : w.length = m + n) :
    wordCoefficient w (der p q) = (derivativeCoefficient m n f g w : ℚ) := by
  rw [wordCoefficient_der hp hq w hw]
  unfold derivativeCoefficient
  rw [← sum_int_coefficients, ← sum_range_eq_list]
  apply Finset.sum_congr rfl
  intro j hj
  change (∑ x ∈ ({Letter.zero, Letter.sign false, Letter.sign true} : Finset Letter), _) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  let v := (w.drop j).take (m + 1)
  have ht (s : Bool) : wordCoefficient v (der p (FreeAlgebra.ι ℚ (Letter.sign s))) =
      (bracketCoefficient 1 m (coefficientLetter (Letter.sign s))
        (fun u => f (u.map (twistLetter s))) v : ℚ) := by
    rw [der_signLetter]
    exact coeff_commutator 1 m (wordHomogeneous_letter _) (hp.twist s)
      (coeff_letter _) (fun u => by rw [wordCoefficient_twist, hf]) v
  have he : twistLetter true = swapSigns := by
    funext x
    cases x with
    | zero => rfl
    | sign s => cases s <;> rfl
  have hid : twistLetter false = id := by
    funext x
    cases x with
    | zero => rfl
    | sign s => cases s <;> rfl
  dsimp only [v] at ht
  simp only [der_zeroLetter, map_zero, mul_zero, zero_add, hg, ht, he, hid, List.map_id,
    derivativeAt, Int.cast_add, Int.cast_mul]
  rfl

theorem coeff_ihara {m n : ℕ} {p q : IntegralAlgebra ℚ}
    (hp : WordHomogeneous m p) (hq : WordHomogeneous n q)
    {f g : WordCoefficient}
    (hf : ∀ w, wordCoefficient w p = (f w : ℚ))
    (hg : ∀ w, wordCoefficient w q = (g w : ℚ))
    (w : Word) (hw : w.length = m + n) :
    wordCoefficient w (bracket p q) = (iharaCoefficient m n f g w : ℚ) := by
  change wordCoefficient w (commutator p q + der p q - der q p) = _
  simp only [iharaCoefficient, map_add, map_sub,
    coeff_commutator m n hp hq hf hg, coeff_der hp hq hf hg w hw,
    coeff_der hq hp hg hf w (by omega), Int.cast_add, Int.cast_sub]

private theorem binaryBracket_homogeneous : WordHomogeneous 11 binaryBracket := by
  have he : bracket binaryP binaryA = binaryBracket := rfl
  exact he ▸ binaryP_homogeneous.bracket binaryA_homogeneous

private theorem mixedBracket_homogeneous : WordHomogeneous 11 mixedBracket := by
  have he : bracket (inflate binaryP) coloredG = mixedBracket := rfl
  exact he ▸ binaryP_homogeneous.inflate.bracket coloredG_homogeneous

private theorem separatorPolynomial_homogeneous : WordHomogeneous 11 separatorPolynomial := by
  have he : (2047 : ℚ) • mixedBracket - (2040 : ℚ) • inflate binaryBracket = separatorPolynomial := rfl
  exact he ▸ (mixedBracket_homogeneous.smul 2047).sub (binaryBracket_homogeneous.inflate.smul 2040)

private theorem binaryP_intCoefficient (w : Word) :
    wordCoefficient w binaryP = (binarySeparator w : ℚ) := by
  rw [wordCoefficient_binaryP]
  by_cases h : Letter.sign true ∈ w
  · simp only [binaryPCoefficient, binarySeparator, WeightElevenAlphabet.c, h, ite_true, Int.cast_zero]
  · simp only [binaryPCoefficient, binarySeparator, WeightElevenAlphabet.c, h, ite_false]

private theorem mixedBracket_coeff (w : Word) (hw : w.length = 11) :
    wordCoefficient w mixedBracket = (weightElevenMixed w : ℚ) := by
  have he : mixedBracket = bracket (inflate binaryP) coloredG := rfl
  exact (congrArg (wordCoefficient w) he).trans
    (coeff_ihara binaryP_homogeneous.inflate coloredG_homogeneous wordCoefficient_inflate_binaryP
      wordCoefficient_coloredG w hw)

private theorem binaryBracket_coeff (v : Word) (hv : v.length = 11) :
    wordCoefficient v binaryBracket = (iharaCoefficient 8 3 binarySeparator zhaoBinaryCubic v : ℚ) := by
  have he : binaryBracket = bracket binaryP binaryA := rfl
  exact (congrArg (wordCoefficient v) he).trans
    (coeff_ihara binaryP_homogeneous binaryA_homogeneous binaryP_intCoefficient
      wordCoefficient_binaryA v hv)

private theorem inflatedBinaryBracket_coeff (w : Word) (hw : w.length = 11) :
    wordCoefficient w (inflate binaryBracket) = (weightElevenCorrection w : ℚ) := by
  let v := zhaoBinaryRepresentative (w.map eraseSign)
  have hv : v.length = 11 := by simpa only [v, zhaoBinaryRepresentative, List.length_map] using hw
  have hi : iharaCoefficient 8 3 binarySeparator zhaoBinaryCubic v = weightElevenCorrection w := rfl
  calc
    wordCoefficient w (inflate binaryBracket) = wordCoefficient v binaryBracket :=
      wordCoefficient_inflate w binaryBracket
    _ = (iharaCoefficient 8 3 binarySeparator zhaoBinaryCubic v : ℚ) := binaryBracket_coeff v hv
    _ = (weightElevenCorrection w : ℚ) := congrArg (Int.cast : ℤ → ℚ) hi

private theorem cast_linear_combination (x y : ℤ) :
    (2047 : ℚ) • (x : ℚ) - (2040 : ℚ) • (y : ℚ) = ((2047 * x - 2040 * y : ℤ) : ℚ) := by
  simp only [smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

theorem wordCoefficient_separatorPolynomial (w : Word) :
    wordCoefficient w separatorPolynomial = (weightElevenCoefficient w : ℚ) := by
  by_cases hw : w.length = 11
  · have he : separatorPolynomial = (2047 : ℚ) • mixedBracket - (2040 : ℚ) • inflate binaryBracket := rfl
    have hc : weightElevenCoefficient w = 2047 * weightElevenMixed w - 2040 * weightElevenCorrection w := by
      unfold weightElevenCoefficient
      exact ite_eq_left hw
    calc
      wordCoefficient w separatorPolynomial =
          wordCoefficient w ((2047 : ℚ) • mixedBracket - (2040 : ℚ) • inflate binaryBracket) :=
        congrArg (wordCoefficient w) he
      _ = (2047 : ℚ) • (weightElevenMixed w : ℚ) - (2040 : ℚ) • (weightElevenCorrection w : ℚ) := by
        simp only [map_sub, map_smul, mixedBracket_coeff w hw, inflatedBinaryBracket_coeff w hw]
      _ = ((2047 * weightElevenMixed w - 2040 * weightElevenCorrection w : ℤ) : ℚ) :=
        cast_linear_combination _ _
      _ = (weightElevenCoefficient w : ℚ) := congrArg (Int.cast : ℤ → ℚ) hc.symm
  · have hc : weightElevenCoefficient w = 0 := by
      unfold weightElevenCoefficient
      exact ite_eq_right hw
    exact (separatorPolynomial_homogeneous w hw).trans ((congrArg (Int.cast : ℤ → ℚ) hc).trans Int.cast_zero).symm

end Ihara
end Zlobin2
