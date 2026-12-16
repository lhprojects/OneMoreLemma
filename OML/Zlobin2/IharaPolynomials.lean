import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import OML.Zlobin2.IharaShuffle
import OML.Zlobin2.IharaHomogeneous
import OML.Zlobin2.IharaCoefficients

namespace Zlobin2
namespace Ihara

private abbrev a : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ Letter.zero
private abbrev b : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ (Letter.sign false)
private abbrev c : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ (Letter.sign true)

def commutator (f g : IntegralAlgebra ℚ) : IntegralAlgebra ℚ := f * g - g * f

def cubicCommutator : IntegralAlgebra ℚ := commutator a b
def cubicFirstTerm : IntegralAlgebra ℚ := commutator a cubicCommutator
def cubicSecondTerm : IntegralAlgebra ℚ := commutator cubicCommutator b

/-- The level-one degree-three input in the integral alphabet. -/
def binaryA : IntegralAlgebra ℚ := cubicFirstTerm + cubicSecondTerm

/-- The level-two degree-three input of manuscript equation (23). -/
def coloredG : IntegralAlgebra ℚ :=
  let ac := commutator a c
  let cb := commutator c b
  (8 : ℚ) • cubicFirstTerm + (8 : ℚ) • cubicSecondTerm - (6 : ℚ) • commutator a ac + commutator ac c -
    (13 : ℚ) • commutator a cb - (5 : ℚ) • commutator cubicCommutator c + commutator c cb - (7 : ℚ) • commutator cb b

/-- Substitute the sum of the signed letters for the binary nonzero letter. -/
def inflate : IntegralAlgebra ℚ →ₐ[ℚ] IntegralAlgebra ℚ :=
  FreeAlgebra.lift ℚ fun x => match x with
    | .zero => a
    | .sign false => b + c
    | .sign true => 0

private theorem supportedPolynomial_coeff (n : ℕ) (f : Word → ℚ)
    (hf : ∀ w, w.length ≠ n → f w = 0) (w : Word) :
    wordCoefficient w (homogeneousPolynomial n f) = f w := by
  rw [wordCoefficient_homogeneousPolynomial]
  split
  · rfl
  · rename_i hn
    exact (hf w hn).symm

def binaryPCoefficient (w : Word) : ℚ :=
  if Letter.sign true ∈ w then 0 else (coefficient (w.map eraseSign) : ℚ)

private theorem binaryPCoefficient_supported (w : Word) (hw : w.length ≠ 8) :
    binaryPCoefficient w = 0 := by
  have hzero : coefficient (w.map eraseSign) = 0 := by
    simp only [coefficient, List.length_map, hw, ite_false]
  simp only [binaryPCoefficient, hzero, Int.cast_zero, ite_self]

private theorem binaryP_exists :
    ∃ p : IntegralAlgebra ℚ, ∀ w, wordCoefficient w p = binaryPCoefficient w :=
  ⟨homogeneousPolynomial 8 binaryPCoefficient,
    supportedPolynomial_coeff 8 binaryPCoefficient binaryPCoefficient_supported⟩

/-- The weight-eight separator already verified in the binary alphabet,
embedded in the integral alphabet with zero coefficients on negative words. -/
noncomputable def binaryP : IntegralAlgebra ℚ := Classical.choose binaryP_exists

theorem wordCoefficient_binaryP (w : Word) :
    wordCoefficient w binaryP = binaryPCoefficient w :=
  Classical.choose_spec binaryP_exists w

noncomputable def mixedBracket : IntegralAlgebra ℚ := bracket (inflate binaryP) coloredG

noncomputable def binaryBracket : IntegralAlgebra ℚ := bracket binaryP binaryA

/-- The integral polynomial used in the published-conjecture counterexample. -/
noncomputable def separatorPolynomial : IntegralAlgebra ℚ :=
  (2047 : ℚ) • mixedBracket - (2040 : ℚ) • inflate binaryBracket

private theorem primitive_comm {p q : IntegralAlgebra ℚ} (hp : ShufflePrimitive p)
    (hq : ShufflePrimitive q) : ShufflePrimitive (commutator p q) := hp.commutator hq

private theorem primitive_m : ShufflePrimitive cubicCommutator :=
  primitive_comm (shufflePrimitive_letter _) (shufflePrimitive_letter _)

private theorem primitive_u : ShufflePrimitive cubicFirstTerm := primitive_comm (shufflePrimitive_letter _) primitive_m

private theorem primitive_v : ShufflePrimitive cubicSecondTerm := primitive_comm primitive_m (shufflePrimitive_letter _)

theorem binaryA_shufflePrimitive : ShufflePrimitive binaryA := primitive_u.add primitive_v

theorem coloredG_shufflePrimitive : ShufflePrimitive coloredG := by
  have ha := shufflePrimitive_letter (R := ℚ) Letter.zero
  have hb := shufflePrimitive_letter (R := ℚ) (Letter.sign false)
  have hc := shufflePrimitive_letter (R := ℚ) (Letter.sign true)
  have ac := primitive_comm ha hc
  have cb := primitive_comm hc hb
  exact (((((((primitive_u.smul 8).add (primitive_v.smul 8)).sub
    ((primitive_comm ha ac).smul 6)).add (primitive_comm ac hc)).sub
    ((primitive_comm ha cb).smul 13)).sub ((primitive_comm primitive_m hc).smul 5)).add
    (primitive_comm hc cb)).sub ((primitive_comm cb hb).smul 7)

theorem ShufflePrimitive.inflate {p : IntegralAlgebra ℚ} (hp : ShufflePrimitive p) :
    ShufflePrimitive (Ihara.inflate p) := by
  apply hp.map Ihara.inflate
  intro x
  cases x with
  | zero =>
    rw [Ihara.inflate, FreeAlgebra.lift_ι_apply]
    exact shufflePrimitive_letter _
  | sign s =>
    cases s
    · rw [Ihara.inflate, FreeAlgebra.lift_ι_apply]
      exact (shufflePrimitive_letter _).add (shufflePrimitive_letter _)
    · rw [Ihara.inflate, FreeAlgebra.lift_ι_apply]
      simp [ShufflePrimitive]

private theorem mem_of_shuffle (l : Letter) (u v w : Word) (hw : w ∈ shuffle u v) :
    l ∈ w ↔ l ∈ u ∨ l ∈ v := by
  cases u with
  | nil =>
    have he : w = v := by simpa [shuffle, products.eq_1] using hw
    simp [he]
  | cons a u =>
    cases v with
    | nil =>
      simp [products_nil_right] at hw
      simp [hw]
    | cons b v =>
      simp only [shuffle, products_cons, mergedTerms, List.append_nil, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · simp only [List.mem_cons, mem_of_shuffle l u (b :: v) z hz]
        tauto
      · simp only [List.mem_cons, mem_of_shuffle l (a :: u) v z hz]
        tauto
termination_by u.length + v.length

theorem binaryP_shufflePrimitive : ShufflePrimitive binaryP := by
  apply (shufflePrimitive_iff binaryP).mpr
  refine ⟨?_, ?_⟩
  · rw [wordCoefficient_binaryP, binaryPCoefficient]
    rw [ite_eq_right (by simp)]
    exact Int.cast_zero
  · intro u v hu hv
    by_cases h : Letter.sign true ∈ u ∨ Letter.sign true ∈ v
    · apply List.sum_eq_zero
      intro r hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      simp [wordCoefficient_binaryP, binaryPCoefficient, (mem_of_shuffle _ _ _ _ hw).mpr h]
    · have hmap : ((shuffle u v).map fun w => wordCoefficient w binaryP) =
          (shuffle u v).map (fun w => (coefficient (w.map eraseSign) : ℚ)) := by
        apply List.map_congr_left
        intro w hw
        simp [wordCoefficient_binaryP, binaryPCoefficient, show ¬Letter.sign true ∈ w from fun hw' =>
          h ((mem_of_shuffle _ _ _ _ hw).mp hw')]
      rw [hmap, sum_int_coefficients]
      change (((shuffle u v).map (coefficient ∘ List.map eraseSign)).sum : ℚ) = 0
      rw [← List.map_map, erase_shuffle]
      exact_mod_cast sum_shuffle (u.map eraseSign) (v.map eraseSign) (by simpa using hu) (by simpa using hv)

private theorem mixedBracket_shufflePrimitive : ShufflePrimitive mixedBracket := by
  have he : bracket (inflate binaryP) coloredG = mixedBracket := rfl
  exact he ▸ binaryP_shufflePrimitive.inflate.bracket coloredG_shufflePrimitive

private theorem binaryBracket_shufflePrimitive : ShufflePrimitive binaryBracket := by
  have he : bracket binaryP binaryA = binaryBracket := rfl
  exact he ▸ binaryP_shufflePrimitive.bracket binaryA_shufflePrimitive

/-- Primitivity of the shuffle coproduct for the separator follows from the
two Ihara brackets and substitution. -/
theorem separatorPolynomial_shufflePrimitive : ShufflePrimitive separatorPolynomial := by
  have he : (2047 : ℚ) • mixedBracket - (2040 : ℚ) • inflate binaryBracket = separatorPolynomial := rfl
  exact he ▸ (mixedBracket_shufflePrimitive.smul 2047).sub
    (binaryBracket_shufflePrimitive.inflate.smul 2040)

theorem homogeneous_commutator {p q : IntegralAlgebra ℚ} {m n : ℕ}
    (hp : WordHomogeneous m p) (hq : WordHomogeneous n q) : WordHomogeneous (m + n) (commutator p q) :=
  (hp.mul hq).sub (by simpa only [Nat.add_comm n m] using hq.mul hp)

private theorem homogeneous_m : WordHomogeneous 2 cubicCommutator :=
  homogeneous_commutator (wordHomogeneous_letter _) (wordHomogeneous_letter _)

private theorem homogeneous_u : WordHomogeneous 3 cubicFirstTerm :=
  homogeneous_commutator (wordHomogeneous_letter _) homogeneous_m

private theorem homogeneous_v : WordHomogeneous 3 cubicSecondTerm :=
  homogeneous_commutator homogeneous_m (wordHomogeneous_letter _)

theorem binaryA_homogeneous : WordHomogeneous 3 binaryA := homogeneous_u.add homogeneous_v

theorem coloredG_homogeneous : WordHomogeneous 3 coloredG := by
  have ha := wordHomogeneous_letter (R := ℚ) Letter.zero
  have hb := wordHomogeneous_letter (R := ℚ) (Letter.sign false)
  have hc := wordHomogeneous_letter (R := ℚ) (Letter.sign true)
  have ac := homogeneous_commutator ha hc
  have cb := homogeneous_commutator hc hb
  exact (((((((homogeneous_u.smul 8).add (homogeneous_v.smul 8)).sub
    ((homogeneous_commutator ha ac).smul 6)).add (homogeneous_commutator ac hc)).sub
    ((homogeneous_commutator ha cb).smul 13)).sub
    ((homogeneous_commutator homogeneous_m hc).smul 5)).add (homogeneous_commutator hc cb)).sub
    ((homogeneous_commutator cb hb).smul 7)

theorem binaryP_homogeneous : WordHomogeneous 8 binaryP := by
  intro w hw
  exact (wordCoefficient_binaryP w).trans (binaryPCoefficient_supported w hw)

private theorem inflate_letter_homogeneous (x : Letter) : WordHomogeneous 1 (inflate (FreeAlgebra.ι ℚ x)) := by
  intro w hw
  rw [inflate, FreeAlgebra.lift_ι_apply]
  cases x with
  | zero => exact wordHomogeneous_letter _ w hw
  | sign c =>
    cases c
    · exact ((wordHomogeneous_letter _).add (wordHomogeneous_letter _)) w hw
    · simp

private theorem inflate_monomial_homogeneous (w : Word) : WordHomogeneous w.length (inflate (monomial w)) := by
  induction w with
  | nil =>
    rw [monomial_nil, map_one]
    exact wordHomogeneous_monomial (R := ℚ) ([] : Word)
  | cons x w ih =>
    rw [monomial_cons, map_mul, List.length_cons]
    simpa only [Nat.add_comm 1 w.length] using (inflate_letter_homogeneous x).mul ih

theorem WordHomogeneous.inflate {p : IntegralAlgebra ℚ} {n : ℕ} (hp : WordHomogeneous n p) :
    WordHomogeneous n (Ihara.inflate p) := by
  intro w hw
  rw [← homogeneousPolynomial_eq hp]
  simp only [homogeneousPolynomial, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro u hu
  have h := inflate_monomial_homogeneous u
  rw [mem_wordsOfLength.mp hu] at h
  rw [h w hw, smul_zero]

theorem coloredG_zeroDerivative : zeroDerivative coloredG = 0 := by
  simp [coloredG, cubicFirstTerm, cubicSecondTerm, cubicCommutator, commutator, zeroDerivative_mul]

theorem binaryP_zeroDerivative : zeroDerivative binaryP = 0 :=
  binaryP_shufflePrimitive.zeroDerivative_eq_zero (binaryP_homogeneous _ (by decide))

theorem zeroDerivative_inflate (p : IntegralAlgebra ℚ) : zeroDerivative (inflate p) = inflate (zeroDerivative p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => cases x with
    | zero => simp [inflate]
    | sign c => cases c <;> simp [inflate]
  | mul p q hp hq => simp only [map_mul, zeroDerivative_mul, hp, hq, map_add]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem reverse_commutator (p q : IntegralAlgebra ℚ) :
    reverseWords (commutator p q) = -commutator (reverseWords p) (reverseWords q) := by
  simp only [commutator, map_sub, reverseWords_mul]
  abel

theorem coloredG_reverse : reverseWords coloredG = coloredG := by
  simp only [coloredG, cubicFirstTerm, cubicSecondTerm, cubicCommutator, reverse_commutator, map_add, map_sub, reverseWords_generator, map_smul]
  unfold commutator
  noncomm_ring

private theorem binaryPCoefficient_reverse (w : Word) :
    binaryPCoefficient w.reverse = -binaryPCoefficient w := by
  by_cases hw : Letter.sign true ∈ w
  · simp only [binaryPCoefficient, List.mem_reverse, hw, ite_true, neg_zero]
  · simp only [binaryPCoefficient, List.mem_reverse, hw, ite_false, List.map_reverse,
      coefficient_reverse, Int.cast_neg]

private theorem reverse_of_coefficients {p : IntegralAlgebra ℚ} {f : Word → ℚ}
    (hc : ∀ w, wordCoefficient w p = f w) (hr : ∀ w, f w.reverse = -f w) : reverseWords p = -p := by
  apply wordCoefficient_ext
  intro w
  simp only [wordCoefficient_reverseWords, map_neg, hc, hr]

theorem binaryP_reverse : reverseWords binaryP = -binaryP :=
  reverse_of_coefficients wordCoefficient_binaryP binaryPCoefficient_reverse

theorem reverseWords_inflate (p : IntegralAlgebra ℚ) : reverseWords (inflate p) = inflate (reverseWords p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => cases x with
    | zero => simp [inflate]
    | sign c => cases c <;> simp [inflate]
  | mul p q hp hq => simp only [map_mul, reverseWords_mul, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

end Ihara
end Zlobin2
