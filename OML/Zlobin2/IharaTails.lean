import OML.Zlobin2.IharaColor
import OML.Zlobin2.IharaHomogeneous
import OML.Zlobin2.IharaCancellation

namespace Zlobin2
namespace Ihara

open scoped BigOperators

variable {R : Type*} [CommRing R]

private abbrev a : IntegralAlgebra R := FreeAlgebra.ι R Letter.zero

private def decodeTail : ℕ → Word → Option (List Block)
  | 0, w => decodeFrom false 0 w.reverse
  | i + 1, .zero :: w => decodeTail i w
  | _ + 1, _ => none

/-- Project the coefficient of a run of exactly `i` trailing zero letters. -/
noncomputable def tailPart (i : ℕ) : IntegralAlgebra R →ₗ[R] HarmonicAlgebra R :=
  extendOnWords (fun w => ((decodeTail i w.reverse).map monomial).getD 0)

@[simp] theorem tailPart_zero : (tailPart (R := R) 0) = harmonicProject := by
  apply linear_ext_words
  intro w
  simp [tailPart, harmonicProject, decodeTail]

private theorem encode_last (w : List Block) (hw : w ≠ []) :
    ∃ v, encode w = v ++ [Letter.sign (blockColor w)] := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w b _ =>
    obtain ⟨k, c⟩ := b
    refine ⟨encode w ++ List.replicate k .zero, ?_⟩
    change encodeFrom false (w ++ [(k, c)]) = _
    simp [encodeFrom_append, encodeFrom, blockColor, List.append_assoc]

private theorem decodeTail_encode (i j : ℕ) (w : List Block) :
    decodeTail i (List.replicate j .zero ++ (encode w).reverse) = if i = j then some w else none := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [decodeTail, decode_encodeFrom]
    | succ j =>
      simp only [decodeTail, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
        Nat.succ_ne_zero, eq_comm (a := 0), ite_false]
      rw [List.replicate_succ', ← List.append_assoc]
      exact decodeFrom_append_zero _ _ _
  | succ i ih =>
    cases j with
    | zero =>
      by_cases hw : w = []
      · simp [hw, decodeTail, encodeFrom]
      · obtain ⟨v, hv⟩ := encode_last w hw
        simp [hv, decodeTail]
    | succ j => simpa [List.replicate_succ, decodeTail] using ih j

theorem terminalZeros_word (j : ℕ) (w : List Block) :
    terminalZeros j (monomial (R := R) w) = monomial (encode w ++ List.replicate j .zero) := by
  rw [terminalZeros, LinearMap.comp_apply, LinearMap.mulRight_apply, integralLift_word, monomial_append]
  congr 1
  simp [monomial, List.prod_replicate]

theorem tailPart_terminalZeros (i j : ℕ) (p : HarmonicAlgebra R) :
    tailPart i (terminalZeros j p) = if i = j then p else 0 := by
  induction p using induction_words with
  | hzero => simp
  | hadd p q hp hq => simp only [map_add, hp, hq]; split <;> simp
  | hsmul r p hp => simp only [map_smul, hp]; split <;> simp
  | hword w =>
    rw [terminalZeros_word]
    by_cases h : i = j <;> simp [tailPart, List.reverse_append, List.reverse_replicate, decodeTail_encode, h]

private theorem encode_tail_decomposition (w : Word) :
    ∃ u : List Block, ∃ j : ℕ, w = encode u ++ List.replicate j .zero := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl⟩
  | append_singleton w a ih =>
    rcases word_encode_or_ends_zero (w ++ [a]) with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact ⟨u, 0, by simpa using hu⟩
    · have hlast : a = .zero := by
        simpa using congrArg List.getLast? hv
      subst a
      obtain ⟨u, j, rfl⟩ := ih
      exact ⟨u, j + 1, by simp [List.replicate_succ', List.append_assoc]⟩

theorem wordCoefficient_tailPart (i : ℕ) (u : List Block) (f : IntegralAlgebra R) :
    wordCoefficient u (tailPart i f) = wordCoefficient (encode u ++ List.replicate i .zero) f := by
  induction f using induction_words with
  | hzero => simp
  | hadd f g hf hg => simp only [map_add, hf, hg]
  | hsmul r f hf => simp only [map_smul, hf]
  | hword w =>
    obtain ⟨v, j, rfl⟩ := encode_tail_decomposition w
    rw [← terminalZeros_word, tailPart_terminalZeros, terminalZeros_word, wordCoefficient_monomial]
    by_cases h : encode u ++ List.replicate i .zero = encode v ++ List.replicate j .zero
    · have h' := congrArg (decodeTail i ∘ List.reverse) h
      simp only [Function.comp_apply, List.reverse_append, List.reverse_replicate, decodeTail_encode,
        eq_self, if_true] at h'
      by_cases hij : i = j
      · have huv : u = v := by simpa [hij] using h'
        simp [hij, huv, h]
      · simp [hij] at h'
    · rw [if_neg h]
      by_cases hij : i = j
      · have huv : u ≠ v := by intro huv; exact h (by simp [huv, hij])
        simp [hij, huv, h]
      · simp [hij, h]

theorem terminal_expansion_word (m : ℕ) (w : Word) (hw : w.length < m) :
    monomial (R := R) w = ∑ i ∈ Finset.range m, terminalZeros i (tailPart i (monomial w)) := by
  obtain ⟨u, j, rfl⟩ := encode_tail_decomposition w
  have hj : j ∈ Finset.range m := by
    simp only [List.length_append, List.length_replicate, Finset.mem_range] at hw ⊢
    omega
  rw [← terminalZeros_word, Finset.sum_eq_single_of_mem j hj]
  · rw [tailPart_terminalZeros, if_pos rfl]
  · intro i _ hij
    rw [tailPart_terminalZeros, if_neg hij, map_zero]

theorem terminal_expansion_homogeneous {f : IntegralAlgebra R} {n : ℕ}
    (hf : WordHomogeneous n f) :
    f = ∑ i ∈ Finset.range (n + 1), terminalZeros i (tailPart i f) := by
  rw [← homogeneousPolynomial_eq hf]
  unfold homogeneousPolynomial
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← Finset.smul_sum, ← terminal_expansion_word (n + 1) w]
  exact Nat.lt_succ_of_le (Nat.le_of_eq (mem_wordsOfLength.mp hw))

theorem integralLift_generator_mul (k : ℕ) (c : Bool) (p : HarmonicAlgebra R) :
    integralLift (FreeAlgebra.ι R (k, c) * p) = (a ^ k * FreeAlgebra.ι R (Letter.sign c)) *
      twist c (integralLift p) := by
  induction p using induction_words with
  | hzero => simp
  | hadd p q hp hq => simp only [mul_add, map_add, hp, hq]
  | hsmul r p hp => simp only [mul_smul_comm, map_smul, hp]
  | hword u =>
    rw [← show monomial (R := R) [(k, c)] = FreeAlgebra.ι R (k, c) by simp, ← monomial_append,
      integralLift_word, integralLift_word, twist_monomial, encodeFrom_twist]
    simp only [encodeFrom, List.cons_append, Bool.false_xor, monomial_append, monomial_cons]
    rw [show monomial (R := R) (List.replicate k Letter.zero) = a ^ k by
      simp [monomial, List.prod_replicate]]
    simp [mul_assoc]

set_option maxHeartbeats 2000000 in
theorem zeroDerivative_integralLift (p : HarmonicAlgebra R) :
    zeroDerivative (integralLift p) = integralLift (lowerHarmonicWeight p) := by
  suffices h : (zeroDerivative (R := R)).comp integralLift = integralLift.comp lowerHarmonicWeight from
    LinearMap.congr_fun h p
  apply linear_ext_words
  intro w
  simp only [LinearMap.comp_apply]
  induction w with
  | nil =>
    have hi : integralLift (1 : HarmonicAlgebra R) = 1 := integralLift_word ([] : List Block)
    simp [hi, lowerHarmonicWeight, freeDerivation_one]
  | cons b w ih =>
    obtain ⟨k, c⟩ := b
    rw [monomial_cons, integralLift_generator_mul, zeroDerivative_mul, zeroDerivative_twist, ih,
      show lowerHarmonicWeight (FreeAlgebra.ι R (k, c) * monomial w) = _ from freeDerivation_mul _ _ _,
      map_add, integralLift_generator_mul]
    congr 1
    rw [zeroDerivative_mul, zeroDerivative_signLetter, mul_zero, add_zero]
    change _ = integralLift (lowerHarmonicWeight (FreeAlgebra.ι R (k, c)) * monomial w)
    have hgen : lowerHarmonicWeight (FreeAlgebra.ι R (k, c)) = k • harmonicLetter k c :=
      freeDerivation_ι _ _
    rw [hgen, smul_mul_assoc, map_nsmul]
    cases k with
    | zero => simp
    | succ j =>
      rw [zeroDerivative_pow_succ, smul_mul_assoc, smul_mul_assoc]
      congr 1
      exact (integralLift_generator_mul j c (monomial w)).symm

private theorem zeroDerivative_terminalZeros (j : ℕ) (p : HarmonicAlgebra R) :
    zeroDerivative (terminalZeros j p) = terminalZeros j (lowerHarmonicWeight p) +
      j • terminalZeros (j - 1) p := by
  simp only [terminalZeros, LinearMap.comp_apply, LinearMap.mulRight_apply, zeroDerivative_mul,
    zeroDerivative_integralLift]
  cases j with
  | zero => simp
  | succ j =>
    have hn := map_nsmul (LinearMap.mulLeft R (integralLift p)) (j + 1) (a ^ j)
    simp only [LinearMap.mulLeft_apply] at hn
    rw [zeroDerivative_pow_succ, hn, Nat.add_sub_cancel]

/-- The recurrence in Racinet Proposition 4.2.2, stated on each tail coefficient. -/
theorem tailPart_zeroDerivative (i : ℕ) (p : IntegralAlgebra R) :
    tailPart i (zeroDerivative p) =
      lowerHarmonicWeight (tailPart i p) + (i + 1) • tailPart (i + 1) p := by
  have h : (tailPart (R := R) i).comp zeroDerivative =
      lowerHarmonicWeight.comp (tailPart i) + (i + 1) • tailPart (i + 1) := by
    apply linear_ext_words
    intro w
    obtain ⟨u, j, rfl⟩ := encode_tail_decomposition w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, ← Nat.cast_smul_eq_nsmul R, LinearMap.smul_apply, ← terminalZeros_word,
      zeroDerivative_terminalZeros, map_add, ← Nat.cast_smul_eq_nsmul R, map_smul, tailPart_terminalZeros]
    by_cases hsame : i = j
    · subst j
      by_cases hz : i = 0
      · simp [hz]
      · simp [show i ≠ i - 1 by omega]
    · by_cases hsucc : i + 1 = j
      · subst j
        simp [hsame]
      · simp [hsame, hsucc, show i ≠ j - 1 by omega]
  exact LinearMap.congr_fun h p

theorem HarmonicPrimitive.tailPart_of_zeroDerivative {f : IntegralAlgebra ℚ}
    (hf : HarmonicPrimitive (harmonicProject f)) (hzero : zeroDerivative f = 0) (i : ℕ) :
    HarmonicPrimitive (tailPart i f) := by
  induction i with
  | zero => simpa only [tailPart_zero] using hf
  | succ i ih =>
    have h := tailPart_zeroDerivative i f
    rw [hzero, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at h
    have he : tailPart (i + 1) f = ((i + 1 : ℕ) : ℚ)⁻¹ • (-lowerHarmonicWeight (tailPart i f)) := by
      have hn : ((i + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      apply (smul_right_injective (HarmonicAlgebra ℚ) hn)
      change ((i + 1 : ℕ) : ℚ) • tailPart (i + 1) f =
        ((i + 1 : ℕ) : ℚ) • (((i + 1 : ℕ) : ℚ)⁻¹ • (-lowerHarmonicWeight (tailPart i f)))
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul, eq_neg_iff_add_eq_zero, add_comm]
      exact h.symm
    rw [he]
    simpa only [neg_one_smul] using (ih.lowerWeight.smul (-1 : ℚ)).smul (((i + 1 : ℕ) : ℚ)⁻¹)

private theorem initialZeros_reverse (i : ℕ) (p : HarmonicAlgebra R) :
    initialZeros i (reverseHarmonic p) = reverseWords (terminalZeros i p) := by
  suffices h : (initialZeros (R := R) i).comp reverseHarmonic = reverseWords.comp (terminalZeros i) from
    LinearMap.congr_fun h p
  apply linear_ext_words
  intro w
  simp only [LinearMap.comp_apply, reverseHarmonic_word, initialZeros, LinearMap.mulLeft_apply,
    extendOnWords_monomial, List.reverse_reverse, terminalZeros_word]
  rw [reverseWords_monomial, List.reverse_append, List.reverse_replicate, monomial_append]
  congr 1
  simp [monomial, List.prod_replicate]

private theorem terminal_expansion_colors {f : IntegralAlgebra R} {n : ℕ}
    (hf : WordHomogeneous n f) :
    f = ∑ i ∈ Finset.range (n + 1), ∑ e : Bool, terminalZeros i (colorPart e (tailPart i f)) := by
  simp only [← map_sum, sum_colorPart]
  exact terminal_expansion_homogeneous hf

/-- Construct the finite boundary data from the hypotheses on a corrected
homogeneous Ihara input. The sign is `(-1)^n` for weight `n`. -/
noncomputable def boundaryDataOfHomogeneous {f : IntegralAlgebra ℚ} {n : ℕ}
    (hf : WordHomogeneous n f) (hzero : zeroDerivative f = 0)
    (hprimitive : HarmonicPrimitive (harmonicProject f)) (r : ℚ) (hr : r * r = 1)
    (hreverse : reverseWords f = -(r • f))
    (hcubicOrDepth : r = -1 ∨ ∀ (i : ℕ) (x : Block), wordCoefficient [x] (tailPart i f) = 0) :
    BoundaryData f := by
  let left (i : ℕ) (e : Bool) := colorPart e (tailPart i f)
  let right (i : ℕ) (e : Bool) := r • reverseHarmonic (left i e)
  have hl (i : ℕ) (e : Bool) : HarmonicPrimitive (left i e) :=
    (hprimitive.tailPart_of_zeroDerivative hzero i).colorPart e
  let data : BoundaryExpansion f := {
    bound := n + 1
    left := left
    right := right
    leftColor := fun i e => colorPart_idempotent e (tailPart i f)
    rightColor := fun i e => by simp [right, left, colorPart_reverseHarmonic]
    leftPrimitive := fun i _ e => hl i e
    rightPrimitive := fun i _ e => ((hl i e).reverse).smul r
    terminalExpansion := terminal_expansion_colors hf
    initialExpansion := by
      simp only [right, initialZeros_reverse, map_smul, ← Finset.smul_sum, ← map_sum, left, sum_colorPart]
      rw [← terminal_expansion_homogeneous hf, hreverse, smul_neg, neg_neg, smul_smul, hr, one_smul]
  }
  refine data.withCancellation ?_
  intro i _ e x
  change wordCoefficient [x] (left i e) + wordCoefficient [x] (right i e) = 0
  rcases hcubicOrDepth with hr' | hd
  · simp [right, hr', reverseHarmonic, wordCoefficient_reverseWords]
  · simp [right, left, reverseHarmonic, wordCoefficient_reverseWords, hd]

end Ihara
end Zlobin2
