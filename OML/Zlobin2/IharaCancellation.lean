import OML.Zlobin2.IharaBoundary
import OML.Zlobin2.IharaCoefficients

namespace Zlobin2
namespace Ihara

open scoped BigOperators TensorProduct

variable {R : Type*} [CommRing R]

private theorem wordCoefficient_singleton_mul [DecidableEq X] (x : X) (p q : FreeAlgebra R X) :
    wordCoefficient [x] (p * q) =
      wordCoefficient [x] p * wordCoefficient [] q + wordCoefficient [] p * wordCoefficient [x] q := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha, smul_add]
  | hword u =>
    induction q using induction_words with
    | hzero => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]; abel
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha, smul_add]
    | hword v =>
      rw [← monomial_append]
      simp only [wordCoefficient_monomial]
      cases u with
      | nil => simp
      | cons a u => cases v <;> simp

private noncomputable def tensorLeftCoeff (w : List Block) :
    HarmonicAlgebra R ⊗[R] HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  (TensorProduct.lid R _).toLinearMap.comp (TensorProduct.map (wordCoefficient w) LinearMap.id)

private theorem tensorLeftCoeff_tmul (w : List Block) (p q : HarmonicAlgebra R) :
    tensorLeftCoeff w (p ⊗ₜ[R] q) = wordCoefficient w p • q := by simp [tensorLeftCoeff]

/-- Contraction of the harmonic coproduct against the coefficient of a single letter. -/
private noncomputable def extractLetter (x : Block) : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  (tensorLeftCoeff [x]).comp harmonicComul.toLinearMap

private theorem leftCoeff_mul_primitive (x : Block) (p : HarmonicAlgebra R)
    (hp : wordCoefficient [] p = 0) (t : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R) :
    tensorLeftCoeff [x] ((p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) * t) =
      wordCoefficient [x] p • tensorLeftCoeff [] t + p * tensorLeftCoeff [x] t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [mul_add, map_add, ha, hb, smul_add]; abel
  | tmul a b =>
      simp [add_mul, Algebra.TensorProduct.tmul_mul_tmul, tensorLeftCoeff_tmul,
      wordCoefficient_singleton_mul, hp, smul_smul]

private theorem leftCoeff_primitive_mul (x : Block) (p : HarmonicAlgebra R)
    (hp : wordCoefficient [] p = 0) (t : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R) :
    tensorLeftCoeff [x] (t * (p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p)) =
      wordCoefficient [x] p • tensorLeftCoeff [] t + tensorLeftCoeff [x] t * p := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, smul_add]; abel
  | tmul a b =>
    simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, tensorLeftCoeff_tmul,
      wordCoefficient_singleton_mul, hp, smul_smul, mul_comm (wordCoefficient [] a)]

private theorem wordCoefficient_generator (u : List Block) (x : Block) :
    wordCoefficient u (FreeAlgebra.ι R x) = if u = [x] then 1 else 0 := by
  simpa using wordCoefficient_monomial (R := R) u [x]

private theorem leftCoeff_nil_harmonicBlock (n : ℕ) (s : Bool) :
    tensorLeftCoeff [] (harmonicComul (FreeAlgebra.ι R (n, s))) = FreeAlgebra.ι R (n, s) := by
  simp [harmonicComul_block, tensorLeftCoeff_tmul, wordCoefficient_generator]

private theorem extractLetter_generator (k n : ℕ) (c s : Bool) :
    extractLetter (k, c) (FreeAlgebra.ι R (n, s)) =
      if k ≤ n then harmonicLetter (n - k) (s ^^ c) else 0 := by
  simp only [extractLetter, LinearMap.comp_apply, AlgHom.toLinearMap_apply, harmonicComul_block,
    map_add, map_sum, tensorLeftCoeff_tmul, wordCoefficient_generator, wordCoefficient_one,
    List.cons.injEq, and_true, List.cons_ne_nil, ite_false, zero_smul, add_zero]
  by_cases hlt : k < n
  · rw [ite_eq_left (Nat.le_of_lt hlt)]
    have hne : ¬(k, c) = (n, s) := fun h => (Nat.ne_of_lt hlt) (congrArg Prod.fst h)
    simp only [ite_eq_right hne, zero_smul, zero_add]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hlt)]
    · rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
      · rw [ite_eq_left rfl, one_smul]
        rw [show n - k = n - (k + 1) + 1 by omega]
        rfl
      · intro e _ he
        have hn : ¬(k, c) = (k, e) := fun h => he (congrArg Prod.snd h).symm
        simp [hn]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro e _
      have hn : ¬(k, c) = (j, e) := fun h => hj (congrArg Prod.fst h).symm
      simp [hn]
  · have hs : (∑ j ∈ Finset.range n, ∑ e : Bool,
        (if (k, c) = (j, e) then (1 : R) else 0) • FreeAlgebra.ι R (n - (j + 1), s ^^ e)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro e _
      have hn : ¬(k, c) = (j, e) := by
        intro he
        have h : k = j := congrArg Prod.fst he
        exact hlt (h ▸ Finset.mem_range.mp hj)
      simp [hn]
    rw [hs, add_zero]
    by_cases hkn : k = n
    · subst k
      cases c <;> cases s <;> simp [harmonicLetter]
    · have hnot : ¬k ≤ n := by omega
      have hne : ¬(k, c) = (n, s) := fun h => hkn (congrArg Prod.fst h)
      simp [hnot, hne]

private theorem extractLetter_boundary (x : Block) {p q : HarmonicAlgebra R}
    (hp : HarmonicPrimitive p) (hq : HarmonicPrimitive q)
    (hcoeff : wordCoefficient [x] p + wordCoefficient [x] q = 0) (n : ℕ) (s : Bool) :
    extractLetter x (boundaryTerm p q (n + 1) s) =
      if x.1 ≤ n then boundaryTerm p q (n - x.1) (s ^^ x.2) else 0 := by
  have hp0 := ((harmonicPrimitive_iff p).mp hp).1
  have hq0 := ((harmonicPrimitive_iff q).mp hq).1
  unfold HarmonicPrimitive at hp hq
  unfold extractLetter
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, boundaryTerm, harmonicLetter,
    map_add, map_mul, hp, hq, leftCoeff_mul_primitive x p hp0,
    leftCoeff_primitive_mul x q hq0, leftCoeff_nil_harmonicBlock]
  have h := extractLetter_generator (R := R) x.1 n x.2 s
  change tensorLeftCoeff [x] (harmonicComul (FreeAlgebra.ι R (n, s))) = _ at h
  rw [h]
  by_cases he : x.1 ≤ n
  · rw [ite_eq_left he, ite_eq_left he]
    have hz : wordCoefficient [x] p • FreeAlgebra.ι R (n, s) +
        wordCoefficient [x] q • FreeAlgebra.ι R (n, s) = 0 := by rw [← add_smul, hcoeff, zero_smul]
    rw [show (wordCoefficient [x] p • FreeAlgebra.ι R (n, s) +
        p * harmonicLetter (n - x.1) (s ^^ x.2)) + (wordCoefficient [x] q • FreeAlgebra.ι R (n, s) +
          harmonicLetter (n - x.1) (s ^^ x.2) * q) =
        (wordCoefficient [x] p • FreeAlgebra.ι R (n, s) + wordCoefficient [x] q • FreeAlgebra.ι R (n, s)) +
          (p * harmonicLetter (n - x.1) (s ^^ x.2) + harmonicLetter (n - x.1) (s ^^ x.2) * q) by abel,
      hz, zero_add]
    rfl
  · simp only [ite_eq_right he, mul_zero, zero_mul, add_zero]
    rw [← add_smul, hcoeff, zero_smul]

/-- Racinet's diagonal cancellation from the vanishing at the positive
weight-one letter and the cancellation of the one-letter coefficients. -/
theorem boundary_diagonal_zero (m : ℕ) (p q : ℕ → Bool → HarmonicAlgebra R)
    (hp : ∀ i < m, ∀ e, HarmonicPrimitive (p i e))
    (hq : ∀ i < m, ∀ e, HarmonicPrimitive (q i e))
    (hcoeff : ∀ i < m, ∀ e x, wordCoefficient [x] (p i e) + wordCoefficient [x] (q i e) = 0)
    (hunit : (∑ i ∈ Finset.range m, signedBoundary p q i (i + 1) false) = 0)
    (k : ℕ) (c : Bool) :
    (∑ i ∈ Finset.range m, if k ≤ i then signedBoundary p q i (i - k) c else 0) = 0 := by
  have h := congrArg (extractLetter (R := R) (k, c)) hunit
  rw [map_zero, map_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [signedBoundary, map_sum, Bool.false_xor,
    extractLetter_boundary (k, c) (hp i hi' _) (hq i hi' _) (hcoeff i hi' _ _)]
  by_cases hl : k ≤ i
  · simp only [hl, ite_true]
    cases c <;> simp [add_comm]
  · simp [hl]

/-- A boundary expansion supplies all diagonal cancellations once its
one-letter contributions cancel. The positive weight-one action is zero by
the defining Ihara formula. -/
def BoundaryExpansion.withCancellation {f : IntegralAlgebra R} (data : BoundaryExpansion f)
    (hcoeff : ∀ i < data.bound, ∀ e x,
      wordCoefficient [x] (data.left i e) + wordCoefficient [x] (data.right i e) = 0) :
    BoundaryData f := by
  have hunit := data.harmonicDer_letter 0 false
  rw [Ihara.harmonicDer_letter, pow_zero, one_mul, one_mul, twist_false, sub_self, map_zero] at hunit
  have h := boundary_diagonal_zero data.bound data.left data.right data.leftPrimitive
    data.rightPrimitive hcoeff (by simpa using hunit.symm)
  refine ⟨data, ?_, ?_⟩
  · intro c
    simpa using h 0 c
  · intro j c
    have hs (i : ℕ) : i - (j + 1) = i - 1 - j := by omega
    simpa only [Nat.succ_le_iff, hs] using h (j + 1) c

end Ihara
end Zlobin2
