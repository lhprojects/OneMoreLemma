import Mathlib.RingTheory.TensorProduct.Maps
import OML.Zlobin2.IharaPolynomials
import OML.Zlobin2.IharaProjection

namespace Zlobin2
namespace Ihara

open scoped BigOperators TensorProduct

private abbrev a : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ Letter.zero
private abbrev b : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ (Letter.sign false)
private abbrev c : IntegralAlgebra ℚ := FreeAlgebra.ι ℚ (Letter.sign true)

@[simp] theorem inflate_zeroLetter : inflate a = a := FreeAlgebra.lift_ι_apply _ _
@[simp] theorem inflate_positiveLetter : inflate b = b + c := FreeAlgebra.lift_ι_apply _ _
@[simp] theorem inflate_negativeLetter : inflate c = 0 := FreeAlgebra.lift_ι_apply _ _

@[simp] theorem twist_inflate (s : Bool) (p : IntegralAlgebra ℚ) : twist s (inflate p) = inflate p := by
  have h : (twist s).comp inflate = inflate := by
    ext x
    cases x with
    | zero => simp
    | sign t => cases t <;> cases s <;> simp [add_comm]
  exact DFunLike.congr_fun h p

/-- Positive-color specialization followed by inflation on the block algebra. -/
def harmonicInflate : HarmonicAlgebra ℚ →ₐ[ℚ] HarmonicAlgebra ℚ :=
  FreeAlgebra.lift ℚ fun x : Block =>
    if x.2 then 0 else FreeAlgebra.ι ℚ (x.1, false) + FreeAlgebra.ι ℚ (x.1, true)

@[simp] theorem harmonicInflate_pos (k : ℕ) :
    harmonicInflate (FreeAlgebra.ι ℚ (k, false)) =
      FreeAlgebra.ι ℚ (k, false) + FreeAlgebra.ι ℚ (k, true) := FreeAlgebra.lift_ι_apply _ _

@[simp] theorem harmonicInflate_neg (k : ℕ) :
    harmonicInflate (FreeAlgebra.ι ℚ (k, true)) = 0 := FreeAlgebra.lift_ι_apply _ _

theorem HarmonicPrimitive.inflate {p : HarmonicAlgebra ℚ} (hp : HarmonicPrimitive p) :
    HarmonicPrimitive (harmonicInflate p) := by
  have he : (harmonicComul (R := ℚ)).comp harmonicInflate =
      (Algebra.TensorProduct.map harmonicInflate harmonicInflate).comp harmonicComul := by
    ext ⟨k, s⟩
    change harmonicComul (harmonicInflate (FreeAlgebra.ι ℚ (k, s))) =
      (Algebra.TensorProduct.map harmonicInflate harmonicInflate) (harmonicComul (FreeAlgebra.ι ℚ (k, s)))
    cases s <;> simp [harmonicComul_block, Finset.sum_add_distrib, TensorProduct.add_tmul,
      TensorProduct.tmul_add] <;> abel
  unfold HarmonicPrimitive at *
  simpa [hp] using DFunLike.congr_fun he p

private theorem harmonicProject_inflate_encode (w : List Block) :
    harmonicProject (inflate (monomial (encode w))) = harmonicInflate (monomial w) := by
  induction w with
  | nil =>
    change harmonicProject (inflate (1 : IntegralAlgebra ℚ)) = harmonicInflate 1
    rw [map_one inflate, map_one harmonicInflate]
    exact harmonicProject_encode ([] : List Block)
  | cons x w ih =>
    obtain ⟨k, s⟩ := x
    have hrep : monomial (R := ℚ) (List.replicate k Letter.zero) = a ^ k := by
      simp [monomial, List.prod_replicate]
    change harmonicProject (inflate (monomial (encodeFrom false ((k, s) :: w)))) = _
    simp only [encodeFrom, Bool.false_xor, monomial_append, monomial_cons, hrep, map_mul, map_pow,
      inflate_zeroLetter]
    cases s with
    | true => simp
    | false =>
      rw [inflate_positiveLetter, add_mul, mul_add, map_add, harmonicInflate_pos, add_mul]
      simp only [← mul_assoc]
      have hpos := harmonicProject_mul_endSign false (a ^ k) (inflate (monomial (encode w)))
      have hneg := harmonicProject_mul_endSign true (a ^ k) (inflate (monomial (encode w)))
      simp only [twist_inflate, harmonicProject_block, harmonicLetter, ih] at hpos hneg
      rw [hpos, hneg]

theorem harmonicProject_inflate (p : IntegralAlgebra ℚ) :
    harmonicProject (inflate p) = harmonicInflate (harmonicProject p) := by
  suffices h : harmonicProject.comp inflate.toLinearMap = harmonicInflate.toLinearMap.comp harmonicProject from
    LinearMap.congr_fun h p
  apply linear_ext_words
  intro w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rcases word_encode_or_ends_zero w with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [harmonicProject_encode, harmonicProject_inflate_encode]
  · simp only [monomial_append, monomial_cons, monomial_nil, mul_one, map_mul, inflate_zeroLetter,
      harmonicProject_mul_zeroLetter, map_zero]

@[simp] theorem includePositive_inflate (p : IntegralAlgebra ℚ) :
    includePositive (inflate p) = includePositive p := by
  have h : includePositive.comp inflate = includePositive := by
    ext x
    cases x with
    | zero => simp
    | sign s => cases s <;> simp
  exact DFunLike.congr_fun h p

theorem inflate_includePositive (p : IntegralAlgebra ℚ) : inflate (includePositive p) = inflate p := by
  have h : inflate.comp includePositive = inflate := by
    ext x
    cases x with
    | zero => simp
    | sign s => cases s <;> simp
  exact DFunLike.congr_fun h p

end Ihara
end Zlobin2
