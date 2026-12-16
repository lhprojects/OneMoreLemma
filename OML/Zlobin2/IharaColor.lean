import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.NormNum
import OML.Zlobin2.IharaBoundary

namespace Zlobin2
namespace Ihara

open scoped BigOperators TensorProduct

variable {R : Type*} [CommRing R]

theorem HarmonicPrimitive.add {a b : HarmonicAlgebra R} (ha : HarmonicPrimitive a)
    (hb : HarmonicPrimitive b) : HarmonicPrimitive (a + b) := by
  unfold HarmonicPrimitive at *
  simp only [map_add, ha, hb, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

theorem HarmonicPrimitive.smul {a : HarmonicAlgebra R} (ha : HarmonicPrimitive a) (r : R) :
    HarmonicPrimitive (r • a) := by
  unfold HarmonicPrimitive at *
  rw [map_smul, ha, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

theorem HarmonicPrimitive.sub {a b : HarmonicAlgebra R} (ha : HarmonicPrimitive a)
    (hb : HarmonicPrimitive b) : HarmonicPrimitive (a - b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using ha.add (hb.smul (-1 : R))

private def colorSign (c : Bool) : R := if c then -1 else 1

private theorem colorSign_mul (c d : Bool) :
    (colorSign c : R) * colorSign d = colorSign (c ^^ d) := by
  cases c <;> cases d <;> simp [colorSign]

private def colorTwist : HarmonicAlgebra R →ₐ[R] HarmonicAlgebra R :=
  FreeAlgebra.lift R (fun x : Block => colorSign (R := R) x.2 • FreeAlgebra.ι R x)

private theorem colorTwist_ι (a : Block) :
    colorTwist (FreeAlgebra.ι R a) = colorSign (R := R) a.2 • FreeAlgebra.ι R a :=
  FreeAlgebra.lift_ι_apply _ _

private theorem colorTwist_monomial (w : List Block) :
    colorTwist (monomial (R := R) w) = colorSign (R := R) (blockColor w) • monomial w := by
  induction w with
  | nil => simp [blockColor, colorSign]
  | cons a w ih =>
    simp only [monomial_cons, map_mul, ih, colorTwist_ι, smul_mul_smul_comm,
      colorSign_mul, blockColor]

private theorem colorTwist_primitive {p : HarmonicAlgebra R} (hp : HarmonicPrimitive p) :
    HarmonicPrimitive (colorTwist p) := by
  have h : (harmonicComul (R := R)).comp colorTwist =
      (Algebra.TensorProduct.map colorTwist colorTwist).comp harmonicComul := by
    ext ⟨k, s⟩
    change harmonicComul (colorTwist (FreeAlgebra.ι R (k, s))) =
      (Algebra.TensorProduct.map colorTwist colorTwist) (harmonicComul (FreeAlgebra.ι R (k, s)))
    rw [colorTwist_ι, map_smul]
    simp only [harmonicComul_block, colorTwist_ι, map_one, map_add, map_sum,
      Algebra.TensorProduct.map_tmul, smul_add,
      Finset.smul_sum, TensorProduct.smul_tmul_smul, one_smul]
    simp [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, colorSign_mul,
      show ∀ e : Bool, (e ^^ (s ^^ e)) = s by intro e; cases s <;> cases e <;> rfl]
  unfold HarmonicPrimitive at *
  simpa [hp] using DFunLike.congr_fun h p

theorem HarmonicPrimitive.colorPart {p : HarmonicAlgebra ℚ} (hp : HarmonicPrimitive p) (e : Bool) :
    HarmonicPrimitive (colorPart e p) := by
  have h : (Ihara.colorPart e : HarmonicAlgebra ℚ →ₗ[ℚ] _) =
      (1 / 2 : ℚ) • (LinearMap.id + colorSign (R := ℚ) e • colorTwist.toLinearMap) := by
    apply linear_ext_words
    intro w
    simp only [Ihara.colorPart, extendOnWords_monomial, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, colorTwist_monomial, smul_smul]
    cases e <;> cases blockColor w <;> simp [colorSign, ← add_smul] <;> norm_num
  rw [h]
  exact (hp.add ((colorTwist_primitive hp).smul (colorSign e))).smul (1 / 2)

/-- Reversal on the harmonic alphabet at level two. Inversion of the colors
in Racinet's reversal is the identity for this alphabet. -/
noncomputable def reverseHarmonic : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  reverseWords

@[simp] theorem reverseHarmonic_word (w : List Block) :
    reverseHarmonic (monomial (R := R) w) = monomial w.reverse := extendOnWords_monomial _ _

theorem reverseHarmonic_mul (a b : HarmonicAlgebra R) :
    reverseHarmonic (a * b) = reverseHarmonic b * reverseHarmonic a := reverseWords_mul a b

@[simp] theorem reverseHarmonic_one : reverseHarmonic (1 : HarmonicAlgebra R) = 1 :=
  reverseHarmonic_word []

@[simp] theorem reverseHarmonic_generator (x : Block) :
    reverseHarmonic (FreeAlgebra.ι R x) = FreeAlgebra.ι R x := by
  simpa using reverseHarmonic_word (R := R) [x]

private noncomputable def reverseTensor : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R →ₗ[R]
    HarmonicAlgebra R ⊗[R] HarmonicAlgebra R := TensorProduct.map reverseHarmonic reverseHarmonic

private theorem reverseTensor_mul (a b : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R) :
    reverseTensor (a * b) = reverseTensor b * reverseTensor a := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [add_mul, map_add, mul_add, ha, ha']
  | tmul a a' =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' => simp only [mul_add, map_add, add_mul, hb, hb']
    | tmul b b' => simp [reverseTensor, Algebra.TensorProduct.tmul_mul_tmul, reverseHarmonic_mul]

theorem harmonicComul_reverse (p : HarmonicAlgebra R) :
    harmonicComul (reverseHarmonic p) = reverseTensor (harmonicComul p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, reverseHarmonic_one, map_one]
    congr 1
    change (1 : HarmonicAlgebra R) ⊗ₜ[R] (1 : HarmonicAlgebra R) =
      reverseTensor ((1 : HarmonicAlgebra R) ⊗ₜ[R] (1 : HarmonicAlgebra R))
    simp [reverseTensor]
  | grade1 x =>
    obtain ⟨k, c⟩ := x
    simp [reverseTensor, harmonicComul_block]
  | mul a b ha hb => rw [reverseHarmonic_mul, map_mul, ha, hb, map_mul, reverseTensor_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem HarmonicPrimitive.reverse {p : HarmonicAlgebra R} (hp : HarmonicPrimitive p) :
    HarmonicPrimitive (reverseHarmonic p) := by
  unfold HarmonicPrimitive at *
  rw [harmonicComul_reverse, hp]
  simp [reverseTensor]

@[simp] theorem wordCoefficient_colorPart (c : Bool) (w : List Block) (p : HarmonicAlgebra R) :
    wordCoefficient w (colorPart c p) = if blockColor w = c then wordCoefficient w p else 0 := by
  by_cases hc : blockColor w = c
  · rw [ite_eq_left hc]
    suffices h : (wordCoefficient w).comp (colorPart c) = (wordCoefficient w : HarmonicAlgebra R →ₗ[R] R) from
      LinearMap.congr_fun h p
    apply linear_ext_words
    intro v
    by_cases hw : w = v
    · subst v; simp [colorPart, hc]
    · by_cases hv : blockColor v = c <;> simp [colorPart, hv, hw]
  · rw [ite_eq_right hc]
    suffices h : (wordCoefficient w).comp (colorPart c) = (0 : HarmonicAlgebra R →ₗ[R] R) from
      LinearMap.congr_fun h p
    apply linear_ext_words
    intro v
    by_cases hw : w = v
    · subst v; simp [colorPart, hc]
    · by_cases hv : blockColor v = c <;> simp [colorPart, hv, hw]

@[simp] theorem colorPart_idempotent (c : Bool) (p : HarmonicAlgebra R) :
    colorPart c (colorPart c p) = colorPart c p := by
  apply wordCoefficient_ext
  intro w
  by_cases h : blockColor w = c <;> simp [h]

theorem sum_colorPart (p : HarmonicAlgebra R) : (∑ e : Bool, colorPart e p) = p := by
  apply wordCoefficient_ext
  intro w
  cases h : blockColor w <;> simp [h]

theorem colorPart_reverseHarmonic (c : Bool) (p : HarmonicAlgebra R) :
    colorPart c (reverseHarmonic p) = reverseHarmonic (colorPart c p) := by
  apply wordCoefficient_ext
  intro w
  simp [reverseHarmonic, wordCoefficient_reverseWords]

end Ihara
end Zlobin2
