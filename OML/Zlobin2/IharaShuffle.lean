import OML.Zlobin2.IharaActions
import OML.Zlobin2.IharaCoderivations
import Mathlib.RingTheory.TensorProduct.Maps

namespace Zlobin2
namespace Ihara

open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- The shuffle coproduct makes each integral letter primitive. -/
noncomputable def shuffleComul : IntegralAlgebra R →ₐ[R] (IntegralAlgebra R ⊗[R] IntegralAlgebra R) :=
  FreeAlgebra.lift R (fun x : Letter => FreeAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R x)

def ShufflePrimitive (f : IntegralAlgebra R) : Prop :=
  shuffleComul f = f ⊗ₜ[R] 1 + 1 ⊗ₜ[R] f

theorem shufflePrimitive_letter (x : Letter) : ShufflePrimitive (FreeAlgebra.ι R x) :=
  FreeAlgebra.lift_ι_apply _ _

private theorem shuffleComul_letter (x : Letter) :
    shuffleComul (FreeAlgebra.ι R x) = FreeAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R x :=
  shufflePrimitive_letter x

theorem ShufflePrimitive.add {f g : IntegralAlgebra R} (hf : ShufflePrimitive f)
    (hg : ShufflePrimitive g) : ShufflePrimitive (f + g) := by
  unfold ShufflePrimitive at *
  simp only [map_add, hf, hg, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

theorem ShufflePrimitive.smul {f : IntegralAlgebra R} (hf : ShufflePrimitive f) (r : R) :
    ShufflePrimitive (r • f) := by
  unfold ShufflePrimitive at *
  rw [map_smul, hf, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

theorem ShufflePrimitive.sub {f g : IntegralAlgebra R} (hf : ShufflePrimitive f)
    (hg : ShufflePrimitive g) : ShufflePrimitive (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1 : R))

theorem ShufflePrimitive.commutator {f g : IntegralAlgebra R} (hf : ShufflePrimitive f)
    (hg : ShufflePrimitive g) : ShufflePrimitive (f * g - g * f) := by
  unfold ShufflePrimitive at *
  simp only [map_sub, map_mul, hf, hg, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

theorem ShufflePrimitive.twist {f : IntegralAlgebra R} (hf : ShufflePrimitive f) (s : Bool) :
    ShufflePrimitive (twist s f) := by
  have h : (shuffleComul (R := R)).comp (Ihara.twist s) =
      (Algebra.TensorProduct.map (Ihara.twist s) (Ihara.twist s)).comp shuffleComul := by
    ext x
    cases x <;> simp [shuffleComul_letter]
  unfold ShufflePrimitive at *
  simpa [hf] using DFunLike.congr_fun h f

theorem ShufflePrimitive.map {f : IntegralAlgebra R} (hf : ShufflePrimitive f)
    (φ : IntegralAlgebra R →ₐ[R] IntegralAlgebra R)
    (hφ : ∀ x, ShufflePrimitive (φ (FreeAlgebra.ι R x))) : ShufflePrimitive (φ f) := by
  have h : (shuffleComul (R := R)).comp φ = (Algebra.TensorProduct.map φ φ).comp shuffleComul := by
    ext x
    simpa [ShufflePrimitive, shuffleComul_letter] using hφ x
  unfold ShufflePrimitive at *
  simpa [hf] using DFunLike.congr_fun h f

private theorem shuffle_der_isCoderivation {f : IntegralAlgebra R} (hf : ShufflePrimitive f) :
    IsCoderivation shuffleComul.toLinearMap (der f) := by
  apply IsCoderivation.of_freeAlgebra_generators (der_mul f)
  intro x
  have hprimitive : ShufflePrimitive (der f (FreeAlgebra.ι R x)) := by
    cases x with
    | zero => simp [ShufflePrimitive]
    | sign c => rw [der_signLetter]; exact (shufflePrimitive_letter _).commutator (hf.twist c)
  simpa only [ShufflePrimitive, shuffleComul_letter, tensorAction, map_add, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, der_one, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, zero_add, add_zero] using hprimitive

private theorem shuffle_action_isCoderivation {f : IntegralAlgebra R} (hf : ShufflePrimitive f) :
    IsCoderivation shuffleComul.toLinearMap (action f) :=
  (IsCoderivation.mulLeft_of_primitive hf).add (shuffle_der_isCoderivation hf)

/-- Shuffle primitivity is closed under the Ihara bracket. -/
theorem ShufflePrimitive.bracket {f g : IntegralAlgebra R} (hf : ShufflePrimitive f)
    (hg : ShufflePrimitive g) : ShufflePrimitive (bracket f g) := by
  have h : IsCoderivation shuffleComul.toLinearMap (action (Ihara.bracket f g)) := by
    rw [action_bracket]
    exact (shuffle_action_isCoderivation hf).commutator (shuffle_action_isCoderivation hg)
  simpa only [ShufflePrimitive, AlgHom.toLinearMap_apply, action_one] using
    h.apply_groupLike shuffleComul.map_one

end Ihara
end Zlobin2
