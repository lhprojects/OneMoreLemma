module

public import OML.PolylogDepth.HopfProducts
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Restriction of the bialgebra structure to the algebra of cuts

If a subalgebra contains both sides of each term of the coproduct,
injectivity after tensoring lets us restrict all the bialgebra axioms.
This supplies the inclusion used in the products lemma.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Hopf

open Coalgebra Bialgebra
open scoped TensorProduct

theorem tensor_injective {U V X Y : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] (f : U →ₗ[ℚ] X) (g : V →ₗ[ℚ] Y)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨s, hs⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have hi : Function.LeftInverse (TensorProduct.map r s) (TensorProduct.map f g) := by
    intro x
    rw [TensorProduct.map_map, hr, hs, TensorProduct.map_id, LinearMap.id_apply]
  exact hi.injective

variable {A H : Type*} [CommRing A] [Algebra ℚ A] [CommRing H] [Bialgebra ℚ H]

/-- Every coproduct of an element of A belongs to the image of A ⊗ A. -/
def Stable (f : A →ₐ[ℚ] H) : Prop :=
  ∀ x : A, ∃ t : A ⊗[ℚ] A,
    TensorProduct.map f.toLinearMap f.toLinearMap t = comul (R := ℚ) (f x)

namespace Stable
variable {f : A →ₐ[ℚ] H} (h : Stable f) (hf : Function.Injective f)

def delta (h : Stable f) (hf : Function.Injective f) : A →ₗ[ℚ] A ⊗[ℚ] A where
  toFun x := (h x).choose
  map_add' x y := by
    apply tensor_injective f.toLinearMap f.toLinearMap hf hf
    rw [(h (x+y)).choose_spec, map_add, map_add, map_add, (h x).choose_spec, (h y).choose_spec]
  map_smul' a x := by
    apply tensor_injective f.toLinearMap f.toLinearMap hf hf
    rw [(h (a • x)).choose_spec, map_smul, map_smul, map_smul, (h x).choose_spec]
    rfl

theorem map_delta (h : Stable f) (hf : Function.Injective f) (x : A) :
    TensorProduct.map f.toLinearMap f.toLinearMap (h.delta hf x) =
      comul (R := ℚ) (f x) := (h x).choose_spec

theorem map_delta_comp (h : Stable f) (hf : Function.Injective f) :
    (TensorProduct.map f.toLinearMap f.toLinearMap).comp (h.delta hf) =
      (comul (R := ℚ)).comp f.toLinearMap :=
  LinearMap.ext (h.map_delta hf)

theorem coassoc_delta (h : Stable f) (hf : Function.Injective f) (x : A) :
    TensorProduct.assoc ℚ A A A ((h.delta hf).rTensor A (h.delta hf x)) =
      (h.delta hf).lTensor A (h.delta hf x) := by
  let i := f.toLinearMap
  have hi : Function.Injective i := hf
  apply tensor_injective i (TensorProduct.map i i) hi (tensor_injective i i hi hi)
  have hassoc := DFunLike.congr_fun (TensorProduct.map_map_comp_assoc_eq i i i)
    ((h.delta hf).rTensor A (h.delta hf x))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hassoc
  refine hassoc.trans ?_
  simp only [i, LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map,
    h.map_delta_comp hf, LinearMap.comp_id]
  have he := Coalgebra.coassoc_apply (R := ℚ) (f x)
  rw [← h.map_delta hf x] at he
  simpa only [LinearMap.rTensor, LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp] using! he

@[instance_reducible]
def coalgebra (h : Stable f) (hf : Function.Injective f) : Coalgebra ℚ A where
  comul := h.delta hf
  counit := (counit (R := ℚ)).comp f.toLinearMap
  coassoc := LinearMap.ext (h.coassoc_delta hf)
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    change ((counit (R := ℚ)).comp f.toLinearMap).rTensor A (h.delta hf x) = 1 ⊗ₜ[ℚ] x
    apply tensor_injective (LinearMap.id : ℚ →ₗ[ℚ] ℚ) f.toLinearMap Function.injective_id hf
    have he := rTensor_counit_comul (R := ℚ) (f x)
    rw [← h.map_delta hf x] at he
    simpa only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
      TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply] using he
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    change ((counit (R := ℚ)).comp f.toLinearMap).lTensor A (h.delta hf x) = x ⊗ₜ[ℚ] 1
    apply tensor_injective f.toLinearMap (LinearMap.id : ℚ →ₗ[ℚ] ℚ) hf Function.injective_id
    have he := lTensor_counit_comul (R := ℚ) (f x)
    rw [← h.map_delta hf x] at he
    simpa only [LinearMap.lTensor, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
      TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply] using he

@[instance_reducible]
def bialgebra (h : Stable f) (hf : Function.Injective f) : Bialgebra ℚ A := by
  letI := h.coalgebra hf
  refine Bialgebra.mk' ℚ A ?_ ?_ ?_ ?_
  · change counit (R := ℚ) (f 1) = 1
    rw [map_one, counit_one]
  · intro x y
    change counit (R := ℚ) (f (x*y)) = _
    rw [map_mul, counit_mul]
    rfl
  · apply tensor_injective f.toLinearMap f.toLinearMap hf hf
    change TensorProduct.map f.toLinearMap f.toLinearMap (h.delta hf 1) =
      Algebra.TensorProduct.map f f 1
    rw [h.map_delta hf, map_one, comul_one, map_one]
  · intro x y
    apply tensor_injective f.toLinearMap f.toLinearMap hf hf
    change TensorProduct.map f.toLinearMap f.toLinearMap (h.delta hf (x*y)) =
      Algebra.TensorProduct.map f f (h.delta hf x * h.delta hf y)
    rw [h.map_delta hf, map_mul, comul_mul, map_mul]
    exact congrArg₂ (· * ·) (h.map_delta hf x).symm (h.map_delta hf y).symm

/-- Inclusion with the restricted bialgebra structure. -/
def inclusion (h : Stable f) (hf : Function.Injective f) :
    letI : Bialgebra ℚ A := h.bialgebra hf
    A →ₐc[ℚ] H :=
  letI : Bialgebra ℚ A := h.bialgebra hf
  { f.toLinearMap with
    counit_comp := rfl
    map_comp_comul := h.map_delta_comp hf
    map_one' := map_one f
    map_mul' := map_mul f }

end Stable
end PolylogDepth.Hopf
