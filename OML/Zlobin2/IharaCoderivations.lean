import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel

namespace Zlobin2

open scoped TensorProduct

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- The two actions of an endomorphism on the tensor square. -/
def tensorAction (D : C →ₗ[R] C) : C ⊗[R] C →ₗ[R] C ⊗[R] C :=
  TensorProduct.map D LinearMap.id + TensorProduct.map LinearMap.id D

/-- An endomorphism differentiates the coproduct in its two factors. -/
def IsCoderivation (Δ : C →ₗ[R] C ⊗[R] C) (D : C →ₗ[R] C) : Prop :=
  Δ.comp D = (tensorAction D).comp Δ

theorem IsCoderivation.add {Δ : C →ₗ[R] C ⊗[R] C} {D E : C →ₗ[R] C}
    (hD : IsCoderivation Δ D) (hE : IsCoderivation Δ E) : IsCoderivation Δ (D + E) := by
  unfold IsCoderivation at *
  rw [LinearMap.comp_add, hD, hE, ← LinearMap.add_comp]
  unfold tensorAction
  rw [TensorProduct.map_add_left, TensorProduct.map_add_right]
  abel

private theorem tensorAction_commutator (D E : C →ₗ[R] C) :
    tensorAction (D.comp E - E.comp D) =
      (tensorAction D).comp (tensorAction E) - (tensorAction E).comp (tensorAction D) := by
  apply TensorProduct.ext'
  intro x y
  simp only [tensorAction, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, TensorProduct.map_tmul, map_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

/-- The commutator of two coderivations is a coderivation. -/
theorem IsCoderivation.commutator {Δ : C →ₗ[R] C ⊗[R] C} {D E : C →ₗ[R] C}
    (hD : IsCoderivation Δ D) (hE : IsCoderivation Δ E) :
    IsCoderivation Δ (D.comp E - E.comp D) := by
  unfold IsCoderivation at *
  rw [tensorAction_commutator, LinearMap.comp_sub, LinearMap.sub_comp]
  have hD' (x : C) : Δ (D x) = tensorAction D (Δ x) := LinearMap.congr_fun hD x
  have hE' (x : C) : Δ (E x) = tensorAction E (Δ x) := LinearMap.congr_fun hE x
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [hD' (E x), hE' (D x), hE' x, hD' x]

/-- A coderivation maps a group-like element to a primitive element relative to it. -/
theorem IsCoderivation.apply_groupLike {Δ : C →ₗ[R] C ⊗[R] C} {D : C →ₗ[R] C}
    (hD : IsCoderivation Δ D) {e : C} (he : Δ e = e ⊗ₜ[R] e) :
    Δ (D e) = D e ⊗ₜ[R] e + e ⊗ₜ[R] D e := by
  have h := LinearMap.congr_fun hD e
  simpa only [LinearMap.comp_apply, tensorAction, he, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply] using h

/-- The last step in Racinet's Ihara argument. The projected bracket is the
commutator of the two corrected actions evaluated at the empty word. -/
theorem primitive_of_coderivation_commutator {Δ : C →ₗ[R] C ⊗[R] C}
    {D E : C →ₗ[R] C} {e w : C} (hD : IsCoderivation Δ D) (hE : IsCoderivation Δ E)
    (he : Δ e = e ⊗ₜ[R] e) (hw : w = D (E e) - E (D e)) :
    Δ w = w ⊗ₜ[R] e + e ⊗ₜ[R] w := by
  rw [hw]
  exact (hD.commutator hE).apply_groupLike he

section Algebra

variable {A : Type*} [Ring A] [Algebra R A]

private theorem tensorAction_leibniz (D : A →ₗ[R] A)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (p q : A ⊗[R] A) :
    tensorAction D (p * q) = tensorAction D p * q + p * tensorAction D q := by
  induction p using TensorProduct.inductionOn with
  | add p₁ p₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; abel
  | tmul a b =>
    induction q using TensorProduct.inductionOn with
    | add q₁ q₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; abel
    | tmul c d =>
      simp only [tensorAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hD, TensorProduct.add_tmul, TensorProduct.tmul_add,
        add_mul, mul_add]
      abel

/-- For a derivation on a free algebra, the coderivation equation only needs
to be proved on the letters. -/
theorem IsCoderivation.of_freeAlgebra_generators {X : Type*}
    {Δ : FreeAlgebra R X →ₐ[R] (FreeAlgebra R X ⊗[R] FreeAlgebra R X)}
    {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (hgen : ∀ x, Δ (D (FreeAlgebra.ι R x)) = tensorAction D (Δ (FreeAlgebra.ι R x))) :
    IsCoderivation Δ.toLinearMap D := by
  have hone : D 1 = 0 := by
    have h := hD 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hunit : tensorAction D 1 = 0 := by
    rw [Algebra.TensorProduct.one_def]
    simp [tensorAction, hone]
  apply LinearMap.ext
  intro x
  change Δ (D x) = tensorAction D (Δ x)
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [map_smul, hone, hunit]
  | grade1 x => exact hgen x
  | mul a b ha hb =>
    rw [hD, map_add, map_mul, map_mul, map_mul, ha, hb, tensorAction_leibniz D hD]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Right multiplication by a primitive element is a coderivation for a
multiplicative coproduct. -/
theorem IsCoderivation.mulRight_of_primitive {Δ : A →ₐ[R] A ⊗[R] A} {p : A}
    (hp : Δ p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) :
    IsCoderivation Δ.toLinearMap (LinearMap.mulRight R p) := by
  have h (x : A ⊗[R] A) :
      x * (p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) = tensorAction (LinearMap.mulRight R p) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b =>
      simp [mul_add, tensorAction, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mulRight_apply]
  apply LinearMap.ext
  intro x
  change Δ (x * p) = tensorAction (LinearMap.mulRight R p) (Δ x)
  rw [map_mul, hp, h]

/-- Left multiplication by a primitive element is also a coderivation. -/
theorem IsCoderivation.mulLeft_of_primitive {Δ : A →ₐ[R] A ⊗[R] A} {p : A}
    (hp : Δ p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) :
    IsCoderivation Δ.toLinearMap (LinearMap.mulLeft R p) := by
  have h (x : A ⊗[R] A) :
      (p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) * x = tensorAction (LinearMap.mulLeft R p) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a b =>
      simp [add_mul, tensorAction, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mulLeft_apply]
  apply LinearMap.ext
  intro x
  change Δ (p * x) = tensorAction (LinearMap.mulLeft R p) (Δ x)
  rw [map_mul, hp, h]

end Algebra

end Zlobin2
