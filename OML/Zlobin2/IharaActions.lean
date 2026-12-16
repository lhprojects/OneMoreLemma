import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.NoncommRing
import OML.Zlobin2.Words

namespace Zlobin2

section FreeDerivation

variable {R : Type*} [CommRing R] {X : Type*}

private def derivationGenerator (d : X → FreeAlgebra R X) (x : X) :
    TrivSqZeroExt (FreeAlgebra R X) (FreeAlgebra R X) := ⟨FreeAlgebra.ι R x, d x⟩

private noncomputable def derivationLift (d : X → FreeAlgebra R X) :
    FreeAlgebra R X →ₐ[R] TrivSqZeroExt (FreeAlgebra R X) (FreeAlgebra R X) :=
  FreeAlgebra.lift R (derivationGenerator d)

/-- Extend assigned values on the letters by the noncommutative Leibniz rule. -/
noncomputable def freeDerivation (d : X → FreeAlgebra R X) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (LinearMap.snd R _ _).comp (derivationLift d).toLinearMap

@[simp] theorem freeDerivation_ι (d : X → FreeAlgebra R X) (x : X) :
    freeDerivation d (FreeAlgebra.ι R x) = d x := by
  change (derivationLift d (FreeAlgebra.ι R x)).snd = d x
  rw [derivationLift, FreeAlgebra.lift_ι_apply]
  rfl

theorem freeDerivation_mul (d : X → FreeAlgebra R X) (a b : FreeAlgebra R X) :
    freeDerivation d (a * b) = freeDerivation d a * b + a * freeDerivation d b := by
  have hfst : (TrivSqZeroExt.fstHom R _ _).comp (derivationLift d) = AlgHom.id R _ := by
    ext x
    change (derivationLift d (FreeAlgebra.ι R x)).fst = FreeAlgebra.ι R x
    rw [derivationLift, FreeAlgebra.lift_ι_apply]
    rfl
  have h (x : FreeAlgebra R X) : (derivationLift d x).fst = x := DFunLike.congr_fun hfst x
  change (derivationLift d (a * b)).snd = (derivationLift d a).snd * b + a * (derivationLift d b).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, h, h, smul_eq_mul, op_smul_eq_mul, add_comm]

@[simp] theorem freeDerivation_algebraMap (d : X → FreeAlgebra R X) (r : R) :
    freeDerivation d (algebraMap R (FreeAlgebra R X) r) = 0 := by
  change (derivationLift d (algebraMap R (FreeAlgebra R X) r)).snd = 0
  rw [AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl']
  rfl

@[simp] theorem freeDerivation_one (d : X → FreeAlgebra R X) : freeDerivation d 1 = 0 := by
  simpa only [map_one] using freeDerivation_algebraMap d (1 : R)

theorem freeDerivation_ext {D E : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (hE : ∀ a b, E (a * b) = E a * b + a * E b)
    (hgen : ∀ x, D (FreeAlgebra.ι R x) = E (FreeAlgebra.ι R x)) : D = E := by
  have unit_zero (F : FreeAlgebra R X →ₗ[R] FreeAlgebra R X)
      (hF : ∀ a b, F (a * b) = F a * b + a * F b) : F 1 = 0 := by
    have h := hF 1 1
    simp only [one_mul, mul_one] at h
    exact left_eq_add.mp h
  apply LinearMap.ext
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, unit_zero D hD, unit_zero E hE]
  | grade1 x => exact hgen x
  | mul a b ha hb => rw [hD, hE, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end FreeDerivation

namespace Ihara

variable {R : Type*} [CommRing R]

abbrev IntegralAlgebra (R : Type*) [CommRing R] := FreeAlgebra R Letter

def twistLetter (s : Bool) : Letter → Letter
  | .zero => .zero
  | .sign c => .sign (s ^^ c)

/-- Multiplication of all nonzero colors by a sign. -/
def twist (s : Bool) : IntegralAlgebra R →ₐ[R] IntegralAlgebra R :=
  FreeAlgebra.lift R (FreeAlgebra.ι R ∘ twistLetter s)

@[simp] theorem twist_zeroLetter (s : Bool) :
    twist s (FreeAlgebra.ι R Letter.zero) = FreeAlgebra.ι R Letter.zero :=
  FreeAlgebra.lift_ι_apply _ _

@[simp] theorem twist_signLetter (s c : Bool) :
    twist s (FreeAlgebra.ι R (Letter.sign c)) = FreeAlgebra.ι R (Letter.sign (s ^^ c)) :=
  FreeAlgebra.lift_ι_apply _ _

@[simp] theorem twist_false (f : IntegralAlgebra R) : twist false f = f := by
  have h : twist false = AlgHom.id R _ := by
    ext x
    cases x <;> simp
  rw [h, AlgHom.id_apply]

theorem twist_comp_apply (s c : Bool) (f : IntegralAlgebra R) :
    twist s (twist c f) = twist (s ^^ c) f := by
  have h : (twist s).comp (twist c) = (twist (s ^^ c) : IntegralAlgebra R →ₐ[R] _) := by
    ext x
    cases x with
    | zero => simp
    | sign t => simp
  exact DFunLike.congr_fun h f

/-- Racinet's derivation attached to an integral polynomial. -/
noncomputable def der (f : IntegralAlgebra R) : IntegralAlgebra R →ₗ[R] IntegralAlgebra R :=
  freeDerivation fun x => match x with
    | .zero => 0
    | .sign c => FreeAlgebra.ι R x * twist c f - twist c f * FreeAlgebra.ι R x

@[simp] theorem der_zeroLetter (f : IntegralAlgebra R) : der f (FreeAlgebra.ι R Letter.zero) = 0 :=
  freeDerivation_ι _ _

@[simp] theorem der_signLetter (f : IntegralAlgebra R) (c : Bool) :
    der f (FreeAlgebra.ι R (Letter.sign c)) =
      FreeAlgebra.ι R (Letter.sign c) * twist c f - twist c f * FreeAlgebra.ι R (Letter.sign c) :=
  freeDerivation_ι _ _

theorem der_mul (f a b : IntegralAlgebra R) : der f (a * b) = der f a * b + a * der f b :=
  freeDerivation_mul _ _ _

@[simp] theorem der_one (f : IntegralAlgebra R) : der f 1 = 0 := freeDerivation_one _

@[simp] theorem der_algebraMap (f : IntegralAlgebra R) (r : R) :
    der f (algebraMap R (IntegralAlgebra R) r) = 0 := freeDerivation_algebraMap _ _

theorem der_twist (f a : IntegralAlgebra R) (s : Bool) :
    der f (twist s a) = twist s (der f a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x =>
    cases x with
    | zero => simp
    | sign c => simp [twist_comp_apply]
  | mul a b ha hb => simp only [map_mul, der_mul, ha, hb, map_add]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem der_add (f g : IntegralAlgebra R) : der (f + g) = der f + der g := by
  apply freeDerivation_ext (der_mul _)
  · intro a b
    simp only [LinearMap.add_apply, der_mul, add_mul, mul_add]
    abel
  · intro x
    cases x with
    | zero => simp
    | sign c => simp only [der_signLetter, map_add, mul_add, add_mul, LinearMap.add_apply]; abel

/-- Ihara bracket and its left action on integral words. -/
noncomputable def bracket (f g : IntegralAlgebra R) : IntegralAlgebra R :=
  f * g - g * f + der f g - der g f

noncomputable def action (f : IntegralAlgebra R) : IntegralAlgebra R →ₗ[R] IntegralAlgebra R :=
  LinearMap.mulLeft R f + der f

theorem action_apply (f a : IntegralAlgebra R) : action f a = f * a + der f a := rfl

theorem action_add (f g : IntegralAlgebra R) : action (f + g) = action f + action g := by
  apply LinearMap.ext
  intro a
  have h := LinearMap.congr_fun (der_add f g) a
  simp only [LinearMap.add_apply] at h
  simp only [LinearMap.add_apply, action_apply, h, add_mul]
  abel

@[simp] theorem action_one (f : IntegralAlgebra R) : action f 1 = f := by
  simp [action_apply]

private theorem der_correction (r : R) (n : ℕ) :
    der (r • (FreeAlgebra.ι R (Letter.sign false)) ^ n) = 0 := by
  apply freeDerivation_ext (der_mul _)
  · simp
  · intro x
    cases x with
    | zero => simp
    | sign c =>
      have h := ((Commute.refl (FreeAlgebra.ι R (Letter.sign c))).pow_right n).eq
      simp only [der_signLetter, map_smul, map_pow, twist_signLetter, Bool.xor_false,
        mul_smul_comm, smul_mul_assoc, h, sub_self, LinearMap.zero_apply]

theorem action_correction (r : R) (n : ℕ) :
    action (r • (FreeAlgebra.ι R (Letter.sign false)) ^ n) =
      LinearMap.mulLeft R (r • (FreeAlgebra.ι R (Letter.sign false)) ^ n) := by
  simp only [action, der_correction, add_zero]

theorem action_positive_mul (f a : IntegralAlgebra R) :
    action f (FreeAlgebra.ι R (Letter.sign false) * a) =
      FreeAlgebra.ι R (Letter.sign false) * action f a := by
  simp only [action_apply, der_mul, der_signLetter, twist_false]
  noncomm_ring

theorem action_positive_pow_mul (f a : IntegralAlgebra R) (n : ℕ) :
    action f ((FreeAlgebra.ι R (Letter.sign false)) ^ n * a) =
      (FreeAlgebra.ι R (Letter.sign false)) ^ n * action f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, action_positive_mul, ih, ← mul_assoc]

theorem action_commutes_correction (f : IntegralAlgebra R) (r : R) (n : ℕ) :
    (action f).comp (action (r • (FreeAlgebra.ι R (Letter.sign false)) ^ n)) =
      (action (r • (FreeAlgebra.ι R (Letter.sign false)) ^ n)).comp (action f) := by
  rw [action_correction]
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul_assoc, map_smul,
    action_positive_pow_mul]

private theorem der_commutator (f g : IntegralAlgebra R) :
    (der f).comp (der g) - (der g).comp (der f) = der (bracket f g) := by
  apply freeDerivation_ext
  · intro a b
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, der_mul, map_add]
    noncomm_ring
  · exact der_mul _
  · intro x
    cases x with
    | zero => simp
    | sign c =>
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, der_signLetter, map_sub, der_mul,
        der_twist, bracket, map_mul, map_add]
      noncomm_ring

/-- The Ihara action takes the bracket to the commutator of actions. -/
theorem action_bracket (f g : IntegralAlgebra R) :
    action (bracket f g) = (action f).comp (action g) - (action g).comp (action f) := by
  apply LinearMap.ext
  intro a
  have h := LinearMap.congr_fun (der_commutator f g) a
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
  rw [action_apply, ← h, bracket]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, action_apply, map_add, der_mul]
  noncomm_ring

theorem bracket_add_corrections (f g : IntegralAlgebra R) (r s : R) (m n : ℕ) :
    bracket (f + r • (FreeAlgebra.ι R (Letter.sign false)) ^ m)
      (g + s • (FreeAlgebra.ι R (Letter.sign false)) ^ n) = bracket f g := by
  let c := r • (FreeAlgebra.ι R (Letter.sign false)) ^ m
  let d := s • (FreeAlgebra.ι R (Letter.sign false)) ^ n
  change bracket (f + c) (g + d) = bracket f g
  have h : action (bracket (f + c) (g + d)) = action (bracket f g) := by
    rw [action_bracket, action_bracket, action_add, action_add]
    simp only [LinearMap.add_comp, LinearMap.comp_add]
    have hfd : (action f).comp (action d) = (action d).comp (action f) :=
      action_commutes_correction f s n
    have hgc : (action g).comp (action c) = (action c).comp (action g) :=
      action_commutes_correction g r m
    have hcd : (action c).comp (action d) = (action d).comp (action c) :=
      action_commutes_correction c s n
    rw [hfd, hgc, hcd]
    abel
  simpa only [action_one] using LinearMap.congr_fun h 1

/-- Partial derivative in the zero letter, as in Racinet §4.2.1. -/
noncomputable def zeroDerivative : IntegralAlgebra R →ₗ[R] IntegralAlgebra R :=
  freeDerivation fun x => match x with
    | .zero => 1
    | .sign _ => 0

@[simp] theorem zeroDerivative_zeroLetter : zeroDerivative (FreeAlgebra.ι R Letter.zero) = 1 :=
  freeDerivation_ι _ _

@[simp] theorem zeroDerivative_signLetter (s : Bool) :
    zeroDerivative (FreeAlgebra.ι R (Letter.sign s)) = 0 := freeDerivation_ι _ _

theorem zeroDerivative_mul (a b : IntegralAlgebra R) :
    zeroDerivative (a * b) = zeroDerivative a * b + a * zeroDerivative b := freeDerivation_mul _ _ _

@[simp] theorem zeroDerivative_algebraMap (r : R) :
    zeroDerivative (algebraMap R (IntegralAlgebra R) r) = 0 := freeDerivation_algebraMap _ _

@[simp] theorem zeroDerivative_one : zeroDerivative (1 : IntegralAlgebra R) = 0 := freeDerivation_one _

theorem zeroDerivative_twist (s : Bool) (a : IntegralAlgebra R) :
    zeroDerivative (twist s a) = twist s (zeroDerivative a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => cases x <;> simp
  | mul a b ha hb => simp only [map_mul, zeroDerivative_mul, ha, hb, map_add]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem zeroDerivative_pow_succ (n : ℕ) :
    zeroDerivative ((FreeAlgebra.ι R Letter.zero) ^ (n + 1)) =
      (n + 1) • (FreeAlgebra.ι R Letter.zero) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := map_nsmul (LinearMap.mulRight R (FreeAlgebra.ι R Letter.zero)) (n + 1)
      ((FreeAlgebra.ι R Letter.zero) ^ n)
    simp only [LinearMap.mulRight_apply] at hn
    rw [pow_succ _ (n + 1), zeroDerivative_mul, ih, zeroDerivative_zeroLetter,
      mul_one, hn, ← pow_succ]
    simp only [add_nsmul, one_nsmul]

theorem zeroDerivative_der {f : IntegralAlgebra R} (hf : zeroDerivative f = 0)
    (a : IntegralAlgebra R) : zeroDerivative (der f a) = der f (zeroDerivative a) := by
  have h : zeroDerivative.comp (der f) - (der f).comp zeroDerivative = 0 := by
    apply freeDerivation_ext
    · intro a b
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, zeroDerivative_mul, der_mul, map_add]
      noncomm_ring
    · simp
    · intro x
      cases x with
      | zero => simp
      | sign c =>
        simp [zeroDerivative_mul, zeroDerivative_twist, hf]
  exact sub_eq_zero.mp (LinearMap.congr_fun h a)

theorem zeroDerivative_bracket {f g : IntegralAlgebra R} (hf : zeroDerivative f = 0)
    (hg : zeroDerivative g = 0) : zeroDerivative (bracket f g) = 0 := by
  simp [bracket, zeroDerivative_mul, hf, hg, zeroDerivative_der hf, zeroDerivative_der hg]

/-- Kill the negative color in the integral alphabet. -/
def includePositive : IntegralAlgebra ℚ →ₐ[ℚ] IntegralAlgebra ℚ :=
  FreeAlgebra.lift ℚ fun x => match x with
    | .zero => FreeAlgebra.ι ℚ Letter.zero
    | .sign false => FreeAlgebra.ι ℚ (Letter.sign false)
    | .sign true => 0

@[simp] theorem includePositive_zeroLetter : includePositive (FreeAlgebra.ι ℚ Letter.zero) = FreeAlgebra.ι ℚ Letter.zero := FreeAlgebra.lift_ι_apply _ _
@[simp] theorem includePositive_positiveLetter : includePositive (FreeAlgebra.ι ℚ (Letter.sign false)) = FreeAlgebra.ι ℚ (Letter.sign false) := FreeAlgebra.lift_ι_apply _ _
@[simp] theorem includePositive_negativeLetter : includePositive (FreeAlgebra.ι ℚ (Letter.sign true)) = 0 := FreeAlgebra.lift_ι_apply _ _

theorem includePositive_der (f g : IntegralAlgebra ℚ) :
    includePositive (der f g) = der (includePositive f) (includePositive g) := by
  induction g using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x =>
    cases x with
    | zero => simp
    | sign s => cases s <;> simp [map_sub, map_mul]
  | mul u v hu hv => simp only [der_mul, map_mul, map_add, hu, hv]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem includePositive_bracket (f g : IntegralAlgebra ℚ) :
    includePositive (bracket f g) = bracket (includePositive f) (includePositive g) := by
  simp [bracket, includePositive_der]

end Ihara

end Zlobin2
