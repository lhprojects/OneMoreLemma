import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import OML.Zlobin2.IharaProjection
import OML.Zlobin2.IharaShuffle
import OML.Zlobin2.SeparatorCoproduct

namespace Zlobin2
namespace Ihara

open scoped BigOperators MonoidAlgebra TensorProduct

variable {R : Type*} [CommRing R]

/-- Coefficient of two words in a tensor of free algebras. -/
noncomputable def tensorWordCoefficient (u v : List X) :
    FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map (wordCoefficient u) (wordCoefficient v))

@[simp] theorem tensorWordCoefficient_tmul (u v : List X) (p q : FreeAlgebra R X) :
    tensorWordCoefficient u v (p ⊗ₜ[R] q) = wordCoefficient u p * wordCoefficient v q := by
  simp [tensorWordCoefficient, smul_eq_mul]

private def prependLetter (a : Option X) : FreeAlgebra R X :=
  a.elim 1 (FreeAlgebra.ι R)

private def removeHead [DecidableEq X] (a : Option X) (w : List X) : Option (List X) :=
  match a, w with
  | none, w => some w
  | some _, [] => none
  | some a, b :: w => if a = b then some w else none

private theorem wordCoefficient_prepend [DecidableEq X] (a : Option X) (u : List X)
    (p : FreeAlgebra R X) :
    wordCoefficient u (prependLetter a * p) =
      ((removeHead a u).map (fun u' => wordCoefficient u' p)).getD 0 := by
  cases a with
  | none => simp [prependLetter, removeHead]
  | some a =>
    cases u with
    | nil => simp [prependLetter, removeHead, wordCoefficient_ι_mul_nil]
    | cons b u =>
      by_cases h : a = b <;> simp [prependLetter, removeHead, h, wordCoefficient_ι_mul_cons]

private theorem tensorWordCoefficient_prepend [DecidableEq X] (a b : Option X)
    (u v : List X) (p : FreeAlgebra R X ⊗[R] FreeAlgebra R X) :
    tensorWordCoefficient u v ((prependLetter a ⊗ₜ[R] prependLetter b) * p) =
      ((removeHead a u).bind fun u' => (removeHead b v).map fun v' =>
        tensorWordCoefficient u' v' p).getD 0 := by
  cases hu : removeHead a u <;> cases hv : removeHead b v <;>
    induction p using TensorProduct.inductionOn with
    | tmul p q =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, wordCoefficient_prepend, hu, hv]
    | add p q hp hq => simp_all [mul_add]

@[simp] theorem wordCoefficient_one [DecidableEq X] (w : List X) :
    wordCoefficient w (1 : FreeAlgebra R X) = if w = [] then 1 else 0 :=
  wordCoefficient_monomial w []

private theorem tensorWordCoefficient_one [DecidableEq X] (u v : List X) :
    tensorWordCoefficient u v (1 : FreeAlgebra R X ⊗[R] FreeAlgebra R X) =
      (if u = [] then 1 else 0) * (if v = [] then 1 else 0) := by
  change tensorWordCoefficient u v ((1 : FreeAlgebra R X) ⊗ₜ[R] (1 : FreeAlgebra R X)) = _
  rw [tensorWordCoefficient_tmul, wordCoefficient_one, wordCoefficient_one]

private theorem getD_bind_ite {P : Prop} [Decidable P] (x : X) (f : X → Option Y) (d : Y) :
    ((if P then some x else none).bind f).getD d = if P then (f x).getD d else d := by
  by_cases h : P <;> simp [h]

private theorem getD_ite_some {P : Prop} [Decidable P] (x d : X) :
    (if P then some x else none).getD d = if P then x else d := by
  by_cases h : P <;> simp [h]

theorem shuffleComul_monomial_coefficient (w u v : Word) :
    tensorWordCoefficient u v (shuffleComul (monomial (R := R) w)) =
      (monomialCoproduct none w u v : R) := by
  induction w generalizing u v with
  | nil =>
    change tensorWordCoefficient u v (shuffleComul (1 : IntegralAlgebra R)) = _
    rw [map_one (shuffleComul (R := R)), tensorWordCoefficient_one, monomialCoproduct_nil]
    by_cases hu : u = [] <;> by_cases hv : v = [] <;> simp [hu, hv]
  | cons a w ih =>
    rw [monomial_cons, map_mul, show shuffleComul (FreeAlgebra.ι R a) = _ from
      shufflePrimitive_letter a, add_mul, map_add]
    have h₁ := tensorWordCoefficient_prepend (R := R) (some a) none u v
      (shuffleComul (monomial w))
    have h₂ := tensorWordCoefficient_prepend (R := R) none (some a) u v
      (shuffleComul (monomial w))
    simp only [prependLetter, Option.elim_some, Option.elim_none] at h₁ h₂
    rw [h₁, h₂, monomialCoproduct_cons]
    cases u with
    | nil =>
      cases v with
      | nil => simp [removeHead]
      | cons b v => by_cases h : a = b <;> simp [removeHead, h, ih]
    | cons b u =>
      cases v with
      | nil => by_cases h : a = b <;> simp [removeHead, h, ih]
      | cons c v =>
        by_cases hab : a = b <;> by_cases hac : a = c <;>
          simp [removeHead, hab, hac, ih, getD_bind_ite, getD_ite_some]

private theorem mergedTensor_coefficient (k : ℕ) (s : Bool) (a b : Block)
    (u v : List Block) (p : HarmonicAlgebra R ⊗[R] HarmonicAlgebra R) :
    (∑ j ∈ Finset.range k, ∑ e : Bool,
      tensorWordCoefficient (a :: u) (b :: v)
        ((FreeAlgebra.ι R (j, e) ⊗ₜ[R] FreeAlgebra.ι R (k - (j + 1), s ^^ e)) * p)) =
      if (k, s) = mergeBlock a b then tensorWordCoefficient u v p else 0 := by
  have h (j : ℕ) (e : Bool) :
      tensorWordCoefficient (a :: u) (b :: v)
        ((FreeAlgebra.ι R (j, e) ⊗ₜ[R] FreeAlgebra.ι R (k - (j + 1), s ^^ e)) * p) =
        if (j, e) = a ∧ (k - (j + 1), s ^^ e) = b then tensorWordCoefficient u v p else 0 := by
    rw [← show prependLetter (R := R) (some (j, e)) = FreeAlgebra.ι R (j, e) by rfl,
      ← show prependLetter (R := R) (some (k - (j + 1), s ^^ e)) =
        FreeAlgebra.ι R (k - (j + 1), s ^^ e) by rfl, tensorWordCoefficient_prepend]
    by_cases h₁ : (j, e) = a <;> by_cases h₂ : (k - (j + 1), s ^^ e) = b <;>
      simp [removeHead, h₁, h₂]
  simp only [h]
  by_cases ha : a.1 < k
  · rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_range.mpr ha)]
    · rw [Finset.sum_eq_single_of_mem a.2 (Finset.mem_univ _)]
      · rcases a with ⟨i, c⟩
        rcases b with ⟨j, d⟩
        simp only [true_and, Prod.mk.injEq, mergeBlock, mergeSize]
        have hwt : k - (i + 1) = j ↔ k = i + j + 1 := by
          change i < k at ha
          omega
        have hsign : (s ^^ c) = d ↔ s = (c ^^ d) := by cases s <;> cases c <;> cases d <;> decide
        simp only [hwt, hsign]
      · intro e _ he
        have hne : (a.1, e) ≠ a := fun h => he (congrArg Prod.snd h)
        simp [hne]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro e _
      have hne : (j, e) ≠ a := fun h => hj (congrArg Prod.fst h)
      simp [hne]
  · have hne : (k, s) ≠ mergeBlock a b := by
      intro h
      have hw : k = a.1 + b.1 + 1 := congrArg Prod.fst h
      omega
    rw [ite_eq_right hne]
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro e _
    have hne' : (j, e) ≠ a := by
      intro h
      have he := congrArg Prod.fst h
      have hl := Finset.mem_range.mp hj
      omega
    simp [hne']

theorem harmonicComul_monomial_coefficient (w u v : List Block) :
    tensorWordCoefficient u v (harmonicComul (monomial (R := R) w)) =
      (monomialCoproduct (some mergeBlock) w u v : R) := by
  induction w generalizing u v with
  | nil =>
    change tensorWordCoefficient u v (harmonicComul (1 : HarmonicAlgebra R)) = _
    rw [map_one (harmonicComul (R := R)), tensorWordCoefficient_one, monomialCoproduct_nil]
    by_cases hu : u = [] <;> by_cases hv : v = [] <;> simp [hu, hv]
  | cons a w ih =>
    obtain ⟨k, s⟩ := a
    rw [monomial_cons, map_mul, harmonicComul_block]
    simp only [add_mul, Finset.sum_mul, map_add, map_sum]
    let p := harmonicComul (monomial (R := R) w)
    have h₁ := tensorWordCoefficient_prepend (R := R) (some (k, s)) none u v p
    have h₂ := tensorWordCoefficient_prepend (R := R) none (some (k, s)) u v p
    simp only [prependLetter, Option.elim_some, Option.elim_none, p] at h₁ h₂
    rw [h₁, h₂, monomialCoproduct_cons]
    have h₃ (j : ℕ) (e : Bool) :=
      tensorWordCoefficient_prepend (R := R) (some (j, e)) (some (k - (j + 1), s ^^ e)) u v p
    simp only [prependLetter, Option.elim_some, p] at h₃
    cases u with
    | nil =>
      cases v with
      | nil => simp [h₃, removeHead]
      | cons b v => by_cases h : (k, s) = b <;> simp [h₃, removeHead, h, ih]
    | cons a u =>
      cases v with
      | nil => by_cases h : (k, s) = a <;> simp [h₃, removeHead, h, ih]
      | cons b v =>
        rw [mergedTensor_coefficient]
        by_cases ha : (k, s) = a <;> by_cases hb : (k, s) = b <;>
          by_cases hm : (k, s) = mergeBlock a b <;>
          simp [removeHead, ha, hb, hm, ih, getD_bind_ite, getD_ite_some]

private theorem sum_wordCoefficient_monomial [DecidableEq X] (w : List X) (ws : List (List X)) :
    (ws.map fun u => wordCoefficient u (monomial (R := R) w)).sum = (ws.count w : R) := by
  induction ws with
  | nil => simp
  | cons u ws ih =>
    simp only [wordCoefficient_monomial] at ih
    by_cases h : u = w <;> simp [h, ih, add_comm]

private theorem coproduct_coefficient [DecidableEq X]
    (Δ : FreeAlgebra R X →ₐ[R] (FreeAlgebra R X ⊗[R] FreeAlgebra R X))
    (merge : Option (X → X → X))
    (hmonomial : ∀ w u v, tensorWordCoefficient u v (Δ (monomial w)) =
      (monomialCoproduct merge w u v : R)) (p : FreeAlgebra R X) (u v : List X) :
    tensorWordCoefficient u v (Δ p) =
      ((products merge u v).map fun w => wordCoefficient w p).sum := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb, List.sum_map_add]
  | hsmul r a ha =>
    simp only [map_smul, ha]
    generalize products merge u v = ws
    induction ws with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]
  | hword w => rw [hmonomial, monomialCoproduct_eq_count, sum_wordCoefficient_monomial]

theorem shuffleComul_coefficient (p : IntegralAlgebra R) (u v : Word) :
    tensorWordCoefficient u v (shuffleComul p) =
      ((shuffle u v).map fun w => wordCoefficient w p).sum :=
  coproduct_coefficient shuffleComul none shuffleComul_monomial_coefficient p u v

theorem harmonicComul_coefficient (p : HarmonicAlgebra R) (u v : List Block) :
    tensorWordCoefficient u v (harmonicComul p) =
      ((stuffle u v).map fun w => wordCoefficient w p).sum :=
  coproduct_coefficient harmonicComul (some mergeBlock) harmonicComul_monomial_coefficient p u v

private noncomputable def tensorWordCoordinates :
    (FreeAlgebra R X ⊗[R] FreeAlgebra R X) ≃ₗ[R] R[FreeMonoid X × FreeMonoid X] :=
  let e := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toLinearEquiv
  (TensorProduct.congr e e).trans (MonoidAlgebra.tensorEquiv R)

private theorem tensorWordCoordinates_coefficient [DecidableEq X] (u v : List X)
    (p : FreeAlgebra R X ⊗[R] FreeAlgebra R X) :
    (tensorWordCoordinates p).coeff (FreeMonoid.ofList u, FreeMonoid.ofList v) =
      tensorWordCoefficient u v p := by
  induction p using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul a b =>
    induction a using induction_words with
    | hzero => simp
    | hadd a a' ha ha' => simp [TensorProduct.add_tmul, ha, ha']
    | hsmul r a ha =>
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, MonoidAlgebra.coeff_smul_apply, ha]
    | hword w =>
      induction b using induction_words with
      | hzero => simp
      | hadd b b' hb hb' => simp [TensorProduct.tmul_add, hb, hb']
      | hsmul r b hb => simp [TensorProduct.tmul_smul, hb]
      | hword z =>
        simp only [tensorWordCoordinates, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          AlgEquiv.toLinearEquiv_apply, equiv_monomial, MonoidAlgebra.tensorEquiv_single_tmul_single,
          mul_one, tensorWordCoefficient_tmul, wordCoefficient_monomial]
        classical
        by_cases hu : u = w <;> by_cases hv : v = z <;> simp [hu, hv]

theorem tensorWordCoefficient_ext [DecidableEq X] {p q : FreeAlgebra R X ⊗[R] FreeAlgebra R X}
    (h : ∀ u v, tensorWordCoefficient u v p = tensorWordCoefficient u v q) : p = q := by
  apply tensorWordCoordinates.injective
  apply MonoidAlgebra.ext
  ext ⟨u, v⟩
  simpa only [FreeMonoid.ofList_toList] using
    (tensorWordCoordinates_coefficient u.toList v.toList p).trans
      ((h _ _).trans (tensorWordCoordinates_coefficient u.toList v.toList q).symm)

private theorem primitive_iff_pairings [DecidableEq X]
    (Δ : FreeAlgebra R X →ₐ[R] (FreeAlgebra R X ⊗[R] FreeAlgebra R X))
    (merge : Option (X → X → X)) (p : FreeAlgebra R X)
    (hcoeff : ∀ u v, tensorWordCoefficient u v (Δ p) =
      ((products merge u v).map fun w => wordCoefficient w p).sum) :
    (Δ p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) ↔ wordCoefficient [] p = 0 ∧
      ∀ u v, u ≠ [] → v ≠ [] → ((products merge u v).map fun w => wordCoefficient w p).sum = 0 := by
  constructor
  · intro h
    have h' (u v : List X) := congrArg (tensorWordCoefficient u v) h
    have hzero := h' [] []
    simp [hcoeff, products.eq_1, wordCoefficient_one] at hzero
    refine ⟨hzero, ?_⟩
    intro u v hu hv
    simpa [hcoeff, wordCoefficient_one, hu, hv] using h' u v
  · rintro ⟨hzero, hpair⟩
    apply tensorWordCoefficient_ext
    intro u v
    simp only [hcoeff, map_add, tensorWordCoefficient_tmul, wordCoefficient_one]
    cases u with
    | nil => cases v <;> simp [hzero, products.eq_1]
    | cons a u =>
      cases v with
      | nil => simp [products_nil_right]
      | cons b v => simpa using hpair (a :: u) (b :: v) (by simp) (by simp)

theorem harmonicPrimitive_iff (p : HarmonicAlgebra R) :
    HarmonicPrimitive p ↔ wordCoefficient [] p = 0 ∧
      ∀ u v, u ≠ [] → v ≠ [] → ((stuffle u v).map fun w => wordCoefficient w p).sum = 0 :=
  primitive_iff_pairings harmonicComul (some mergeBlock) p (harmonicComul_coefficient p)

theorem shufflePrimitive_iff (p : IntegralAlgebra R) :
    ShufflePrimitive p ↔ wordCoefficient [] p = 0 ∧
      ∀ u v, u ≠ [] → v ≠ [] → ((shuffle u v).map fun w => wordCoefficient w p).sum = 0 :=
  primitive_iff_pairings shuffleComul none p (shuffleComul_coefficient p)

theorem sum_int_coefficients {X : Type*} (f : X → ℤ) (w : List X) :
    ((w.map fun x => (f x : R)).sum) = ((w.map f).sum : R) := by
  induction w with
  | nil => simp
  | cons x w ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]

theorem harmonicPrimitive_of_intCoefficients {p : HarmonicAlgebra R} {f : List Block → ℤ}
    (hc : ∀ w, wordCoefficient w p = (f w : R)) (hp : PrimitiveCoproduct (some mergeBlock) f) :
    HarmonicPrimitive p := by
  obtain ⟨hzero, hpair⟩ := (primitiveCoproduct_iff ..).mp hp
  refine (harmonicPrimitive_iff p).mpr ⟨by simp [hc, hzero], ?_⟩
  intro u v hu hv
  simp only [hc, sum_int_coefficients, show ((stuffle u v).map f).sum = 0 from hpair u v hu hv,
    Int.cast_zero]

theorem shufflePrimitive_of_intCoefficients {p : IntegralAlgebra R} {f : Word → ℤ}
    (hc : ∀ w, wordCoefficient w p = (f w : R)) (hp : PrimitiveCoproduct none f) :
    ShufflePrimitive p := by
  obtain ⟨hzero, hpair⟩ := (primitiveCoproduct_iff ..).mp hp
  refine (shufflePrimitive_iff p).mpr ⟨by simp [hc, hzero], ?_⟩
  intro u v hu hv
  simp only [hc, sum_int_coefficients, show ((shuffle u v).map f).sum = 0 from hpair u v hu hv,
    Int.cast_zero]

private noncomputable def integralSlice (w : Word) : IntegralAlgebra R ⊗[R] IntegralAlgebra R →ₗ[R]
    IntegralAlgebra R :=
  (TensorProduct.lid R _).toLinearMap.comp (TensorProduct.map (wordCoefficient w) LinearMap.id)

@[simp] private theorem integralSlice_tmul (w : Word) (p q : IntegralAlgebra R) :
    integralSlice w (p ⊗ₜ[R] q) = wordCoefficient w p • q := by simp [integralSlice]

private theorem integralSlice_generator_right (w : Word) (a : Letter)
    (t : IntegralAlgebra R ⊗[R] IntegralAlgebra R) :
    integralSlice w ((1 ⊗ₜ[R] FreeAlgebra.ι R a) * t) = FreeAlgebra.ι R a * integralSlice w t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm]

private theorem integralSlice_nil_generator_left (a : Letter)
    (t : IntegralAlgebra R ⊗[R] IntegralAlgebra R) :
    integralSlice [] ((FreeAlgebra.ι R a ⊗ₜ[R] 1) * t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_zero]
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, wordCoefficient_ι_mul_nil]

private theorem integralSlice_zero_generator_left (a : Letter)
    (t : IntegralAlgebra R ⊗[R] IntegralAlgebra R) :
    integralSlice [Letter.zero] ((FreeAlgebra.ι R a ⊗ₜ[R] 1) * t) =
      if a = .zero then integralSlice [] t else 0 := by
  by_cases h : a = .zero <;> simp only [h, ↓reduceIte]
  · induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, wordCoefficient_ι_mul_cons]
  · induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_zero]
    | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, wordCoefficient_ι_mul_cons, h]

private theorem integralSlice_nil_shuffleComul_word (w : Word) :
    integralSlice [] (shuffleComul (monomial (R := R) w)) = monomial w := by
  induction w with
  | nil =>
    change integralSlice [] (shuffleComul (1 : IntegralAlgebra R)) = 1
    rw [map_one (shuffleComul (R := R)), Algebra.TensorProduct.one_def, integralSlice_tmul]
    simp
  | cons a w ih =>
    rw [monomial_cons, map_mul, show shuffleComul (FreeAlgebra.ι R a) = _ from
      shufflePrimitive_letter a, add_mul, map_add, integralSlice_nil_generator_left,
      integralSlice_generator_right, ih, zero_add]

theorem zeroDerivative_eq_integralSlice (p : IntegralAlgebra R) :
    zeroDerivative p = integralSlice [Letter.zero] (shuffleComul p) := by
  suffices h : zeroDerivative = (integralSlice [Letter.zero]).comp shuffleComul.toLinearMap from
    LinearMap.congr_fun h p
  apply linear_ext_words
  intro w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction w with
  | nil =>
    change zeroDerivative (1 : IntegralAlgebra R) = integralSlice [Letter.zero] (shuffleComul 1)
    rw [map_one (shuffleComul (R := R)), Algebra.TensorProduct.one_def, integralSlice_tmul]
    simp
  | cons a w ih =>
    rw [monomial_cons, zeroDerivative_mul, map_mul, show shuffleComul (FreeAlgebra.ι R a) = _ from
      shufflePrimitive_letter a, add_mul, map_add, integralSlice_zero_generator_left,
      integralSlice_generator_right, integralSlice_nil_shuffleComul_word, ← ih]
    cases a <;> simp

theorem ShufflePrimitive.zeroDerivative_eq_zero {p : IntegralAlgebra R}
    (hp : ShufflePrimitive p) (h : wordCoefficient [Letter.zero] p = 0) : zeroDerivative p = 0 := by
  unfold ShufflePrimitive at hp
  rw [zeroDerivative_eq_integralSlice, hp, map_add, integralSlice_tmul, integralSlice_tmul, h]
  simp

end Ihara
end Zlobin2
