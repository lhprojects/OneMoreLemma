import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import OML.Zlobin2.IharaActions
import OML.Zlobin2.IharaHarmonic

namespace Zlobin2
namespace Ihara

open scoped MonoidAlgebra

variable {R : Type*} [CommRing R]

/-- A word in the letter generators of a free algebra. -/
def monomial (w : List X) : FreeAlgebra R X := (w.map (FreeAlgebra.ι R)).prod

@[simp] theorem monomial_nil : monomial (R := R) ([] : List X) = 1 := rfl

@[simp] theorem monomial_cons (x : X) (w : List X) :
    monomial (R := R) (x :: w) = FreeAlgebra.ι R x * monomial w := rfl

theorem monomial_append (u v : List X) :
    monomial (R := R) (u ++ v) = monomial u * monomial v := by
  simp [monomial]

private noncomputable def wordCoordinates : FreeAlgebra R X ≃ₗ[R] (FreeMonoid X →₀ R) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv R)

theorem equiv_monomial (w : List X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (monomial (R := R) w) =
      MonoidAlgebra.single (FreeMonoid.ofList w) (1 : R) := by
  change _ = MonoidAlgebra.of R (FreeMonoid X) (FreeMonoid.ofList w)
  induction w with
  | nil => rw [monomial_nil, map_one, FreeMonoid.ofList_nil, map_one]
  | cons x w ih =>
    rw [monomial_cons, map_mul, ih, FreeMonoid.ofList_cons, map_mul]
    congr 1
    exact FreeAlgebra.lift_ι_apply _ _

private theorem wordCoordinates_monomial (w : List X) :
    wordCoordinates (monomial (R := R) w) = Finsupp.single (FreeMonoid.ofList w) 1 :=
  congrArg MonoidAlgebra.coeff (equiv_monomial w)

private theorem wordCoordinates_symm_single (w : FreeMonoid X) :
    wordCoordinates.symm (Finsupp.single w 1) = monomial (R := R) (FreeMonoid.toList w) := by
  apply wordCoordinates.injective
  simp [wordCoordinates_monomial]

/-- Coefficient of a word in the free algebra. -/
noncomputable def wordCoefficient (w : List X) : FreeAlgebra R X →ₗ[R] R :=
  (Finsupp.lapply (FreeMonoid.ofList w)).comp wordCoordinates.toLinearMap

@[simp] theorem wordCoefficient_monomial [DecidableEq X] (u v : List X) :
    wordCoefficient u (monomial (R := R) v) = if u = v then 1 else 0 := by
  classical
  simp [wordCoefficient, wordCoordinates_monomial, Finsupp.single_apply, eq_comm]

/-- Linear induction using concatenation monomials as the word basis. -/
theorem induction_words {P : FreeAlgebra R X → Prop}
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ r : R, ∀ a, P a → P (r • a)) (hword : ∀ w, P (monomial w))
    (a : FreeAlgebra R X) : P a := by
  have h (c : FreeMonoid X →₀ R) : P (wordCoordinates.symm c) := by
    induction c using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using hzero
    | add f g hf hg => simpa only [map_add] using hadd _ _ hf hg
    | single w r =>
      rw [← Finsupp.smul_single_one, map_smul, wordCoordinates_symm_single]
      exact hsmul _ _ (hword _)
  simpa only [LinearEquiv.symm_apply_apply] using h (wordCoordinates a)

theorem wordCoefficient_ι_mul_nil [DecidableEq X] (x : X) (p : FreeAlgebra R X) :
    wordCoefficient [] (FreeAlgebra.ι R x * p) = 0 := by
  induction p using induction_words with
  | hzero => simp
  | hadd a b ha hb => simp only [mul_add, map_add, ha, hb, add_zero]
  | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha, smul_zero]
  | hword w =>
    rw [← monomial_cons, wordCoefficient_monomial]
    rfl

theorem wordCoefficient_ι_mul_cons [DecidableEq X] (x y : X) (w : List X) (p : FreeAlgebra R X) :
    wordCoefficient (y :: w) (FreeAlgebra.ι R x * p) = if x = y then wordCoefficient w p else 0 := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl]
    induction p using induction_words with
    | hzero => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
    | hword v => simp [← monomial_cons]
  · rw [ite_eq_right h]
    induction p using induction_words with
    | hzero => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb, add_zero]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha, smul_zero]
    | hword v => simp [← monomial_cons, Ne.symm h]

/-- Linearly extend a function defined on words. -/
noncomputable def extendOnWords {M : Type*} [AddCommMonoid M] [Module R M]
    (f : List X → M) : FreeAlgebra R X →ₗ[R] M :=
  (Finsupp.linearCombination R (fun w : FreeMonoid X => f (FreeMonoid.toList w))).comp
    wordCoordinates.toLinearMap

@[simp] theorem extendOnWords_monomial {M : Type*} [AddCommMonoid M] [Module R M]
    (f : List X → M) (w : List X) : extendOnWords f (monomial (R := R) w) = f w := by
  change Finsupp.linearCombination R _ (wordCoordinates (monomial w)) = f w
  simp [wordCoordinates_monomial, Finsupp.linearCombination_single]

theorem linear_ext_words {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : FreeAlgebra R X →ₗ[R] M} (h : ∀ w, f (monomial w) = g (monomial w)) : f = g := by
  have h' : f.comp wordCoordinates.symm.toLinearMap = g.comp wordCoordinates.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro w r
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, wordCoordinates_symm_single, h]
  apply LinearMap.ext
  intro a
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    LinearMap.congr_fun h' (wordCoordinates a)

theorem wordCoefficient_ext {p q : FreeAlgebra R X}
    (h : ∀ w, wordCoefficient w p = wordCoefficient w q) : p = q := by
  apply wordCoordinates.injective
  ext i
  exact h (FreeMonoid.toList i)

/-- Linear reversal of concatenation words. -/
noncomputable def reverseWords : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  extendOnWords (fun w => monomial w.reverse)

@[simp] theorem reverseWords_monomial (w : List X) :
    reverseWords (monomial (R := R) w) = monomial w.reverse := extendOnWords_monomial _ _

@[simp] theorem reverseWords_one : reverseWords (1 : FreeAlgebra R X) = 1 := reverseWords_monomial []

@[simp] theorem reverseWords_generator (x : X) : reverseWords (FreeAlgebra.ι R x) = FreeAlgebra.ι R x := by
  simpa using reverseWords_monomial (R := R) [x]

@[simp] theorem reverseWords_algebraMap (r : R) :
    reverseWords (algebraMap R (FreeAlgebra R X) r) = algebraMap R (FreeAlgebra R X) r := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem reverseWords_mul (a b : FreeAlgebra R X) : reverseWords (a * b) = reverseWords b * reverseWords a := by
  induction a using induction_words with
  | hzero => simp
  | hadd a a' ha ha' => simp only [add_mul, map_add, mul_add, ha, ha']
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, mul_smul_comm, ha]
  | hword u =>
    induction b using induction_words with
    | hzero => simp
    | hadd b b' hb hb' => simp only [mul_add, map_add, add_mul, hb, hb']
    | hsmul r b hb => simp only [mul_smul_comm, map_smul, smul_mul_assoc, hb]
    | hword v => rw [← monomial_append, reverseWords_monomial, List.reverse_append, monomial_append,
        reverseWords_monomial, reverseWords_monomial]

theorem wordCoefficient_reverseWords [DecidableEq X] (w : List X) (p : FreeAlgebra R X) :
    wordCoefficient w (reverseWords p) = wordCoefficient w.reverse p := by
  induction p using induction_words with
  | hzero => simp
  | hadd p q hp hq => simp only [map_add, hp, hq]
  | hsmul r p hp => simp only [map_smul, hp]
  | hword v =>
    simp only [reverseWords_monomial, wordCoefficient_monomial]
    have h : w = v.reverse ↔ w.reverse = v := by
      constructor
      · intro h; rw [h, List.reverse_reverse]
      · intro h; rw [← h, List.reverse_reverse]
    simp only [h]

/-- Encode the series alphabet with cumulative integral signs. -/
noncomputable def integralLift : HarmonicAlgebra R →ₗ[R] IntegralAlgebra R :=
  extendOnWords (fun w => monomial (encode w))

/-- Racinet's projection `q π_Y`; words with trailing zeros project to zero. -/
noncomputable def harmonicProject : IntegralAlgebra R →ₗ[R] HarmonicAlgebra R :=
  extendOnWords (fun w => ((decodeFrom false 0 w).map monomial).getD 0)

@[simp] theorem integralLift_word (w : List Block) :
    integralLift (monomial (R := R) w) = monomial (encode w) := extendOnWords_monomial _ _

@[simp] theorem harmonicProject_encode (w : List Block) :
    harmonicProject (monomial (R := R) (encode w)) = monomial w := by
  simp [harmonicProject, decode_encodeFrom]

theorem project_lift : (harmonicProject (R := R)).comp integralLift = LinearMap.id := by
  apply linear_ext_words
  intro w
  simp

@[simp] theorem harmonicProject_integralLift (a : HarmonicAlgebra R) :
    harmonicProject (integralLift a) = a := LinearMap.congr_fun project_lift a

theorem decodeFrom_append_zero (s : Bool) (k : ℕ) (w : Word) :
    decodeFrom s k (w ++ [.zero]) = none := by
  induction w generalizing s k with
  | nil => simp [decodeFrom]
  | cons a w ih => cases a <;> simp [decodeFrom, ih]

private theorem decodeFrom_append_sign (s c : Bool) (k : ℕ) (w : Word) :
    (decodeFrom s k (w ++ [.sign c])).isSome := by
  induction w generalizing s k with
  | nil => simp [decodeFrom]
  | cons a w ih => cases a <;> simp [decodeFrom, ih]

private theorem decodeFrom_sound {s : Bool} {k : ℕ} {w : Word} {u : List Block}
    (h : decodeFrom s k w = some u) : List.replicate k .zero ++ w = encodeFrom s u := by
  induction w generalizing s k u with
  | nil =>
    simp only [decodeFrom] at h
    split at h <;> simp_all [encodeFrom]
  | cons a w ih =>
    cases a with
    | zero =>
      have h' := ih (s := s) (k := k + 1) (u := u) h
      simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using h'
    | sign c =>
      cases hd : decodeFrom c 0 w with
      | none => simp [decodeFrom, hd] at h
      | some v =>
        have hw : w = encodeFrom c v := by simpa using ih hd
        simp only [decodeFrom, hd, Option.map_some, Option.some.injEq] at h
        rw [← h, encodeFrom, hw]
        cases s <;> cases c <;> rfl

theorem word_encode_or_ends_zero (w : Word) :
    (∃ u, w = encode u) ∨ ∃ v, w = v ++ [.zero] := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], rfl⟩
  | append_singleton w a _ =>
    cases a with
    | zero => exact Or.inr ⟨w, rfl⟩
    | sign c =>
      have h := decodeFrom_append_sign false c 0 w
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
      exact Or.inl ⟨u, by simpa using decodeFrom_sound hu⟩

theorem harmonicProject_mul_zeroLetter (a : IntegralAlgebra R) :
    harmonicProject (a * FreeAlgebra.ι R Letter.zero) = 0 := by
  have h : (harmonicProject (R := R)).comp (LinearMap.mulRight R (FreeAlgebra.ι R Letter.zero)) = 0 := by
    apply linear_ext_words
    intro w
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
    have hm : monomial (R := R) (w ++ [Letter.zero]) = monomial w * FreeAlgebra.ι R Letter.zero := by
      rw [monomial_append, monomial_cons, monomial_nil, mul_one]
    rw [← hm]
    simp [harmonicProject, decodeFrom_append_zero]
  exact LinearMap.congr_fun h a

/-- The Ihara action induced on the signed block algebra. -/
noncomputable def harmonicAction (f : IntegralAlgebra R) : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  harmonicProject.comp ((action f).comp integralLift)

theorem harmonicAction_project (f a : IntegralAlgebra R) :
    harmonicAction f (harmonicProject a) = harmonicProject (action f a) := by
  suffices h : (harmonicAction f).comp harmonicProject = harmonicProject.comp (action f) from
    LinearMap.congr_fun h a
  apply linear_ext_words
  intro w
  change harmonicAction f (harmonicProject (monomial w)) = harmonicProject (action f (monomial w))
  rcases word_encode_or_ends_zero w with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · simp [harmonicAction]
  · rw [monomial_append, show monomial (R := R) [Letter.zero] = FreeAlgebra.ι R Letter.zero by simp,
      harmonicProject_mul_zeroLetter, map_zero, action_apply, der_mul, der_zeroLetter,
      mul_zero, add_zero, ← mul_assoc, ← add_mul, harmonicProject_mul_zeroLetter]

@[simp] theorem harmonicAction_one (f : IntegralAlgebra R) :
    harmonicAction f 1 = harmonicProject f := by
  have h : harmonicProject (1 : IntegralAlgebra R) = 1 := harmonicProject_encode (R := R) []
  simpa only [h, action_one] using harmonicAction_project f 1

theorem harmonicProject_bracket (f g : IntegralAlgebra R) :
    harmonicProject (bracket f g) =
      harmonicAction f (harmonicAction g 1) - harmonicAction g (harmonicAction f 1) := by
  have h := LinearMap.congr_fun (action_bracket f g) 1
  rw [harmonicAction_one, harmonicAction_one, harmonicAction_project, harmonicAction_project]
  simpa only [action_one, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    using congrArg (harmonicProject (R := R)) h

theorem twist_monomial (s : Bool) (w : Word) :
    twist s (monomial (R := R) w) = monomial (w.map (twistLetter s)) := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [twistLetter, ih]

theorem reverseWords_twist (s : Bool) (f : IntegralAlgebra R) :
    reverseWords (twist s f) = twist s (reverseWords f) := by
  suffices h : reverseWords.comp (twist (R := R) s).toLinearMap =
      (twist (R := R) s).toLinearMap.comp reverseWords from LinearMap.congr_fun h f
  apply linear_ext_words
  intro w
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, twist_monomial, reverseWords_monomial,
    List.map_reverse]

theorem reverseWords_der (f g : IntegralAlgebra R) :
    reverseWords (der f g) = -der (reverseWords f) (reverseWords g) := by
  induction g using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x =>
    cases x with
    | zero => simp
    | sign c => simp only [der_signLetter, map_sub, reverseWords_mul, reverseWords_twist,
        reverseWords_generator]; abel
  | mul a b ha hb =>
    simp only [der_mul, map_add, reverseWords_mul, ha, hb]
    noncomm_ring
  | add a b ha hb => simp only [map_add, ha, hb, neg_add]

theorem reverseWords_bracket (f g : IntegralAlgebra R) :
    reverseWords (bracket f g) = -bracket (reverseWords f) (reverseWords g) := by
  simp only [bracket, map_add, map_sub, reverseWords_mul, reverseWords_der]
  abel

/-- Total color of a signed block word. -/
def blockColor : List Block → Bool
  | [] => false
  | b :: w => b.2 ^^ blockColor w

@[simp] theorem blockColor_append (u v : List Block) :
    blockColor (u ++ v) = (blockColor u ^^ blockColor v) := by
  induction u with
  | nil => simp only [List.nil_append, blockColor, Bool.false_xor]
  | cons b u ih => simp only [List.cons_append, blockColor, ih, Bool.xor_assoc]

@[simp] theorem blockColor_reverse (w : List Block) : blockColor w.reverse = blockColor w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, blockColor_append, ih]
    simpa only [blockColor, Bool.xor_false] using Bool.xor_comm (blockColor w) b.2

theorem encodeFrom_append (s : Bool) (u v : List Block) :
    encodeFrom s (u ++ v) = encodeFrom s u ++ encodeFrom (s ^^ blockColor u) v := by
  induction u generalizing s with
  | nil => simp only [encodeFrom, blockColor, List.nil_append, Bool.xor_false]
  | cons a u ih =>
    obtain ⟨k, c⟩ := a
    simp [encodeFrom, blockColor, ih, List.append_assoc]

theorem encodeFrom_twist (r s : Bool) (w : List Block) :
    (encodeFrom s w).map (twistLetter r) = encodeFrom (r ^^ s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨k, c⟩ := a
    simp [encodeFrom, twistLetter, List.map_replicate, ih]

/-- Reversal followed by a terminal color letter reverses the signed blocks;
the original total color becomes the initial transition. -/
theorem reverse_encodeFrom (r s : Bool) (w : List Block) :
    ((encodeFrom s w).reverse.map (twistLetter r)) ++ [Letter.sign (r ^^ s)] =
      Letter.sign (r ^^ s ^^ blockColor w) :: encodeFrom (r ^^ s ^^ blockColor w) w.reverse := by
  induction w generalizing s with
  | nil => simp [encodeFrom, blockColor]
  | cons a w ih =>
    obtain ⟨k, c⟩ := a
    have hcolor : ((r ^^ (s ^^ c) ^^ blockColor w) ^^ blockColor w) = (r ^^ (s ^^ c)) := by
      cases r <;> cases s <;> cases c <;> cases blockColor w <;> rfl
    have hletter : ((r ^^ (s ^^ c)) ^^ c) = (r ^^ s) := by
      cases r <;> cases s <;> cases c <;> rfl
    have hstart : (r ^^ s ^^ (c ^^ blockColor w)) = (r ^^ (s ^^ c) ^^ blockColor w) := by
      simp only [Bool.xor_assoc]
    simp only [encodeFrom, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.map_append, List.map_cons, List.map_nil, twistLetter, List.map_replicate,
      List.reverse_cons, blockColor, encodeFrom_append, List.append_assoc, encodeFrom]
    simp only [← List.append_assoc]
    rw [ih (s ^^ c)]
    simp only [blockColor_reverse, hstart, hcolor, hletter, List.append_assoc, List.cons_append]

private theorem decodeFrom_twist (s previous : Bool) (k : ℕ) (w : Word) :
    decodeFrom (s ^^ previous) k (w.map (twistLetter s)) = decodeFrom previous k w := by
  induction w generalizing previous k with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | zero => exact ih _ _
    | sign c =>
      simp only [List.map_cons, twistLetter, decodeFrom, ih]
      cases s <;> cases previous <;> cases c <;> rfl

private theorem decodeFrom_after_final_color {previous c : Bool} {k : ℕ} {u : Word}
    {blocks : List Block} (h : decodeFrom previous k (u ++ [.sign c]) = some blocks) (v : Word) :
    decodeFrom previous k (u ++ [.sign c] ++ v) =
      (decodeFrom c 0 v).map (blocks ++ ·) := by
  induction u generalizing previous k blocks with
  | nil =>
    simp [decodeFrom] at h
    rw [← h]
    rfl
  | cons a u ih =>
    cases a with
    | zero => exact ih h
    | sign d =>
      cases hd : decodeFrom d 0 (u ++ [.sign c]) with
      | none => simp [decodeFrom, hd] at h
      | some bs =>
        simp only [List.cons_append, decodeFrom, hd, Option.map_some, Option.some.injEq] at h
        rw [← h, List.cons_append, List.cons_append, decodeFrom, ih hd, Option.map_map]
        rfl

/-- The change from cumulative colors to series signs is multiplicative when
the second factor is twisted by the final color of the first factor. -/
theorem harmonicProject_mul_endSign (c : Bool) (a b : IntegralAlgebra R) :
    harmonicProject ((a * FreeAlgebra.ι R (Letter.sign c)) * twist c b) =
      harmonicProject (a * FreeAlgebra.ι R (Letter.sign c)) * harmonicProject b := by
  induction a using induction_words with
  | hzero => simp
  | hadd a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | hword u =>
    induction b using induction_words with
    | hzero => simp
    | hadd b b' hb hb' => simp only [map_add, mul_add, hb, hb']
    | hsmul r b hb => simp only [map_smul, mul_smul_comm, hb]
    | hword v =>
      obtain ⟨blocks, h⟩ := Option.isSome_iff_exists.mp (decodeFrom_append_sign false c 0 u)
      have htwist := decodeFrom_twist c false 0 v
      simp only [Bool.xor_false] at htwist
      rw [twist_monomial, ← show monomial (R := R) [Letter.sign c] = FreeAlgebra.ι R _ by simp,
        ← monomial_append, ← monomial_append]
      simp only [harmonicProject, extendOnWords_monomial, decodeFrom_after_final_color h,
        htwist, h, Option.map_some, Option.getD_some]
      cases decodeFrom false 0 v <;> simp [monomial_append]

/-- Subtract right multiplication by the projection to obtain the harmonic
derivation attached to the Ihara action. -/
noncomputable def harmonicDer (f : IntegralAlgebra R) : HarmonicAlgebra R →ₗ[R] HarmonicAlgebra R :=
  harmonicAction f - LinearMap.mulRight R (harmonicProject f)

theorem harmonicDer_project (f a : IntegralAlgebra R) :
    harmonicDer f (harmonicProject a) =
      harmonicProject (action f a) - harmonicProject a * harmonicProject f := by
  simp only [harmonicDer, LinearMap.sub_apply, LinearMap.mulRight_apply, harmonicAction_project]

private theorem action_mul_sign (f a : IntegralAlgebra R) (c : Bool) :
    action f (a * FreeAlgebra.ι R (Letter.sign c)) =
      (action f a - a * twist c f) * FreeAlgebra.ι R (Letter.sign c) +
        (a * FreeAlgebra.ι R (Letter.sign c)) * twist c f := by
  simp only [action_apply, der_mul, der_signLetter]
  noncomm_ring

private theorem action_mul_twisted (f a b : IntegralAlgebra R) (c : Bool) :
    action f ((a * FreeAlgebra.ι R (Letter.sign c)) * twist c b) =
      ((action f a - a * twist c f) * FreeAlgebra.ι R (Letter.sign c)) * twist c b +
        (a * FreeAlgebra.ι R (Letter.sign c)) * twist c (action f b) := by
  simp only [action_apply, der_mul, der_signLetter, der_twist, map_add, map_mul]
  noncomm_ring

private theorem harmonicDer_endSign_mul (f a b : IntegralAlgebra R) (c : Bool) :
    harmonicDer f (harmonicProject (a * FreeAlgebra.ι R (Letter.sign c)) * harmonicProject b) =
      harmonicDer f (harmonicProject (a * FreeAlgebra.ι R (Letter.sign c))) * harmonicProject b +
        harmonicProject (a * FreeAlgebra.ι R (Letter.sign c)) * harmonicDer f (harmonicProject b) := by
  rw [← harmonicProject_mul_endSign c a b, harmonicDer_project, action_mul_twisted, map_add,
    harmonicProject_mul_endSign c (action f a - a * twist c f) b,
    harmonicProject_mul_endSign c a (action f b), harmonicProject_mul_endSign c a b,
    harmonicDer_project, harmonicDer_project, action_mul_sign, map_add,
    harmonicProject_mul_endSign c a f]
  noncomm_ring

theorem harmonicProject_block (k : ℕ) (c : Bool) :
    harmonicProject ((FreeAlgebra.ι R Letter.zero) ^ k * FreeAlgebra.ι R (Letter.sign c)) =
      harmonicLetter (k + 1) c := by
  have h : monomial (R := R) (encode [(k, c)]) =
      (FreeAlgebra.ι R Letter.zero) ^ k * FreeAlgebra.ι R (Letter.sign c) := by
    simp [encodeFrom, monomial, List.prod_replicate]
  rw [← h, harmonicProject_encode]
  simp [harmonicLetter]

private theorem harmonicDer_generator_mul (f : IntegralAlgebra R) (x : Block) (b : HarmonicAlgebra R) :
    harmonicDer f (FreeAlgebra.ι R x * b) =
      harmonicDer f (FreeAlgebra.ι R x) * b + FreeAlgebra.ι R x * harmonicDer f b := by
  obtain ⟨k, c⟩ := x
  simpa only [harmonicProject_block, harmonicLetter, harmonicProject_integralLift] using
    harmonicDer_endSign_mul f ((FreeAlgebra.ι R Letter.zero) ^ k) (integralLift b) c

theorem harmonicDer_leibniz (f : IntegralAlgebra R) (a b : HarmonicAlgebra R) :
    harmonicDer f (a * b) = harmonicDer f a * b + a * harmonicDer f b := by
  induction a using induction_words with
  | hzero => simp
  | hadd a a' ha ha' =>
    simp only [add_mul, map_add, ha, ha']
    abel
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha, smul_add]
  | hword w =>
    induction w with
    | nil => simp [harmonicDer]
    | cons x w ih =>
      rw [monomial_cons, mul_assoc, harmonicDer_generator_mul, ih, harmonicDer_generator_mul]
      noncomm_ring

theorem harmonicDer_letter (f : IntegralAlgebra R) (n : ℕ) (c : Bool) :
    harmonicDer f (harmonicLetter (n + 1) c) = harmonicProject
      (f * ((FreeAlgebra.ι R Letter.zero) ^ n * FreeAlgebra.ι R (Letter.sign c)) -
        ((FreeAlgebra.ι R Letter.zero) ^ n * twist c f) * FreeAlgebra.ι R (Letter.sign c)) := by
  rw [← harmonicProject_block, harmonicDer_project, action_mul_sign, map_add,
    harmonicProject_mul_endSign, add_sub_cancel_right]
  have h (k : ℕ) : der f ((FreeAlgebra.ι R Letter.zero) ^ k) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, der_mul, ih]
  simp only [action_apply, h, add_zero, sub_mul, mul_assoc]

theorem harmonicAction_isCoderivation_of_harmonicDer {f : IntegralAlgebra R}
    (hp : HarmonicPrimitive (harmonicProject f))
    (hD : IsCoderivation harmonicComul.toLinearMap (harmonicDer f)) :
    IsCoderivation harmonicComul.toLinearMap (harmonicAction f) := by
  have h := hD.add (IsCoderivation.mulRight_of_primitive hp)
  simpa only [harmonicDer, sub_add_cancel] using h

/-- Racinet's correction terms commute with the Ihara actions, so the
projected bracket is primitive once the two corrected actions are coderivations. -/
theorem harmonicPrimitive_bracket_of_correctedActions (f g : IntegralAlgebra R)
    (r s : R) (m n : ℕ)
    (hf : IsCoderivation harmonicComul.toLinearMap
      (harmonicAction (f + r • (FreeAlgebra.ι R (Letter.sign false)) ^ m)))
    (hg : IsCoderivation harmonicComul.toLinearMap
      (harmonicAction (g + s • (FreeAlgebra.ι R (Letter.sign false)) ^ n))) :
    HarmonicPrimitive (harmonicProject (bracket f g)) := by
  unfold HarmonicPrimitive
  apply primitive_of_coderivation_commutator hf hg
  · exact harmonicComul.map_one
  · rw [← bracket_add_corrections f g r s m n]
    exact harmonicProject_bracket _ _

end Ihara
end Zlobin2
