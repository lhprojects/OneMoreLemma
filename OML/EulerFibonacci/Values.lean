import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.Sigma
import OML.PolylogDepth.SeriesSigned
import OML.EulerFibonacci.Lift

/-! # Numerical sums and the statement of odd-denominator generation -/

namespace EulerFibonacci

open Filter Finset Topology

noncomputable section

/-- The canonical scalar map from the localization at two to the reals. -/
def oddDenominatorToReal : OddDenominator →+* ℝ :=
  IsLocalization.lift (M := twoPrime.primeCompl) (g := Int.castRingHom ℝ) fun b => by
    apply isUnit_iff_ne_zero.mpr
    change (↑(b : ℤ) : ℝ) ≠ 0
    exact Int.cast_ne_zero.mpr (fun hb => b.property (hb.symm ▸ twoPrime.zero_mem))

scoped instance : Module OddDenominator ℝ := Module.compHom ℝ oddDenominatorToReal

/-- A positive exponent and its sign; `true` denotes a negative sign. -/
abbrev SignedPart := ℕ+ × Bool

def signedWeight (s : List SignedPart) : ℕ := (s.map (fun p => (p.1 : ℕ))).sum

def admissible (s : List SignedPart) : Prop :=
  s ≠ [] ∧ s.head? ≠ some (1, false)

def signedValue (s : List SignedPart) : ℝ :=
  PolylogDepth.signedEulerSum (fun p : SignedPart => p.1) (fun p => if p.2 then -1 else 1) s

/-- The numerical weight-`w` Euler module inside the reals. -/
def eulerModule (w : ℕ) : Submodule OddDenominator ℝ :=
  Submodule.span OddDenominator {x | ∃ s, signedWeight s = w ∧ admissible s ∧ signedValue s = x}

private theorem length_le_signedWeight (s : List SignedPart) : s.length ≤ signedWeight s := by
  induction s with
  | nil => simp [signedWeight]
  | cons a s ih =>
    have ha := a.1.pos
    simp only [signedWeight, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem signedPart_le_weight {s : List SignedPart} {a : SignedPart} (ha : a ∈ s) :
    (a.1 : ℕ) ≤ signedWeight s :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : SignedPart => (p.1 : ℕ)) ha)

private def decodeSignedList {w : ℕ}
    (v : Σ d : Fin (w + 1), Fin d.val → Fin (w + 1) × Bool) : List SignedPart :=
  List.ofFn fun i => (⟨(v.2 i).1.val + 1, Nat.succ_pos _⟩, (v.2 i).2)

private theorem mem_range_decodeSignedList {w : ℕ} (s : List SignedPart)
    (hs : signedWeight s = w) : s ∈ Set.range (decodeSignedList (w := w)) := by
  have hd : s.length < w + 1 := by simpa [hs] using Nat.lt_succ_of_le (length_le_signedWeight s)
  let entries (i : Fin s.length) : Fin (w + 1) × Bool :=
    (⟨(s[i].1 : ℕ) - 1, by
      have hi : (s[i].1 : ℕ) ≤ signedWeight s :=
        signedPart_le_weight (List.getElem_mem (l := s) i.isLt)
      omega⟩, s[i].2)
  refine ⟨⟨⟨s.length, hd⟩, entries⟩, ?_⟩
  refine Eq.trans ?_ (List.ofFn_getElem (xs := s))
  change List.ofFn _ = List.ofFn _
  apply congrArg List.ofFn
  funext i
  apply Prod.ext
  · apply Subtype.ext
    have hi := s[i].1.pos
    change (s[i].1 : ℕ) - 1 + 1 = ↑s[i].1
    omega
  · rfl

theorem eulerModule_fg (w : ℕ) : (eulerModule w).FG := by
  apply Submodule.fg_span
  refine (Set.finite_range (signedValue ∘ decodeSignedList (w := w))).subset ?_
  rintro x ⟨s, hs, _, rfl⟩
  obtain ⟨v, hv⟩ := mem_range_decodeSignedList s hs
  exact ⟨v, congrArg signedValue hv⟩

/-- Compositions of `w` into ones and twos. Positive weights force a nonempty list. -/
def FibonacciIndex (w : ℕ) :=
  {s : List ℕ+ // (s.map (fun p : ℕ+ => (p : ℕ))).sum = w ∧ ∀ p ∈ s, p = 1 ∨ p = 2}

def outerArgument (z : ℝ) : List ℕ+ → List (ℕ+ × ℝ)
  | [] => []
  | a :: s => (a, z) :: s.map (fun p => (p, 1))

/-- A strict cutoff with the same outer argument convention as the weak cutoff. -/
def strictPartialSum (z : ℝ) (s : List ℕ+) (n : ℕ) : ℝ :=
  PolylogDepth.signedHarmonic (fun p : ℕ+ × ℝ => p.1) Prod.snd n (outerArgument z s)

/-- The strict sum via the existing depth library's finite outer cutoffs. -/
def strictValue (z : ℝ) (s : List ℕ+) : ℝ :=
  PolylogDepth.signedEulerSum (fun p : ℕ+ × ℝ => p.1) Prod.snd (outerArgument z s)

private theorem signedHarmonic_map {α β : Type*} (a : β → ℕ) (sign : β → ℝ)
    (f : α → β) (s : List α) (n : ℕ) :
    PolylogDepth.signedHarmonic a sign n (s.map f) =
      PolylogDepth.signedHarmonic (a ∘ f) (sign ∘ f) n s := by
  let e := Fin.castOrderIso (List.length_map (f := f) (as := s))
  let chainEquiv : {k : Fin (s.map f).length → Fin n // StrictAnti k} ≃
      {k : Fin s.length → Fin n // StrictAnti k} :=
    { toFun := fun k => ⟨k.val ∘ e.symm, k.property.comp_strictMono e.symm.strictMono⟩
      invFun := fun k => ⟨k.val ∘ e, k.property.comp_strictMono e.strictMono⟩
      left_inv := fun k => Subtype.ext (funext fun i => by simp)
      right_inv := fun k => Subtype.ext (funext fun i => by simp) }
  unfold PolylogDepth.signedHarmonic
  apply Fintype.sum_equiv chainEquiv
  intro k
  apply Fintype.prod_equiv e.toEquiv
  intro i
  have he : (e i).val = i.val := rfl
  simp [chainEquiv, he]

private def negativeOuter : List ℕ+ → List SignedPart
  | [] => []
  | a :: s => (a, true) :: s.map (fun p => (p, false))

private theorem strictNegative_eq_signedValue (s : List ℕ+) :
    strictValue (-1) s = signedValue (negativeOuter s) := by
  let f : SignedPart → ℕ+ × ℝ := fun p => (p.1, if p.2 then -1 else 1)
  have he : outerArgument (-1) s = (negativeOuter s).map f := by
    cases s <;> simp [outerArgument, negativeOuter, f, Function.comp_def]
  rw [strictValue, he, signedValue]
  unfold PolylogDepth.signedEulerSum
  congr 1
  funext n
  exact signedHarmonic_map _ _ f _ n

/-- The weak sum uses the same outer cutoff and positive chain entries. -/
def weakPartialSum (z : ℝ) (s : List ℕ+) (n : ℕ) : ℝ :=
  let args := outerArgument z s
  ∑ k : {k : Fin args.length → Fin n // Antitone k},
    ∏ i : Fin args.length,
      args[i].2 ^ ((k.1 i : ℕ) + 1) / (((k.1 i : ℕ) + 1 : ℝ) ^ (args[i].1 : ℕ))

def weakValue (z : ℝ) (s : List ℕ+) : ℝ := limUnder atTop (weakPartialSum z s)

/-- The order follows the numerical theorem in the manuscript. -/
inductive Family
  | half | negative | weakNegative

def familyValue (family : Family) (s : List ℕ+) : ℝ :=
  match family with
  | .half => strictValue (1 / 2) s
  | .negative => strictValue (-1) s
  | .weakNegative => weakValue (-1) s

def familySpan (w : ℕ) (family : Family) : Submodule OddDenominator ℝ :=
  Submodule.span OddDenominator (Set.range fun s : FibonacciIndex w => familyValue family s.val)

/-- The strict negative family consists of admissible signed Euler sums. -/
theorem negativeFamilySpan_le {w : ℕ} (hw : 0 < w) :
    familySpan w .negative ≤ eulerModule w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  apply Submodule.subset_span
  have hs : s.val ≠ [] := by
    intro he
    have := s.property.1
    simp [he] at this
    omega
  refine ⟨negativeOuter s.val, ?_, ?_, (strictNegative_eq_signedValue s.val).symm⟩
  · have h := s.property.1
    cases hsval : s.val <;> simp [hsval, signedWeight, negativeOuter, Function.comp_def] at h ⊢
    all_goals exact h
  · cases hsval : s.val with
    | nil => exact False.elim (hs hsval)
    | cons a t => simp [admissible, negativeOuter]

/-- At weight `w`, each of the three spans equals the numerical Euler module. -/
def NumericalSpanningAt (w : ℕ) : Prop :=
  ∀ family, familySpan w family = eulerModule w

/-- The numerical lifting implication, leaving membership and reduced generation
as the two explicit inputs for each family. -/
theorem numericalSpanningAt_of_mod_two (w : ℕ)
    (hMembership : ∀ family, familySpan w family ≤ eulerModule w)
    (hReducedSpan : ∀ family, eulerModule w ≤
      familySpan w family ⊔ Ideal.span {(2 : OddDenominator)} • eulerModule w) :
    NumericalSpanningAt w := by
  intro family
  exact eq_of_spans_mod_two (eulerModule_fg w) (hMembership family) (hReducedSpan family)

end

end EulerFibonacci
