import OML.EulerFibonacci.FixedIntegral
import OML.EulerFibonacci.Values
import OML.PolylogDepth.RadialApplications

import OML.PolylogDepth.OrderedConvergence
import OML.PolylogDepth.OrdinaryReduction
import OML.PolylogDepth.RatiosCodes
/-! # The real unit-interval word and convergent signed series dictionary -/

namespace EulerFibonacci

noncomputable section

open PolylogDepth PolylogDepth.Radial PolylogDepth.Ordinary
open Filter Finset Topology

/-- A nonzero pole on the level-two interval. -/
def signPole (negative : Bool) : Pole := if negative then -1 else 1

/-- Code the word with the outermost index first. `p i` records the sign of
the cumulative pole, rather than the sign of the individual index. -/
def fixedCode {d : ℕ} (s : Fin d → ℕ) (p : Fin d → Bool) : List DeletionPoint :=
  (List.ofFn fun i => (s i, p i)).flatMap fun b =>
    List.replicate (b.1 - 1) .zero ++ [if b.2 then .negOne else .one]

theorem fixedWord_fixedCode {d : ℕ} (s : Fin d → ℕ) (p : Fin d → Bool) :
    fixedWord (fixedCode s p) = code s (signPole ∘ p) := by
  simp only [fixedWord, fixedCode, code, List.map_flatMap, List.map_append, List.map_replicate,
    List.map_cons, List.map_nil, Function.comp_def]
  have h (u : ℕ × Bool) :
      List.replicate (u.1 - 1) none ++ [fixedLetter (if u.2 then .negOne else .one)] =
        List.replicate (u.1 - 1) none ++ [some (signPole u.2)] := by
    rcases u with ⟨n, b⟩
    cases b <;> rfl
  have hz : (List.ofFn fun i => (s i, signPole (p i))) =
      (List.ofFn fun i => (s i, p i)).map (fun b => (b.1, signPole b.2)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hz, List.flatMap_map]
  apply List.flatMap_congr
  intro u _
  simpa [fixedLetter] using h u

private theorem norm_ratio_signPole_le (b : Bool) : ‖ratio 1 (signPole b)‖ ≤ 1 := by
  cases b <;> simp [signPole, ratio, letterPole]

private theorem argument_zero_signPole {d : ℕ} (p : Fin (d + 1) → Bool) :
    arguments 1 (signPole ∘ p) 0 = if p 0 then -1 else 1 := by
  rw [arguments, Ratios.ratios_zero]
  cases h : p 0 <;> simp [signPole, letterPole, h]

theorem converges_coded_signs {d : ℕ} (s : Fin (d + 1) → ℕ) (p : Fin (d + 1) → Bool)
    (hs : ∀ i, 0 < s i) (ha : s 0 = 1 → p 0 = true) :
    Converges s (arguments 1 (signPole ∘ p)) := by
  have hr : radial (arguments 1 (signPole ∘ p)) := by
    intro i
    rw [prefix_arguments]
    exact norm_ratio_signPole_le (p i)
  by_cases h : s 0 = 1
  · have hn : arguments 1 (signPole ∘ p) 0 ≠ 1 := by
      rw [argument_zero_signPole, ha h]
      norm_num
    exact Radial.converges_first hs hr hn
  · have h₂ : 2 ≤ s 0 := by have := hs 0; omega
    exact (li_of_summable (summable_radial hs h₂ hr)).1

/-- The absolutely convergent and the admissible alternating cases of the
fixed-word dictionary, with the sign `(-1)^(depth)`. -/
theorem fixedValue_fixedCode {d : ℕ} (s : Fin (d + 1) → ℕ) (p : Fin (d + 1) → Bool)
    (hs : ∀ i, 0 < s i) (ha : s 0 = 1 → p 0 = true) :
    fixedValue (fixedCode s p) = (-1 : ℝ) ^ (d + 1) *
      (Li s (arguments 1 (signPole ∘ p))).re := by
  have hc := converges_coded_signs s p hs ha
  have hn (i : Fin (d + 1)) : ‖(1 : ℂ) / letterPole (some ((signPole ∘ p) i))‖ ≤ 1 :=
    norm_ratio_signPole_le (p i)
  obtain ⟨F, hF, hlim, hLog⟩ := ray_coefficient 1 one_ne_zero s (signPole ∘ p) hs hn hc
  have hword : HasCoefficient intervalPath (fixedWord (fixedCode s p))
      ((-1 : ℂ) ^ (d + 1) * Li s (arguments 1 (signPole ∘ p))) := by
    rw [fixedWord_fixedCode]
    exact ⟨F, hF, fun _ => hLog, fun _ => hlim⟩
  have he := (Absolute.has_coefficient (fixedWord_allows (fixedCode s p))).unique hword
  change (Absolute.coefficient intervalPath (fixedWord (fixedCode s p))).re = _
  have hp : (-1 : ℂ) ^ (d + 1) = (↑((-1 : ℝ) ^ (d + 1)) : ℂ) := by push_cast; rfl
  rw [he, hp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def indexSign (p : SignedPart) : ℝ := if p.2 then -1 else 1

private theorem signedValue_of_index {d : ℕ} (f : Fin d → SignedPart) (t : List SignedPart)
    (ht : t.length = d)
    (hf : ∀ i : Fin t.length, f (i.cast ht) = t[i])
    (h : Converges (fun i => (f i).1) (fun i => (indexSign (f i) : ℂ))) :
    signedValue t = (Li (fun i => (f i).1) (fun i => (indexSign (f i) : ℂ))).re := by
  subst d
  have he : f = fun i : Fin t.length => t[i] := funext hf
  subst f
  have hLi := Li_eq_signedEulerSum (fun p : SignedPart => p.1) indexSign t h
  exact (congrArg Complex.re hLi).symm

/-- Identify the real part of the depth-library limit with the signed cutoff
value for a list formed from an indexed family of signed parts. -/
theorem signedValue_ofFn_eq_Li_re {d : ℕ} (f : Fin d → SignedPart)
    (h : Converges (fun i => (f i).1) (fun i => (indexSign (f i) : ℂ))) :
    signedValue (List.ofFn f) =
      (Li (fun i => (f i).1) (fun i => (indexSign (f i) : ℂ))).re := by
  apply signedValue_of_index f (List.ofFn f) List.length_ofFn _ h
  intro i
  simp [List.getElem_ofFn, Fin.cast]

private def codedSignedPart {d : ℕ} (s : Fin (d + 1) → ℕ) (p : Fin (d + 1) → Bool)
    (hs : ∀ i, 0 < s i) (i : Fin (d + 1)) : SignedPart :=
  (⟨s i, hs i⟩, decide (arguments 1 (signPole ∘ p) i = -1))

private theorem codedSignedPart_arguments {d : ℕ} (s : Fin (d + 1) → ℕ)
    (p : Fin (d + 1) → Bool) (hs : ∀ i, 0 < s i) :
    (fun i => (indexSign (codedSignedPart s p hs i) : ℂ)) = arguments 1 (signPole ∘ p) := by
  funext i
  have h (j : Fin (d + 1)) : (signPole ∘ p) j ∈ ({1, -1} : Finset Pole) := by
    cases hp : p j <;> simp [signPole, hp]
  rcases Ordinary.signed_arguments h i with he | he <;>
    norm_num [codedSignedPart, indexSign, he]

private theorem admissible_codedSignedList {d : ℕ} (s : Fin (d + 1) → ℕ)
    (p : Fin (d + 1) → Bool) (hs : ∀ i, 0 < s i) (ha : s 0 = 1 → p 0 = true) :
    admissible (List.ofFn (codedSignedPart s p hs)) := by
  constructor
  · rw [← List.length_pos_iff, List.length_ofFn]
    omega
  · rw [List.ofFn_succ, List.head?_cons]
    intro h
    have he := Option.some.inj h
    have hs0 : s 0 = 1 := congrArg (fun x : SignedPart => (x.1 : ℕ)) he
    have hb : (codedSignedPart s p hs 0).2 = false := congrArg Prod.snd he
    simp [codedSignedPart, argument_zero_signPole, ha hs0] at hb

/-- The coded word coefficient is an actual convergent numerical Euler sum
up to the depth sign, with the same weight. -/
theorem fixedValue_fixedCode_eq_signedValue {d : ℕ} (s : Fin (d + 1) → ℕ)
    (p : Fin (d + 1) → Bool) (hs : ∀ i, 0 < s i) (ha : s 0 = 1 → p 0 = true) :
    ∃ t : List SignedPart, admissible t ∧ signedWeight t = weight s ∧
      fixedValue (fixedCode s p) = (-1 : ℝ) ^ (d + 1) * signedValue t := by
  let f := codedSignedPart s p hs
  have harg := codedSignedPart_arguments s p hs
  have hc : Converges (fun i => (f i).1) (fun i => (indexSign (f i) : ℂ)) := by
    change Converges s (fun i => (indexSign (codedSignedPart s p hs i) : ℂ))
    rw [harg]
    exact converges_coded_signs s p hs ha
  have he := signedValue_ofFn_eq_Li_re f hc
  change signedValue (List.ofFn f) =
    (Li s (fun i => (indexSign (codedSignedPart s p hs i) : ℂ))).re at he
  rw [harg] at he
  refine ⟨List.ofFn f, admissible_codedSignedList s p hs ha, ?_, ?_⟩
  · simp only [signedWeight, weight, List.map_ofFn, List.sum_ofFn, Function.comp_def, f, codedSignedPart]
    rfl
  · rw [fixedValue_fixedCode s p hs ha, he]

theorem fixedLetter_injective : Function.Injective fixedLetter := by
  intro a b h
  cases a <;> cases b <;> simp [fixedLetter] at h ⊢

theorem fixedWord_injective : Function.Injective fixedWord :=
  List.map_injective_iff.mpr fixedLetter_injective

/-- Admissibility for the fixed positive puncture and the zero initial pole. -/
def admissibleFixedWord (w : List DeletionPoint) : Prop :=
  w ≠ [] ∧ w.head? ≠ some .one ∧ w.getLast? ≠ some .zero

private theorem fixedValue_in_eulerModule_of_code {d : ℕ} (s : Fin (d + 1) → ℕ)
    (p : Fin (d + 1) → Bool) (hs : ∀ i, 0 < s i) (ha : s 0 = 1 → p 0 = true) :
    fixedValue (fixedCode s p) ∈ eulerModule (weight s) := by
  obtain ⟨t, ht, hwt, hval⟩ := fixedValue_fixedCode_eq_signedValue s p hs ha
  have hm : signedValue t ∈ eulerModule (weight s) := Submodule.subset_span ⟨t, hwt, ht, rfl⟩
  have he : (((-1 : OddDenominator) ^ (d + 1)) • signedValue t : ℝ) =
      (-1 : ℝ) ^ (d + 1) * signedValue t := by
    change oddDenominatorToReal ((-1 : OddDenominator) ^ (d + 1)) * signedValue t = _
    simp
  rw [hval, ← he]
  exact Submodule.smul_mem _ _ hm

/-- Every admissible fixed-word coefficient belongs to the actual numerical
Euler module, at the exact weight given by the word length. -/
theorem fixedValue_mem_eulerModule_of_admissible {w : List DeletionPoint}
    (h : admissibleFixedWord w) : fixedValue w ∈ eulerModule w.length := by
  have hEnds : Ratios.Shuffle.EndsY (fixedWord w) := by
    intro he
    change (w.map fixedLetter).getLast? = some none at he
    rw [List.getLast?_map] at he
    cases hw : w.getLast? with
    | none => simp [hw] at he
    | some a =>
      simp only [hw, Option.map_some, Option.some.injEq] at he
      cases a with
      | zero => exact h.2.2 hw
      | one => simp [fixedLetter] at he
      | negOne => simp [fixedLetter] at he
  have hl : (fixedWord w).length = w.length := List.length_map _
  have hdpos : 0 < depth (fixedWord w) := by
    by_contra! h0
    have hz : depth (fixedWord w) = 0 := by omega
    obtain ⟨s, a, hcode⟩ := Ratios.Shuffle.exists_code hEnds hz hl
    have hnil : fixedWord w = fixedWord [] := by
      simpa [code, fixedWord] using hcode.symm
    exact h.1 (fixedWord_injective hnil)
  obtain ⟨d₀, hd₀⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
  obtain ⟨s, a, hcode⟩ := Ratios.Shuffle.exists_code hEnds hd₀ hl
  let p (i : Fin (d₀ + 1)) := decide (a i = (-1 : Pole))
  have ha (i : Fin (d₀ + 1)) : a i ∈ ({1, -1} : Finset Pole) := by
    have hm : some (a i) ∈ code s.val a := Ratios.Shuffle.mem_code.mpr ⟨i, rfl⟩
    rw [hcode] at hm
    simpa [interval_labels] using fixedWord_allows w (a i) hm
  have hp : signPole ∘ p = a := by
    funext i
    rcases (by simpa using ha i : a i = 1 ∨ a i = -1) with hi | hi <;>
      simp [p, signPole, hi]
  have hw : fixedCode s.val p = w := by
    apply fixedWord_injective
    rw [fixedWord_fixedCode, hp, hcode]
  have hfirst (hs : s.val 0 = 1) : p 0 = true := by
    by_contra hfalse
    have hh : (fixedCode s.val p).head? = some .one := by
      simp [fixedCode, List.ofFn_succ, hs, hfalse]
    rw [hw] at hh
    exact h.2.1 hh
  have hh := fixedValue_in_eulerModule_of_code s.val p s.property.1 hfirst
  rwa [hw, s.property.2] at hh

variable {d : ℕ}

private theorem prefixProduct_first (z : Fin (d + 1) → ℂ) : prefixProduct z 0 = z 0 := by
  simp [prefixProduct, show Iic (0 : Fin (d + 1)) = {0} from Iic_bot]

private theorem prefixProduct_next (z : Fin (d + 1) → ℂ) (i : Fin d) :
    prefixProduct z i.succ = prefixProduct z i.castSucc * z i.succ := by
  have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [prefixProduct, he, prod_insert (by simp), mul_comm, prefixProduct]

private theorem prefixProduct_injective_of_nonzero {z y : Fin (d + 1) → ℂ}
    (h : ∀ i, prefixProduct z i = prefixProduct y i)
    (hz : ∀ i, prefixProduct z i ≠ 0) : z = y := by
  funext i
  cases i using Fin.cases with
  | zero => simpa only [prefixProduct_first] using h 0
  | succ i =>
    have he := h i.succ
    rw [prefixProduct_next, prefixProduct_next, ← h i.castSucc] at he
    exact mul_left_cancel₀ (hz i.castSucc) he

private theorem prefixProduct_sign (f : Fin d → SignedPart) (i : Fin d) :
    prefixProduct (fun j => (indexSign (f j) : ℂ)) i = 1 ∨
      prefixProduct (fun j => (indexSign (f j) : ℂ)) i = -1 := by
  unfold prefixProduct
  apply Finset.prod_induction (p := fun a : ℂ => a = 1 ∨ a = -1)
  · intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  · exact Or.inl rfl
  · intro j _
    cases h : (f j).2 <;> simp [indexSign, h]

/-- Every admissible signed Euler sum is a fixed word integral, up to the
sign given by the depth. The word has the same weight as the signed list. -/
theorem signedValue_as_fixedValue {t : List SignedPart} (ht : admissible t) :
    ∃ w : List DeletionPoint, w.length = signedWeight t ∧
      signedValue t = (-1 : ℝ) ^ t.length * fixedValue w := by
  have hdpos : 0 < t.length := List.length_pos_iff.mpr ht.1
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
  let f (i : Fin (d + 1)) : SignedPart := t[i.val]'(by rw [hd]; exact i.isLt)
  have he : List.ofFn f = t := by
    apply List.ext_getElem
    · simp [hd]
    · intro i hi hj
      rw [List.getElem_ofFn]
  let s (i : Fin (d + 1)) : ℕ := (f i).1
  let z (i : Fin (d + 1)) : ℂ := indexSign (f i)
  let p (i : Fin (d + 1)) : Bool := decide (prefixProduct z i = -1)
  have hprefix (i : Fin (d + 1)) : prefixProduct z i = ratio 1 ((signPole ∘ p) i) := by
    have hs : prefixProduct z i = 1 ∨ prefixProduct z i = -1 := prefixProduct_sign f i
    rcases hs with h | h <;> norm_num [p, signPole, ratio, letterPole, h]
  have harg : arguments 1 (signPole ∘ p) = z := by
    symm
    apply prefixProduct_injective_of_nonzero
    · intro i
      rw [prefix_arguments]
      exact hprefix i
    · intro i
      have hs : prefixProduct z i = 1 ∨ prefixProduct z i = -1 := prefixProduct_sign f i
      rcases hs with h | h <;> simp [h]
  have hpos (i : Fin (d + 1)) : 0 < s i := (f i).1.pos
  have hAd (h₀ : s 0 = 1) : p 0 = true := by
    by_contra hn
    have hz : z 0 = 1 := by rw [← harg, argument_zero_signPole]; simp [hn]
    have hb : (f 0).2 = false := by
      cases h : (f 0).2
      · rfl
      · norm_num [z, indexSign, h] at hz
    have hfirst : f 0 = (1, false) := Prod.ext (Subtype.ext h₀) hb
    exact ht.2 (by rw [← he, List.ofFn_succ, List.head?_cons, hfirst])
  have hc : Converges s z := harg ▸ converges_coded_signs s p hpos hAd
  have hval : signedValue t = (Li s z).re := by
    rw [← he]
    exact signedValue_ofFn_eq_Li_re f hc
  refine ⟨fixedCode s p, ?_, ?_⟩
  · have hh : (fixedCode s p).length = weight s := by
      rw [← show (fixedWord (fixedCode s p)).length = (fixedCode s p).length from List.length_map _,
        fixedWord_fixedCode, length_code s hpos]
    rw [hh, ← he]
    simp only [signedWeight, weight, List.map_ofFn, List.sum_ofFn, Function.comp_def, s]
  · have hh := fixedValue_fixedCode s p hpos hAd
    rw [harg, ← hval] at hh
    rw [hh, hd, ← mul_assoc, ← mul_pow]
    norm_num

end

end EulerFibonacci
