import Mathlib.Analysis.Complex.RealDeriv
import OML.PolylogDepth.OrdinaryEndpoint
import OML.PolylogDepth.SpecializationShuffleBlock
import OML.EulerFibonacci.LogExpansion
import OML.EulerFibonacci.ShuffleExtension
import OML.EulerFibonacci.Deletion

/-! # The real unit-interval word integrals and their endpoint regularization -/

namespace EulerFibonacci

noncomputable section

open Filter Set Polynomial Topology
open scoped ComplexConjugate
open PolylogDepth PolylogDepth.Absolute PolylogDepth.Ordinary PolylogDepth.Radial
open PolylogDepth.Ratios.Shuffle

def fixedLetter : DeletionPoint → Option Pole
  | .zero => none
  | .one => some 1
  | .negOne => some (-1)

def fixedWord (w : List DeletionPoint) : Word := w.map fixedLetter

def fixedPole : DeletionPoint → ℝ
  | .zero => 0
  | .one => 1
  | .negOne => -1

theorem fixedLetter_coordinates (a : DeletionPoint) :
    letterPole (fixedLetter a) = (fixedPole a : ℂ) := by
  cases a <;> simp [fixedLetter, fixedPole, letterPole]

theorem fixedWord_allows (w : List DeletionPoint) : intervalPath.allows (fixedWord w) := by
  intro a ha
  obtain ⟨c, _, hc⟩ := List.mem_map.mp ha
  cases c <;> simp [fixedLetter] at hc <;> simp [← hc, interval_labels]

private theorem raw_fixed_conj (w : List DeletionPoint) (u v : ℝ) :
    conj (raw intervalPath.γ u (fixedWord w) v) = raw intervalPath.γ u (fixedWord w) v := by
  induction w generalizing v with
  | nil => simp [fixedWord, raw]
  | cons a w ih =>
    change conj (raw (line 1) u (fixedLetter a :: fixedWord w) v) = _
    change _ = raw (line 1) u (fixedLetter a :: fixedWord w) v
    rw [raw, ← intervalIntegral.intervalIntegral_conj]
    have hi (t : ℝ) : conj (raw (line 1) u (fixedWord w) t) = raw (line 1) u (fixedWord w) t :=
      ih t
    simp [deriv_line, line, fixedLetter_coordinates, hi]

/-- Initial-end constant term of the fixed word, with interior upper endpoint. -/
def fixedInteriorComplex (w : List DeletionPoint) : ℝ → ℂ :=
  Classical.choose (regular_coefficient (fixedWord_allows w))

/-- Both endpoint tangents are the unit tangents of the real segment. -/
def fixedValueComplex (w : List DeletionPoint) : ℂ := coefficient intervalPath (fixedWord w)

def fixedInterior (w : List DeletionPoint) (x : ℝ) : ℝ := (fixedInteriorComplex w x).re

def fixedValue (w : List DeletionPoint) : ℝ := (fixedValueComplex w).re

theorem fixedInterior_accurate (w : List DeletionPoint) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Accurate (fun t => raw intervalPath.γ (Real.exp (-t)) (fixedWord w) x) (fixedInteriorComplex w x) :=
  (Classical.choose_spec (regular_coefficient (fixedWord_allows w))).1 x hx

theorem fixedInterior_end_accurate (w : List DeletionPoint) :
    Accurate (fun t => fixedInteriorComplex w (1 - Real.exp (-t))) (fixedValueComplex w) :=
  (Classical.choose_spec (regular_coefficient (fixedWord_allows w))).2.1 interval_puncture

theorem fixedInteriorComplex_im (w : List DeletionPoint) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (fixedInteriorComplex w x).im = 0 := by
  apply (fixedInterior_accurate w hx).constant.2.unique
  apply RealConstant.of_limit
  apply tendsto_const_nhds.congr'
  exact .of_forall fun t => by
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (raw_fixed_conj w (Real.exp (-t)) x)
    simp [hr]

theorem fixedValueComplex_im (w : List DeletionPoint) : (fixedValueComplex w).im = 0 := by
  apply (fixedInterior_end_accurate w).constant.2.unique
  apply RealConstant.of_limit
  exact tendsto_const_nhds.congr' (Logarithms.near_target.mono fun _ hx =>
    (fixedInteriorComplex_im w hx).symm)

@[simp] theorem fixedValue_nil : fixedValue [] = 1 := by
  have h : coefficient intervalPath ([] : Word) = 1 :=
    (has_coefficient (show intervalPath.allows ([] : Word) from fixedWord_allows [])).unique
      (coefficient_nil intervalPath)
  change (coefficient intervalPath ([] : Word)).re = _
  simp [h]

private theorem realPart_list_sum (l : List ℂ) : l.sum.re = (l.map Complex.re).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem fixedValue_shuffle (u v : List DeletionPoint) :
    shuffleSum fixedValue u v = fixedValue u * fixedValue v := by
  have ha : intervalPath.allows (fixedWord u ++ fixedWord v) := by
    simpa [fixedWord] using fixedWord_allows (u ++ v)
  have he := congrArg Complex.re (shuffle_coefficient ha)
  rw [Complex.mul_re] at he
  change _ - (fixedValueComplex u).im * (fixedValueComplex v).im = _ at he
  rw [fixedValueComplex_im, zero_mul, sub_zero] at he
  rw [realPart_list_sum] at he
  simp only [List.map_map, Function.comp_def] at he
  rw [show shuffles (fixedWord u) (fixedWord v) =
    (shuffles u v).map fixedWord by
      exact (PolylogDepth.Specialization.ShuffleBlock.map_shuffles fixedLetter u v).symm,
    List.map_map] at he
  exact he.symm

private theorem fixedValue_replicate_endpoint (a : DeletionPoint)
    (h : fixedValueComplex [a] = 0) {n : ℕ} (hn : 0 < n) :
    fixedValue (List.replicate n a) = 0 := by
  have ha : intervalPath.allows [fixedLetter a] := fixedWord_allows [a]
  obtain ⟨l, _, hl⟩ := Logarithms.repeated_coefficients ha
  have h1 := (has_coefficient (fixedWord_allows [a])).unique (by simpa [fixedWord] using hl 1)
  have hz : l = 0 := (by simpa [fixedValueComplex] using h1.symm : l = fixedValueComplex [a]).trans h
  have hr : HasCoefficient intervalPath (fixedWord (List.replicate n a))
      (l ^ n / (n.factorial : ℂ)) := by simpa [fixedWord] using hl n
  unfold fixedValue fixedValueComplex
  rw [(has_coefficient (fixedWord_allows _) ).unique hr, hz, zero_pow hn.ne', zero_div, Complex.zero_re]

theorem fixedValue_replicate_zero {n : ℕ} (hn : 0 < n) :
    fixedValue (List.replicate n .zero) = 0 :=
  fixedValue_replicate_endpoint .zero value_X hn

theorem fixedValue_replicate_one {n : ℕ} (hn : 0 < n) :
    fixedValue (List.replicate n .one) = 0 :=
  fixedValue_replicate_endpoint .one value_Y hn

/-- The upper-end expansion of the initial-regularized function uses the
paper's coordinate `log (1 - x)` and its constant is the fixed word value. -/
theorem fixedInterior_upper_expansion (w : List DeletionPoint) :
    ∃ p : ℝ[X], p.coeff 0 = fixedValue w ∧
      HasLogExpansion (𝓝[<] 1) (fun x => Real.log (1 - x)) (fixedInterior w) p := by
  obtain ⟨P, hP0, hP⟩ := (fixedInterior_end_accurate w).constant.1
  have hSub : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using
        (((continuous_sub_left (1 : ℝ)).continuousAt (x := (1 : ℝ))).continuousWithinAt.tendsto)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hx))
  have hl : Tendsto (fun x : ℝ => -Real.log (1 - x)) (𝓝[<] 1) atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hSub)
  refine ⟨P.comp (-Polynomial.X), ?_, ?_⟩
  · calc
      (P.comp (-Polynomial.X)).coeff 0 = (P.comp (-Polynomial.X)).eval 0 := coeff_zero_eq_eval_zero _
      _ = fixedValue w := by simpa [eval_comp, fixedValue] using hP0
  · have h := hP.comp hl
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1 : ℝ))] with x hx
    dsimp [Function.comp_def, fixedInterior]
    rw [neg_neg, Real.exp_log (sub_pos.mpr hx), eval_comp]
    simp

end

end EulerFibonacci
