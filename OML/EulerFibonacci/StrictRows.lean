import OML.EulerFibonacci.FixedDictionary
import OML.EulerFibonacci.FixedWordMembership
import OML.EulerFibonacci.MobiusPullback

/-! # The strict numerical rows and their integral values -/

namespace EulerFibonacci

noncomputable section

open PolylogDepth PolylogDepth.Radial Filter Topology DeletionPoint
variable {d : ℕ}

/-- Each part contributes a run of zeros and one nonzero letter. -/
def compositionWord (a : DeletionPoint) (s : List ℕ+) : List DeletionPoint :=
  s.flatMap fun (p : ℕ+) => List.replicate ((p : ℕ) - 1) zero ++ [a]

theorem compositionWord_length (a : DeletionPoint) (s : List ℕ+) :
    (compositionWord a s).length = (s.map (fun p : ℕ+ => (p : ℕ))).sum := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change (List.replicate ((p : ℕ) - 1) zero ++ [a] ++ compositionWord a s).length = _
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      List.map_cons, List.sum_cons, Nat.sub_add_cancel p.pos, ih]

private theorem compositionWord_last (a : DeletionPoint) (s : List ℕ+) (hs : s ≠ []) :
    (compositionWord a s).getLast? = some a := by
  induction s with
  | nil => contradiction
  | cons p s ih =>
    by_cases h : s = []
    · subst s
      simp [compositionWord, List.getLast?_append]
    · have hq := ih h
      change ((List.replicate ((p : ℕ) - 1) zero ++ [a]) ++ compositionWord a s).getLast? = _
      rw [List.getLast?_append]
      rw [hq]
      rfl

private theorem compositionWord_one_letters (s : List ℕ+) :
    ∀ p ∈ compositionWord one s, p ≠ negOne := by
  intro p hp
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hp
  rcases List.mem_append.mp hq with h | h <;> simp_all [List.mem_replicate]

private theorem compositionWord_ofFn (s : Fin d → ℕ+) (p : Bool) :
    compositionWord (if p then negOne else one) (List.ofFn s) =
      fixedCode (fun i => (s i : ℕ)) (fun _ => p) := by
  unfold compositionWord fixedCode
  have he : (List.ofFn fun i => ((s i : ℕ), p)) =
      (List.ofFn s).map (fun (q : ℕ+) => ((q : ℕ), p)) := by simp [List.map_ofFn, Function.comp_def]
  rw [he, List.flatMap_map]

private theorem signedHarmonic_of_index_tendsto {d : ℕ} (f : Fin d → ℕ+ × ℝ)
    (t : List (ℕ+ × ℝ)) (ht : t.length = d)
    (hf : ∀ i : Fin t.length, f (i.cast ht) = t[i])
    (h : Converges (fun i => (f i).1) (fun i => ((f i).2 : ℂ))) :
    Tendsto (fun n => signedHarmonic (fun x : ℕ+ × ℝ => (x.1 : ℕ)) Prod.snd n t)
      atTop (𝓝 (Li (fun i => (f i).1) (fun i => ((f i).2 : ℂ))).re) := by
  subst d
  have he : f = fun i : Fin t.length => t[i] := funext hf
  subst f
  obtain ⟨x, hx⟩ := h
  have hLi := hx.limUnder_eq
  change Li _ _ = x at hLi
  rw [hLi]
  rw [funext (partialSum_eq_signedHarmonic (fun x : ℕ+ × ℝ => (x.1 : ℕ)) Prod.snd t)] at hx
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto x).comp hx

private theorem strictPartialSum_ofFn_tendsto {d : ℕ} (a : ℝ) (s : Fin (d + 1) → ℕ+)
    (h : Converges (fun i => (s i : ℕ)) (Fin.cons (a : ℂ) fun _ => 1)) :
    Tendsto (strictPartialSum a (List.ofFn s)) atTop
      (𝓝 (Li (fun i => (s i : ℕ)) (Fin.cons (a : ℂ) fun _ => 1)).re) := by
  let f : Fin (d + 1) → ℕ+ × ℝ := fun i =>
    (s i, (Fin.cons a (fun _ => 1) : Fin (d + 1) → ℝ) i)
  have he : outerArgument a (List.ofFn s) = List.ofFn f := by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp [outerArgument, f, Function.comp_def, List.map_ofFn]
  have hz : (fun i => ((f i).2 : ℂ)) = Fin.cons (a : ℂ) (fun _ : Fin d => 1) := by
    funext i
    cases i using Fin.cases <;> simp [f]
  have hc : Converges (fun i => (f i).1) (fun i => ((f i).2 : ℂ)) := by rwa [hz]
  have hh := signedHarmonic_of_index_tendsto f (List.ofFn f) List.length_ofFn
    (by
      intro i
      change f (i.cast List.length_ofFn) = (List.ofFn f)[i.val]
      rw [List.getElem_ofFn]
      rfl) hc
  rw [hz] at hh
  change Tendsto (fun n => signedHarmonic (fun x : ℕ+ × ℝ => (x.1 : ℕ))
    Prod.snd n (outerArgument a (List.ofFn s))) atTop _
  rwa [he]

private theorem strictValue_ofFn_eq_Li {d : ℕ} (a : ℝ) (s : Fin (d + 1) → ℕ+)
    (h : Converges (fun i => (s i : ℕ)) (Fin.cons (a : ℂ) fun _ => 1)) :
    strictValue a (List.ofFn s) = (Li (fun i => (s i : ℕ)) (Fin.cons (a : ℂ) fun _ => 1)).re :=
  (strictPartialSum_ofFn_tendsto a s h).limUnder_eq

private theorem term_outer {d : ℕ} (a : ℂ) (s : Fin (d + 1) → ℕ) (m : Chain (d + 1)) :
    term s (Fin.cons a fun _ => 1) m = coeff s 1 m * a ^ height m := by
  rw [term, coeff, Fin.prod_univ_succ]
  simp [div_eq_mul_inv, mul_comm]

private theorem half_series {d : ℕ} (s : Fin (d + 1) → ℕ) :
    Converges s (Fin.cons (1 / 2 : ℂ) fun _ => 1) ∧
      Li s (Fin.cons (1 / 2 : ℂ) fun _ => 1) = series s 1 (1 / 2) := by
  have h := summable_series s (q := 1) (fun i => by simp) (r := 1 / 2) (by norm_num) (by norm_num)
  have he (m : Chain (d + 1)) :
      term s (Fin.cons (1 / 2 : ℂ) fun _ => 1) m = coeff s 1 m * ((1 / 2 : ℝ) : ℂ) ^ height m := by
    rw [term_outer]
    norm_num
  have hh := li_of_summable (h.congr fun m => (he m).symm)
  exact ⟨hh.1, by rw [hh.2, series]; exact tsum_congr he⟩

/-- The strict radial power series on the entire real unit interval.
All positive parts are allowed because the upper endpoint is interior. -/
theorem fixedInteriorComplex_series_ofFn {d : ℕ} (s : Fin (d + 1) → ℕ+)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    fixedInteriorComplex (compositionWord one (List.ofFn s)) r =
      (-1 : ℂ) ^ (d + 1) * series (fun i => (s i : ℕ)) 1 r := by
  let t (i : Fin (d + 1)) : ℕ := s i
  have hcode : fixedWord (compositionWord one (List.ofFn s)) = code t (fun _ => 1) := by
    simpa [t, signPole, Function.comp_def] using
      (congrArg fixedWord (compositionWord_ofFn s false)).trans (fixedWord_fixedCode t (fun _ => false))
  have hlim := (expansion (b := 1) one_ne_zero t (fun _ => 1) (fun i => (s i).pos)
    (fun _ => by simp [ratio, letterPole])).limit (r := r) hr.1 hr.2
  have h := (fixedInterior_accurate (compositionWord one (List.ofFn s)) hr).constant
  rw [hcode] at h
  have hq : ratio 1 ∘ (fun _ : Fin (d + 1) => (1 : Pole)) = 1 := by
    funext i
    simp [ratio, letterPole]
  rw [hq] at hlim
  exact h.unique (LogConstant.of_limit (hlim.comp initial_limit))

private theorem fixedInterior_half_ofFn {d : ℕ} (s : Fin (d + 1) → ℕ+) :
    fixedInterior (compositionWord one (List.ofFn s)) (1 / 2) =
      (-1 : ℝ) ^ (d + 1) * strictValue (1 / 2) (List.ofFn s) := by
  have ht := half_series (fun i => (s i : ℕ))
  have hh := fixedInteriorComplex_series_ofFn s (r := 1 / 2) (by constructor <;> norm_num)
  have harg : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have hpow : (-1 : ℂ) ^ (d + 1) = Complex.ofReal ((-1 : ℝ) ^ (d + 1)) := by push_cast; rfl
  rw [fixedInterior, hh, ← ht.2, strictValue_ofFn_eq_Li (1 / 2) s (by simpa using ht.1), harg, hpow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem negative_arguments (d : ℕ) :
    arguments 1 (signPole ∘ fun _ : Fin (d + 1) => true) =
      Fin.cons (-1 : ℂ) (fun _ => 1) := by
  funext i
  cases i using Fin.cases
  · rw [arguments, Ratios.ratios_zero]
    simp [signPole, letterPole]
  · rw [arguments, Ratios.ratios_succ]
    simp [signPole, letterPole]

/-- Positive exponents ensure convergence of the strict series with negative outer argument. -/
theorem tendsto_strictPartialSum_negative (s : List ℕ+) (hs : s ≠ []) :
    Tendsto (strictPartialSum (-1) s) atTop (𝓝 (strictValue (-1) s)) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hs
  let f : Fin (t.length + 1) → ℕ+ := fun i => (a :: t)[i.val]'(by simpa using i.isLt)
  have hf : List.ofFn f = a :: t := List.ofFn_getElem (xs := a :: t)
  have hc := converges_coded_signs (fun i => (f i : ℕ)) (fun _ => true)
    (fun i => (f i).pos) (fun _ => rfl)
  rw [negative_arguments] at hc
  have harg : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  have h := strictPartialSum_ofFn_tendsto (-1) f (by rwa [harg])
  rw [← h.limUnder_eq, hf] at h
  exact h

private theorem fixedValue_negative_ofFn {d : ℕ} (s : Fin (d + 1) → ℕ+) :
    fixedValue (compositionWord negOne (List.ofFn s)) =
      (-1 : ℝ) ^ (d + 1) * strictValue (-1) (List.ofFn s) := by
  let t (i : Fin (d + 1)) : ℕ := s i
  let p (_ : Fin (d + 1)) := true
  have hp (i : Fin (d + 1)) : 0 < t i := (s i).pos
  have hc := converges_coded_signs t p hp (fun _ => rfl)
  have he := negative_arguments d
  change Converges t (arguments 1 (signPole ∘ p)) at hc
  rw [he] at hc
  have hv := fixedValue_fixedCode t p hp (fun _ => rfl)
  rw [he] at hv
  rw [strictValue_ofFn_eq_Li (-1) s (by simpa using hc)]
  have harg : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  rw [harg]
  exact (congrArg fixedValue (compositionWord_ofFn s true)).trans hv

/-- The strict negative value is the word integral with the depth sign. -/
theorem fixedValue_compositionWord_negative (s : List ℕ+) (hs : s ≠ []) :
    fixedValue (compositionWord negOne s) = (-1 : ℝ) ^ s.length * strictValue (-1) s := by
  cases s with
  | nil => contradiction
  | cons a t =>
    let f : Fin (t.length + 1) → ℕ+ := fun i => (a :: t)[i.val]'(by simpa using i.isLt)
    have hf : List.ofFn f = a :: t := List.ofFn_getElem (xs := a :: t)
    simpa only [hf, List.length_cons] using fixedValue_negative_ofFn f

/-- The half-argument strict series uses the initial-regularized word
with upper endpoint one half. -/
theorem fixedInterior_compositionWord_half (s : List ℕ+) (hs : s ≠ []) :
    fixedInterior (compositionWord one s) (1 / 2) = (-1 : ℝ) ^ s.length * strictValue (1 / 2) s := by
  cases s with
  | nil => contradiction
  | cons a t =>
    let f : Fin (t.length + 1) → ℕ+ := fun i => (a :: t)[i.val]'(by simpa using i.isLt)
    have hf : List.ofFn f = a :: t := List.ofFn_getElem (xs := a :: t)
    simpa only [hf, List.length_cons] using fixedInterior_half_ofFn f

/-- The half numerical value as the exact integer combination from the
paper's fractional linear substitution. -/
theorem strictValue_half_expansion (s : List ℕ+) (hs : s ≠ []) :
    strictValue (1 / 2) s = (-1 : ℝ) ^ s.length *
      ((pullbackWords halfPullbackLetters (compositionWord one s)).map fun x =>
        (x.1 : ℝ) * fixedValue x.2).sum := by
  rw [← fixedInterior_half_pullback _ (compositionWord_one_letters s) (compositionWord_last one s hs),
    fixedInterior_compositionWord_half s hs, ← mul_assoc, ← mul_pow]
  norm_num

theorem strictValue_negative_mem_eulerModule (s : List ℕ+) (hs : s ≠ []) :
    strictValue (-1) s ∈ eulerModule ((s.map (fun p : ℕ+ => (p : ℕ))).sum) := by
  have hw : compositionWord .negOne s ≠ [] := by
    intro he
    have hl := compositionWord_length .negOne s
    rw [he, List.length_nil] at hl
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hs
    simp only [List.map_cons, List.sum_cons] at hl
    have := a.pos
    omega
  have hm := fixedValue_mem_eulerModule hw
  rw [compositionWord_length] at hm
  have h := Submodule.smul_mem _ ((-1 : OddDenominator) ^ s.length) hm
  change oddDenominatorToReal ((-1 : OddDenominator) ^ s.length) * _ ∈ _ at h
  rw [map_pow, map_neg, map_one, fixedValue_compositionWord_negative s hs,
    ← mul_assoc, ← mul_pow] at h
  simpa using h

/-- Every half-argument strict value belongs to the Euler module of its weight. -/
theorem strictValue_half_mem_eulerModule (s : List ℕ+) (hs : s ≠ []) :
    strictValue (1 / 2) s ∈ eulerModule ((s.map (fun p : ℕ+ => (p : ℕ))).sum) := by
  let w := (s.map (fun p : ℕ+ => (p : ℕ))).sum
  let l := pullbackWords halfPullbackLetters (compositionWord one s)
  have hw : w ≠ 0 := by
    cases s with
    | nil => contradiction
    | cons a t =>
      change (a : ℕ) + _ ≠ 0
      have := a.pos
      omega
  have hm (x : ℤ × List DeletionPoint) (hx : x ∈ l) :
      (x.1 : ℝ) * fixedValue x.2 ∈ eulerModule w := by
    have hl := (mem_pullbackWords_length hx).trans (compositionWord_length one s)
    have hne : x.2 ≠ [] := by
      intro h
      rw [h, List.length_nil] at hl
      exact hw hl.symm
    have hv := fixedValue_mem_eulerModule hne
    rw [hl] at hv
    have h := Submodule.smul_mem _ (x.1 : OddDenominator) hv
    change oddDenominatorToReal (x.1 : OddDenominator) * fixedValue x.2 ∈ _ at h
    rwa [map_intCast] at h
  have hsum : (l.map fun x => (x.1 : ℝ) * fixedValue x.2).sum ∈ eulerModule w := by
    clear_value l
    induction l with
    | nil => exact zero_mem _
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_mem (hm x List.mem_cons_self) (ih fun y hy => hm y (List.mem_cons_of_mem _ hy))
  rw [strictValue_half_expansion s hs]
  have h := Submodule.smul_mem _ ((-1 : OddDenominator) ^ s.length) hsum
  change oddDenominatorToReal ((-1 : OddDenominator) ^ s.length) * _ ∈ _ at h
  rwa [map_pow, map_neg, map_one] at h

theorem halfFamilySpan_le {w : ℕ} (hw : 0 < w) : familySpan w .half ≤ eulerModule w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  have hs : s.val ≠ [] := by
    intro he
    have h := s.property.1
    simp [he] at h
    omega
  have hm := strictValue_half_mem_eulerModule s.val hs
  rwa [s.property.1] at hm

end

end EulerFibonacci
