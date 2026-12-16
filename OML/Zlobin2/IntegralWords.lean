import OML.Zlobin2.AbelCutoff

namespace Zlobin2

open MeasureTheory
open Filter
open ShuffleAlgebra
open scoped Interval Topology

/-- The real coefficient of the logarithmic differential attached to a letter. -/
noncomputable def letterKernel (a : Letter) (t : ℝ) : ℝ :=
  match a with
  | .zero => t⁻¹
  | .sign s => signValue s / (1 - signValue s * t)

/-- The iterated integral with the leftmost letter integrated last, over the
outermost variable. -/
noncomputable def iteratedWordIntegral : Word → ℝ → ℝ
  | [], _ => 1
  | a :: w, t => ∫ x in 0..t, letterKernel a x * iteratedWordIntegral w x

/-- Express the outer-index power series in integral word notation. -/
noncomputable def wordPowerSeries (w : Word) (t : ℝ) : ℝ :=
  match decodeFrom false 0 w with
  | none => 0
  | some u => outerPowerSeries t u

@[simp] theorem wordPowerSeries_encode (u : List Block) (t : ℝ) :
    wordPowerSeries (encode u) t = outerPowerSeries t u := by
  simp [wordPowerSeries, decode_encodeFrom]

@[simp] theorem wordPowerSeries_nil (t : ℝ) : wordPowerSeries [] t = 1 := rfl

private theorem encode_twistFirstSign (s : Bool) (u : List Block) :
    encode (twistFirstSign s u) = encodeFrom s u := by
  cases u with
  | nil => rfl
  | cons b u =>
    obtain ⟨m, t⟩ := b
    cases s <;> cases t <;> rfl

private theorem encode_zero_cons (m : ℕ) (s : Bool) (u : List Block) :
    encode ((m + 1, s) :: u) = .zero :: encode ((m, s) :: u) := rfl

private theorem encode_sign_cons (s : Bool) (u : List Block) :
    encode ((0, s) :: u) = .sign s :: encode (twistFirstSign s u) := by
  rw [encode_twistFirstSign]
  cases s <;> rfl

/-- In integral word notation, the derivative removes the leading letter and
multiplies by that letter's kernel. -/
theorem hasDerivAt_wordPowerSeries (a : Letter) (w : Word) (hw : EndsInSign (a :: w))
    (t : ℝ) (ht : ‖t‖ < 1) (hne : t ≠ 0) :
    HasDerivAt (wordPowerSeries (a :: w)) (letterKernel a t * wordPowerSeries w t) t := by
  obtain ⟨u, hne', hu⟩ := hw.exists_encodeFrom false
  change encode u = a :: w at hu
  cases u with
  | nil => contradiction
  | cons b u =>
    obtain ⟨m, s⟩ := b
    cases m with
    | zero =>
      have ⟨ha, he⟩ := List.cons.inj ((encode_sign_cons s u).symm.trans hu)
      subst a
      subst w
      change HasDerivAt (fun z => wordPowerSeries (.sign s :: encode (twistFirstSign s u)) z) _ t
      simp_rw [← encode_sign_cons s u, wordPowerSeries_encode]
      exact hasDerivAt_outerPowerSeries_sign s u t ht
    | succ m =>
      have ⟨ha, he⟩ := List.cons.inj ((encode_zero_cons m s u).symm.trans hu)
      subst a
      subst w
      change HasDerivAt (fun z => wordPowerSeries (.zero :: encode ((m, s) :: u)) z) _ t
      simp_rw [← encode_zero_cons m s u, wordPowerSeries_encode]
      simpa only [letterKernel, div_eq_mul_inv, mul_comm] using
        hasDerivAt_outerPowerSeries_zero m s u t ht hne

private theorem outerPowerSeries_zero (b : Block) (u : List Block) :
    outerPowerSeries 0 (b :: u) = 0 := by simp [outerPowerSeries]

theorem continuousOn_wordPowerSeries_interval (w : Word) (t : ℝ)
    (ht₁ : t < 1) : ContinuousOn (wordPowerSeries w) (Set.Icc 0 t) := by
  change ContinuousOn (fun x => wordPowerSeries w x) (Set.Icc 0 t)
  cases h : decodeFrom false 0 w with
  | none => simpa [wordPowerSeries, h] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)
  | some u =>
    cases u with
    | nil => simpa [wordPowerSeries, h, outerPowerSeries] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) _)
    | cons b u =>
      intro x hx
      have hx' : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1]; exact hx.2.trans_lt ht₁
      have hd := (hasDerivAt_outerPowerSeries b u x hx').continuousAt.continuousWithinAt
        (s := Set.Icc 0 t)
      simpa [wordPowerSeries, h] using hd

/-- The power series satisfies the defining integral recurrence, including the
leading zero kernel whose value at zero is irrelevant to the integral. -/
theorem wordPowerSeries_integral_cons (a : Letter) (w : Word) (hw : EndsInSign (a :: w))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    wordPowerSeries (a :: w) t = ∫ x in 0..t, letterKernel a x * wordPowerSeries w x := by
  obtain ⟨u, hne, hu⟩ := hw.exists_encodeFrom false
  change encode u = a :: w at hu
  cases u with
  | nil => contradiction
  | cons b u =>
    have hb (x : ℝ) (hx : x ∈ Set.Icc 0 t) : ‖x‖ < 1 := by
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2.trans_lt ht₁
    have hd (x : ℝ) (hx : x ∈ Set.Icc 0 t) :
        HasDerivAt (outerPowerSeries · (b :: u)) (outerPowerDerivative b u x) x :=
      hasDerivAt_outerPowerSeries b u x (hb x hx)
    have hc : ContinuousOn (outerPowerDerivative b u) (Set.Icc 0 t) :=
      fun x hx => (continuousAt_outerPowerDerivative b u x (hb x hx)).continuousWithinAt
    have hi := hc.intervalIntegrable_of_Icc (μ := volume) ht₀
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩) hi
    rw [outerPowerSeries_zero, sub_zero] at he
    rw [← hu, wordPowerSeries_encode, ← he]
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le ht₀] at hx
    have hcut := hasDerivAt_wordPowerSeries a w hw x (hb x ⟨hx.1.le, hx.2.le⟩) hx.1.ne'
    have hfun : wordPowerSeries (a :: w) = fun z => outerPowerSeries z (b :: u) := by
      funext z
      rw [← hu, wordPowerSeries_encode]
    rw [hfun] at hcut
    exact (hd x ⟨hx.1.le, hx.2.le⟩).unique hcut

/-- The iterated integrals with a finite upper endpoint are the signed power
series, using the cumulative-sign convention of the word encoding. -/
theorem iteratedWordIntegral_eq_wordPowerSeries (w : Word) (hw : w = [] ∨ EndsInSign w)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) : iteratedWordIntegral w t = wordPowerSeries w t := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    have he := hw.resolve_left (List.cons_ne_nil a w)
    have htail : w = [] ∨ EndsInSign w := by
      cases he with
      | last => exact Or.inl rfl
      | cons _ h => exact Or.inr h
    rw [iteratedWordIntegral, wordPowerSeries_integral_cons a w he ht₀ ht₁]
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le ht₀] at hx
    change letterKernel a x * iteratedWordIntegral w x = letterKernel a x * wordPowerSeries w x
    rw [ih htail hx.1.le (hx.2.trans ht₁)]

/-- The outer integrand is integrable up to an interior upper endpoint, even
when its leading kernel has a pole at zero. -/
theorem integrableOn_letterKernel_mul_iteratedWordIntegral (a : Letter) (w : Word)
    (hw : EndsInSign (a :: w)) {t : ℝ} (ht₁ : t < 1) :
    IntegrableOn (fun x => letterKernel a x * iteratedWordIntegral w x) (Set.Ioo 0 t) := by
  obtain ⟨u, hne, hu⟩ := hw.exists_encodeFrom false
  change encode u = a :: w at hu
  cases u with
  | nil => contradiction
  | cons b u =>
    have hb (x : ℝ) (hx : x ∈ Set.Icc 0 t) : ‖x‖ < 1 := by
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2.trans_lt ht₁
    have hc : ContinuousOn (outerPowerDerivative b u) (Set.Icc 0 t) :=
      fun x hx => (continuousAt_outerPowerDerivative b u x (hb x hx)).continuousWithinAt
    have hi := hc.integrableOn_Icc (μ := volume)
    apply (hi.mono_set Set.Ioo_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hn := hb x ⟨hx.1.le, hx.2.le⟩
    have hd := hasDerivAt_outerPowerSeries b u x hn
    have hcut := hasDerivAt_wordPowerSeries a w hw x hn hx.1.ne'
    have hfun : wordPowerSeries (a :: w) = fun z => outerPowerSeries z (b :: u) := by
      funext z
      rw [← hu, wordPowerSeries_encode]
    rw [hfun] at hcut
    have htail : w = [] ∨ EndsInSign w := by
      cases hw with
      | last => exact Or.inl rfl
      | cons _ h => exact Or.inr h
    rw [iteratedWordIntegral_eq_wordPowerSeries w htail hx.1.le (hx.2.trans ht₁)]
    exact hd.unique hcut

/-- The iterated integral is the Abel mean of the finite outer cutoffs. -/
theorem iteratedWordIntegral_eq_abel (u : List Block) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    iteratedWordIntegral (encode u) t = (1 - t) * ∑' n, t ^ n * outerCutoff n u := by
  have hu : encode u = [] ∨ EndsInSign (encode u) := by
    cases u with
    | nil => exact Or.inl rfl
    | cons b u => exact Or.inr (encodeFrom_ends false (b :: u) (by simp))
  rw [iteratedWordIntegral_eq_wordPowerSeries _ hu ht₀ ht₁, wordPowerSeries_encode]
  exact outerPowerSeries_eq_abel u t (by rwa [Real.norm_of_nonneg ht₀])

/-- An admissible iterated integral converges at the endpoint to the value
defined by the outer cutoff. -/
theorem tendsto_iteratedWordIntegral (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    Tendsto (iteratedWordIntegral (encode u)) (𝓝[<] (1 : ℝ)) (nhds (outerCutoffValue u)) := by
  apply (tendsto_outerPowerSeries u hu).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hu' : encode u = [] ∨ EndsInSign (encode u) :=
    hu.imp (fun h => by simp [h, encode, encodeFrom])
      (fun h => (admissible_encode_iff u).mpr h |>.1)
  rw [iteratedWordIntegral_eq_wordPowerSeries _ hu' ht.1.le ht.2, wordPowerSeries_encode]

private theorem validWord_tail (a : Letter) (w : Word) (h : EndsInSign (a :: w)) :
    w = [] ∨ EndsInSign w := by
  cases h with
  | last => exact Or.inl rfl
  | cons _ h => exact Or.inr h

private theorem wordPowerSeries_zero (w : Word) (hw : EndsInSign w) : wordPowerSeries w 0 = 0 := by
  obtain ⟨u, hne, he⟩ := hw.exists_encodeFrom false
  change encode u = w at he
  rw [← he, wordPowerSeries_encode]
  cases u with
  | nil => contradiction
  | cons b u => exact outerPowerSeries_zero b u

private theorem derivative_list_sum (f f' : Word → ℝ → ℝ) (t : ℝ) (ws : List Word)
    (hd : ∀ w ∈ ws, HasDerivAt (f w) (f' w t) t) :
    HasDerivAt (fun x => (ws.map fun w => f w x).sum) ((ws.map fun w => f' w t).sum) t := by
  induction ws with
  | nil => simpa only [List.map_nil, List.sum_nil] using hasDerivAt_const t (0 : ℝ)
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hd w (by simp)).add (ih (fun v hv => hd v (by simp [hv])))

private theorem wordSeries_shuffle_ends (u v t : Word) (hu : u = [] ∨ EndsInSign u)
    (hv : v = [] ∨ EndsInSign v) (ht : t ∈ shuffle u v) (hne : u ≠ [] ∨ v ≠ []) :
    EndsInSign t := by
  obtain he | he := shuffle_valid_end u v t hu hv ht
  · have hl := shuffle_length u v t ht
    have hlen : 0 < u.length + v.length := by
      rcases hne with h | h <;> have := List.length_pos_iff.mpr h <;> omega
    simp [he] at hl
    omega
  · exact he

/-- Sum the interleavings by the input from which the outermost letter is
taken. Their two derivatives give the two terms in the product rule. -/
theorem wordPowerSeries_shuffle (u v : Word) (hu : u = [] ∨ EndsInSign u)
    (hv : v = [] ∨ EndsInSign v) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ((shuffle u v).map fun w => wordPowerSeries w t).sum =
      wordPowerSeries u t * wordPowerSeries v t := by
  cases u with
  | nil => simp [products]
  | cons a u =>
    cases v with
    | nil => simp
    | cons b v =>
      have hua := hu.resolve_left (List.cons_ne_nil a u)
      have hvb := hv.resolve_left (List.cons_ne_nil b v)
      have hu' := validWord_tail a u hua
      have hv' := validWord_tail b v hvb
      let F (x : ℝ) := ((shuffle (a :: u) (b :: v)).map fun w => wordPowerSeries w x).sum
      let G (x : ℝ) := wordPowerSeries (a :: u) x * wordPowerSeries (b :: v) x
      have hcF : ContinuousOn F (Set.Icc 0 t) := by
        unfold F
        generalize shuffle (a :: u) (b :: v) = ws
        induction ws with
        | nil => simpa only [List.map_nil, List.sum_nil] using continuousOn_const
        | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (continuousOn_wordPowerSeries_interval w t ht₁).add ih
      have hcG : ContinuousOn G (Set.Icc 0 t) :=
        (continuousOn_wordPowerSeries_interval _ _ ht₁).mul
          (continuousOn_wordPowerSeries_interval _ _ ht₁)
      have hd (x : ℝ) (hx : x ∈ Set.Ioo 0 t) : HasDerivAt (fun y => F y - G y) 0 x := by
        have hx₁ := hx.2.trans ht₁
        have hn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx.1.le]
        have ha := hasDerivAt_wordPowerSeries a u hua x hn hx.1.ne'
        have hb := hasDerivAt_wordPowerSeries b v hvb x hn hx.1.ne'
        have hdG := ha.mul hb
        have hleft := derivative_list_sum (fun w => wordPowerSeries (a :: w))
          (fun w y => letterKernel a y * wordPowerSeries w y) x (shuffle u (b :: v))
          (fun w hw => hasDerivAt_wordPowerSeries a w
            (.cons _ (wordSeries_shuffle_ends _ _ _ hu' hv hw (Or.inr (by simp)))) x hn hx.1.ne')
        have hright := derivative_list_sum (fun w => wordPowerSeries (b :: w))
          (fun w y => letterKernel b y * wordPowerSeries w y) x (shuffle (a :: u) v)
          (fun w hw => hasDerivAt_wordPowerSeries b w
            (.cons _ (wordSeries_shuffle_ends _ _ _ hu hv' hw (Or.inl (by simp)))) x hn hx.1.ne')
        have hFor (c : Letter) (ws : List Word) :
            (ws.map fun w => letterKernel c x * wordPowerSeries w x).sum =
              letterKernel c x * (ws.map fun w => wordPowerSeries w x).sum := by
          induction ws with
          | nil => simp
          | cons w ws ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
        rw [hFor, wordPowerSeries_shuffle u (b :: v) hu' hv hx.1.le hx₁] at hleft
        rw [hFor, wordPowerSeries_shuffle (a :: u) v hu hv' hx.1.le hx₁] at hright
        have hdiff := (hleft.add hright).sub hdG
        have he :
            (fun z => (((shuffle u (b :: v)).map fun w => wordPowerSeries (a :: w) z).sum +
              ((shuffle (a :: u) v).map fun w => wordPowerSeries (b :: w) z).sum) - G z) =
            (fun z => F z - G z) := by
          funext z
          simp only [F, shuffle, products_cons, mergedTerms, List.append_nil, List.map_append,
            List.map_map, List.sum_append, Function.comp_def]
        convert hdiff using 1
        · exact he.symm
        · ring
      have hzero : F 0 - G 0 = 0 := by
        have hf : F 0 = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          exact wordPowerSeries_zero w (wordSeries_shuffle_ends _ _ _ hu hv hw (Or.inl (by simp)))
        simp [hf, G, wordPowerSeries_zero _ hua]
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀ (hcF.sub hcG) hd
        (intervalIntegrable_const (c := (0 : ℝ)))
      rw [intervalIntegral.integral_zero] at he
      change 0 = F t - G t - (F 0 - G 0) at he
      rw [hzero, sub_zero] at he
      exact sub_eq_zero.mp he.symm
termination_by u.length + v.length

theorem iteratedWordIntegral_shuffle (u v : Word) (hu : u = [] ∨ EndsInSign u)
    (hv : v = [] ∨ EndsInSign v) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ((shuffle u v).map fun w => iteratedWordIntegral w t).sum =
      iteratedWordIntegral u t * iteratedWordIntegral v t := by
  rw [iteratedWordIntegral_eq_wordPowerSeries _ hu ht₀ ht₁,
    iteratedWordIntegral_eq_wordPowerSeries _ hv ht₀ ht₁, ← wordPowerSeries_shuffle u v hu hv ht₀ ht₁]
  congr 1
  apply List.map_congr_left
  intro w hw
  exact iteratedWordIntegral_eq_wordPowerSeries w (shuffle_valid_end u v w hu hv hw) ht₀ ht₁

end Zlobin2
