module

public import OML.PolylogDepth.AngularEndpoint

/-!
# Composition at the moving cutoff

The first component of a cut is the outer prefix, integrated on
the final segment. The suffix is integrated on the first segment.
The estimates apply to the individual prefixes and suffixes.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set Polynomial intervalIntegral
open MeasureTheory (volume)
open scoped Interval

variable {ι : Type*} {ω : ι → ℝ → ℂ} {a b d : ℝ} {w : List ι}

/-- Sum over all cuts of the word, including both empty pieces. -/
def cuts : List ι → (List ι → List ι → ℂ) → ℂ
  | [], F => F [] []
  | i :: v, F => F [] (i :: v) + cuts v (fun u => F (i :: u))

theorem cuts_integral (w : List ι) (f : ℝ → ℂ) (F : List ι → List ι → ℝ → ℂ)
    (h : ∀ u v, u ++ v = w → IntervalIntegrable (fun x => f x * F u v x) volume a b) :
    IntervalIntegrable (fun x => f x * cuts w (fun u v => F u v x)) volume a b ∧
      (∫ x in a..b, f x * cuts w (fun u v => F u v x)) =
        cuts w (fun u v => ∫ x in a..b, f x * F u v x) := by
  induction w generalizing F with
  | nil => exact ⟨h [] [] rfl, rfl⟩
  | cons i w ih =>
    have h₁ := h [] _ rfl
    obtain ⟨h₂, he⟩ := ih (fun u => F (i :: u))
      (fun u v huv => h _ _ (by rw [List.cons_append, huv]))
    simp only [cuts, mul_add]
    exact ⟨h₁.add h₂, by rw [integral_add h₁ h₂, he]⟩

/-- Composition holds in either orientation, for integrable forms. -/
theorem iter_join (hω : ∀ i ∈ w, IntervalIntegrable (ω i) volume a d) (hb : b ∈ [[a,d]])
    {y : ℝ} (hy : y ∈ [[a,d]]) :
    iter ω a w y = cuts w (fun u v => iter ω b u y * iter ω a v b) := by
  induction w generalizing y with
  | nil => simp [iter, cuts]
  | cons i w ih =>
    have hi := hω i List.mem_cons_self
    have hw (j) (hj : j ∈ w) := hω j (List.mem_cons_of_mem _ hj)
    have h := hi.mul_continuousOn (iter_continuous hw)
    have hs := uIcc_subset_uIcc hb hy
    rw [iter, ← integral_add_adjacent_intervals (h.mono_set (uIcc_subset_uIcc_left hb))
      (h.mono_set hs), cuts, iter, one_mul, iter]
    congr 1
    let F (u v : List ι) (x : ℝ) := iter ω b u x * iter ω a v b
    have hf (u v : List ι) (huv : u ++ v = w) :
        IntervalIntegrable (fun x => ω i x * F u v x) volume b y := by
      have hu (j) (hj : j ∈ u) : IntervalIntegrable (ω j) volume b y :=
        (hw j (huv ▸ List.mem_append_left v hj)).mono_set hs
      exact (hi.mono_set hs).mul_continuousOn ((iter_continuous hu).fun_mul continuousOn_const)
    refine Eq.trans ?_ ((cuts_integral w (ω i) F hf).2.trans ?_)
    · apply integral_congr
      intro x hx
      simp only [ih hw (hs hx), F]
    congr 1
    funext u v
    simp only [F, iter, ← mul_assoc, integral_mul_const]

theorem cuts_expansion {F : List ι → List ι → ℝ → ℂ} {n : ℕ}
    (h : ∀ u v, u ++ v = w → ∃ P : ℂ[X], P.natDegree ≤ n ∧ Expansion (F u v) P) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ Expansion (fun t => cuts w (fun u v => F u v t)) P := by
  induction w generalizing F with
  | nil => exact h [] [] rfl
  | cons i w ih =>
    obtain ⟨P, hp, he⟩ := h [] _ rfl
    obtain ⟨Q, hq, hf⟩ := ih (F := fun u => F (i :: u))
      (fun u v huv => h _ _ (by rw [List.cons_append, huv]))
    exact ⟨P+Q, (natDegree_add_le _ _).trans (max_le hp hq), he.add hf⟩

theorem join_expansion {F G : List ι → ℝ → ℂ}
    (hF : ∀ u : List ι, (∀ i ∈ u, i ∈ w) →
      ∃ P : ℂ[X], P.natDegree ≤ u.length ∧ Expansion (F u) P)
    (hG : ∀ v : List ι, (∀ i ∈ v, i ∈ w) →
      ∃ Q : ℂ[X], Q.natDegree ≤ v.length ∧ Expansion (G v) Q) :
    ∃ P : ℂ[X], P.natDegree ≤ w.length ∧
      Expansion (fun t => cuts w (fun u v => F u t * G v t)) P := by
  apply cuts_expansion (F := fun u v t => F u t * G v t)
  intro u v huv
  obtain ⟨P, hp, he⟩ := hF u (fun _ hi => huv ▸ List.mem_append_left v hi)
  obtain ⟨Q, hq, hf⟩ := hG v (fun _ hi => huv ▸ List.mem_append_right u hi)
  exact ⟨P*Q, natDegree_mul_le.trans (by rw [← huv, List.length_append]; omega), he.mul hf⟩

/-- A fixed interval ending at one. Inside it no limiting regular pole
occurs. A pole over one must have nonzero speed. -/
theorem near_one_expansion (z : ι → ℂ) (c : ι → ℤ) (w : List ι)
    (hb : 0 ≤ b) (ha : a ∈ Ioo b 1)
    (hz : ∀ i ∈ w, z i ≠ 1 → ∀ x ∈ Ioo b 1, (x : ℂ) ≠ z i)
    (hc : ∀ i ∈ w, z i = 1 → c i ≠ 0) :
    ∃ P : ℂ[X], P.natDegree ≤ w.length ∧ Expansion (fun t => iter (movingForm z c t) a w 1) P := by
  have hint : ∀ᶠ t in 𝓝[>] 0, ∀ i ∈ w, IntervalIntegrable (movingForm z c t i) volume a 1 := by
    refine (eventually_all_finite w.finite_toSet).mpr ?_
    intro i hi
    have h : ∀ᶠ t in 𝓝[>] 0, ∀ x ∈ Icc a 1, (x : ℂ) ≠ deform (z i) (-c i) t := by
      by_cases h₀ : z i = 0
      · exact Eventually.of_forall fun t x hx => by
          have hx' := (hb.trans_lt ha.1).trans_le hx.1
          simp [deform, h₀, hx'.ne']
      by_cases h₁ : c i = 0
      · have hn : z i ≠ 1 := fun h => hc i hi h h₁
        refine Eventually.of_forall fun t x hx => ?_
        simp only [deform, h₁, neg_zero, phase, Int.cast_zero, zero_mul, Complex.ofReal_zero,
          Complex.exp_zero, mul_one]
        rcases hx.2.eq_or_lt with rfl | hx'
        · simpa using hn.symm
        exact hz i hi hn x ⟨ha.1.trans_le hx.1, hx'⟩
      filter_upwards [deform_nonreal h₀ (neg_ne_zero.mpr h₁)] with t ht x _ he
      exact ht (by rw [← he, Complex.ofReal_im])
    filter_upwards [h] with t ht
    exact (density_continuous (fun x hx => norm_pos_iff.mpr (sub_ne_zero.mpr (ht x hx)))).intervalIntegrable_of_Icc ha.2.le
  obtain ⟨P, hp, he⟩ := join_expansion (w := w)
    (F := fun u t => iter (movingForm z c t) (1 - Real.sqrt t) u 1)
    (G := fun v t => iter (movingForm z c t) a v (1 - Real.sqrt t))
    (fun u hu => last_expansion z c u (fun i hi => hc i (hu i hi)))
    (fun v hv => first_expansion z c v hb ha (fun i hi => hz i (hv i hi)))
  refine ⟨P, hp, he.congr ?_⟩
  filter_upwards [hint, sqrt_limit.eventually_lt_const (sub_pos.mpr ha.2)] with t ht ht'
  have hu : 1 - Real.sqrt t ∈ [[a,1]] := mem_uIcc.mpr
    (.inl ⟨by linarith, sub_le_self _ (Real.sqrt_nonneg _)⟩)
  exact (iter_join ht hu right_mem_uIcc).symm

/-- Such a straight neighborhood can be chosen for any finite word. -/
theorem exists_near_one_expansion (z : ι → ℂ) (c : ι → ℤ) (w : List ι)
    (hc : ∀ i ∈ w, z i = 1 → c i ≠ 0) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Ioo b 1, ∃ P : ℂ[X], P.natDegree ≤ w.length ∧
      Expansion (fun t => iter (movingForm z c t) a w 1) P := by
  have h : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), ∀ i ∈ w, z i ≠ 1 → (x : ℂ) ≠ z i := by
    refine (eventually_all_finite w.finite_toSet).mpr ?_
    intro i _
    by_cases hz : z i = 1
    · exact Eventually.of_forall fun _ h => (h hz).elim
    have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) :=
      (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds
    exact (hlim.eventually_ne (Ne.symm hz)).mono fun _ ht _ => ht
  obtain ⟨b, hb, hs⟩ := mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset zero_lt_one |>.mp h
  obtain ⟨b', hb', hb''⟩ := exists_between hb.2
  exact ⟨b', ⟨hb.1.trans_lt hb', hb''⟩, fun _ ha =>
    near_one_expansion z c w (hb.1.trans hb'.le) ha
      (fun i hi hn x hx => hs ⟨hb'.trans hx.1, hx.2⟩ i hi hn) hc⟩

end PolylogDepth.Angular
