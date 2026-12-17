import OML.EulerFibonacci.CutoffProfiles
import OML.EulerFibonacci.SignedDeletions

/-! # Integration by parts on a finite cutoff interval -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

private def poleKernel (pole : MovingLetter → ℝ) (p : MovingLetter) (t : ℝ) : ℝ :=
  (t - pole p)⁻¹

/-- A primitive in the integration variable of the variation in the moving parameter. -/
def movingSlotPrimitive (pole velocity : MovingLetter → ℝ) (p : MovingLetter) (t : ℝ) : ℝ :=
  -velocity p * poleKernel pole p t

/-- The coefficient of the logarithmic derivative on an adjacent face. -/
def movingFace (pole velocity : MovingLetter → ℝ) (p q : MovingLetter) : ℝ :=
  (velocity p - velocity q) / (pole p - pole q)

private theorem poleKernel_continuousOn {a b : ℝ} (pole : MovingLetter → ℝ)
    (p : MovingLetter) (hp : ∀ t ∈ Icc a b, t ≠ pole p) :
    ContinuousOn (poleKernel pole p) (Icc a b) :=
  ((continuous_id.sub continuous_const).continuousOn.inv₀
    (fun t ht => sub_ne_zero.mpr (hp t ht)))

private theorem movingSlotPrimitive_deriv (pole velocity : MovingLetter → ℝ)
    (p : MovingLetter) {t : ℝ} (ht : t ≠ pole p) :
    HasDerivAt (movingSlotPrimitive pole velocity p) (velocity p * poleKernel pole p t ^ 2) t := by
  have h := (((hasDerivAt_id t).sub_const (pole p)).inv (sub_ne_zero.mpr ht)).const_mul (-velocity p)
  change HasDerivAt (movingSlotPrimitive pole velocity p)
    (-velocity p * (-1 / (t - pole p) ^ 2)) t at h
  convert h using 1
  simp [poleKernel, div_eq_mul_inv, inv_pow]

private theorem movingFace_kernel (pole velocity : MovingLetter → ℝ)
    (hinj : Function.Injective pole) (p q : MovingLetter) {t : ℝ}
    (hp : t ≠ pole p) (hq : t ≠ pole q) :
    poleKernel pole p t * movingSlotPrimitive pole velocity q t -
        movingSlotPrimitive pole velocity p t * poleKernel pole q t =
      movingFace pole velocity p q * (poleKernel pole p t - poleKernel pole q t) := by
  by_cases he : p = q
  · subst q
    simp [movingFace, mul_comm, sub_self]
  · have hn := hinj.ne he
    unfold movingSlotPrimitive movingFace poleKernel
    field_simp [sub_ne_zero.mpr hn, sub_ne_zero.mpr hp, sub_ne_zero.mpr hq]
    ring

private theorem cutoffCons_self (f : MovingLetter → ℝ → ℝ) (a : ℝ) (p : MovingLetter) (w : MovingWord) :
    iteratedCutoff f a (p :: w) a = 0 := by simp [iteratedCutoff]

private theorem hasDerivWithinAt_iteratedCutoff_cons {a b : ℝ} (hab : a ≤ b)
    {f : MovingLetter → ℝ → ℝ} (p : MovingLetter) (w : MovingWord)
    (hf : ∀ q ∈ p :: w, ContinuousOn (f q) (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (iteratedCutoff f a (p :: w)) (f p t * iteratedCutoff f a w t) (Icc a b) t := by
  have hcont := (hf p List.mem_cons_self).mul (continuousOn_iteratedCutoff hab w
    (fun q hq => hf q (List.mem_cons_of_mem _ hq)))
  change HasDerivWithinAt (fun x => ∫ s in a..x, f p s * iteratedCutoff f a w s) _ _ _
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact integral_hasDerivWithinAt_right
    ((hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcont t ht)

private def internalFaceTerms (edge : MovingLetter → MovingLetter → ℝ) :
    MovingWord → List (ℝ × MovingWord)
  | [] | [_] => []
  | a :: b :: w =>
    (edge a b, a :: w) :: (-edge a b, b :: w) ::
      (internalFaceTerms edge (b :: w)).map (fun x => (x.1, a :: x.2))

private theorem internalFaceTerms_subset (edge : MovingLetter → MovingLetter → ℝ)
    {u : MovingWord} {x : ℝ × MovingWord} (hx : x ∈ internalFaceTerms edge u) :
    x.2 ⊆ u := by
  induction u generalizing x with
  | nil => simp [internalFaceTerms] at hx
  | cons a u ih =>
    cases u with
    | nil => simp [internalFaceTerms] at hx
    | cons b u =>
      rcases List.mem_cons.mp hx with rfl | hx
      · intro p hp
        exact (List.mem_cons.mp hp).elim (fun h => h ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fun _ hp => List.mem_cons_of_mem _ hp
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        intro p hp
        exact (List.mem_cons.mp hp).elim (fun h => h ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (ih hy h))

private theorem signedInternalValue_eq_sum (edge : MovingLetter → MovingLetter → ℝ)
    (F : MovingWord → ℝ) (w : MovingWord) :
    signedInternalValue edge F w = ((internalFaceTerms edge w).map fun x => x.1 * F x.2).sum := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      simp only [signedInternalValue, internalFaceTerms, ih, smul_eq_mul, List.map_cons,
        List.sum_cons, List.map_map, Function.comp_def]
      ring

private theorem continuousOn_sum_terms {a b : ℝ} {β : Type*} (l : List β) (f : β → ℝ → ℝ)
    (hf : ∀ x ∈ l, ContinuousOn (f x) (Icc a b)) :
    ContinuousOn (fun t => (l.map fun x => f x t).sum) (Icc a b) := by
  induction l with
  | nil => exact continuousOn_const
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x List.mem_cons_self).add (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem integral_sum_terms {a b : ℝ} (hab : a ≤ b) {β : Type*} (l : List β) (f : β → ℝ → ℝ)
    (hf : ∀ x ∈ l, ContinuousOn (f x) (Icc a b)) :
    (∫ t in a..b, (l.map fun x => f x t).sum) = (l.map fun x => ∫ t in a..b, f x t).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have htail : ∀ y ∈ l, ContinuousOn (f y) (Icc a b) := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add ((hf x List.mem_cons_self).intervalIntegrable_of_Icc hab)
      ((continuousOn_sum_terms l f htail).intervalIntegrable_of_Icc hab), ih htail]

private theorem continuousOn_internalValue {a b : ℝ} (hab : a ≤ b)
    (f : MovingLetter → ℝ → ℝ) (e : MovingLetter → MovingLetter → ℝ) (w : MovingWord)
    (hf : ∀ p ∈ w, ContinuousOn (f p) (Icc a b)) :
    ContinuousOn (fun t => signedInternalValue e (fun v => iteratedCutoff f a v t) w) (Icc a b) := by
  simp_rw [signedInternalValue_eq_sum]
  apply continuousOn_sum_terms
  intro x hx
  exact continuousOn_const.mul (continuousOn_iteratedCutoff hab x.2
    (fun p hp => hf p (internalFaceTerms_subset e hx hp)))

private theorem integral_mul_internalValue {a b : ℝ} (hab : a ≤ b)
    (f : MovingLetter → ℝ → ℝ) (e : MovingLetter → MovingLetter → ℝ)
    (w : MovingWord) (p : MovingLetter)
    (hf : ∀ q ∈ p :: w, ContinuousOn (f q) (Icc a b)) :
    (∫ t in a..b, f p t * signedInternalValue e (fun v => iteratedCutoff f a v t) w) =
      signedInternalValue e (fun v => iteratedCutoff f a (p :: v) b) w := by
  simp_rw [signedInternalValue_eq_sum, ← List.sum_map_mul_left]
  rw [integral_sum_terms hab]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [iteratedCutoff, ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t _
    ring
  · intro x hx
    exact (hf p List.mem_cons_self).mul (continuousOn_const.mul
      (continuousOn_iteratedCutoff hab x.2
        (fun q hq => hf q (List.mem_cons_of_mem _ (internalFaceTerms_subset e hx hq)))))

/-- The compact cutoff variation is the sum of the two exterior terms
and the adjacent faces. Equal neighboring poles contribute zero. -/
theorem cutoffVariation_eq_faces {a b : ℝ} (hab : a ≤ b)
    (pole velocity : MovingLetter → ℝ) (hinj : Function.Injective pole) (w : MovingWord)
    (hp : ∀ p ∈ w, ∀ t ∈ Icc a b, t ≠ pole p) :
    cutoffVariation (poleKernel pole) (fun p t => velocity p * poleKernel pole p t ^ 2) a w b =
      (match w with
        | [] => 0
        | p :: v => movingSlotPrimitive pole velocity p b * iteratedCutoff (poleKernel pole) a v b) +
      signedInternalValue (movingFace pole velocity) (fun v => iteratedCutoff (poleKernel pole) a v b) w -
      (match w.getLast? with
        | none => 0
        | some p => movingSlotPrimitive pole velocity p a * iteratedCutoff (poleKernel pole) a w.dropLast b) := by
  induction w generalizing b with
  | nil => simp [cutoffVariation, signedInternalValue]
  | cons p w ih =>
    let K := poleKernel pole
    let B := movingSlotPrimitive pole velocity
    let E := movingFace pole velocity
    have hc (q : MovingLetter) (hq : q ∈ p :: w) : ContinuousOn (K q) (Icc a b) :=
      poleKernel_continuousOn pole q (hp q hq)
    cases w with
    | nil =>
      have hd (t : ℝ) (ht : t ∈ Ioo a b) :
          HasDerivAt (B p) (velocity p * K p t ^ 2) t :=
        movingSlotPrimitive_deriv pole velocity p (hp p List.mem_cons_self t (mem_Icc_of_Ioo ht))
      have hc' : ContinuousOn (B p) (Icc a b) := continuousOn_const.mul (hc p List.mem_cons_self)
      have hd' : IntervalIntegrable (fun t => velocity p * K p t ^ 2) volume a b :=
        (continuousOn_const.mul ((hc p List.mem_cons_self).pow _)).intervalIntegrable_of_Icc hab
      have hi := integral_eq_sub_of_hasDerivAt_of_le hab hc' hd hd'
      simpa [cutoffVariation, iteratedCutoff, signedInternalValue, K, B] using hi
    | cons q w =>
      let I (v : MovingWord) := iteratedCutoff K a v
      let J (t : ℝ) := signedInternalValue E (fun v => I v t) (q :: w)
      let L (t : ℝ) :=
        match (q :: w).getLast? with
        | none => 0
        | some r => B r a * I (q :: w).dropLast t
      have hB : ContinuousOn (B p) (Icc a b) := continuousOn_const.mul (hc p List.mem_cons_self)
      have hK := hc p List.mem_cons_self
      have hKq := hc q (by simp)
      have hi (v : MovingWord) (hv : v ⊆ p :: q :: w) : ContinuousOn (I v) (Icc a b) :=
        continuousOn_iteratedCutoff hab v (fun r hr => hc r (hv hr))
      have hI := hi (q :: w) (fun r hr => List.mem_cons_of_mem _ hr)
      have hIw := hi w (fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      have hJ : ContinuousOn J (Icc a b) :=
        continuousOn_internalValue hab K E (q :: w) (fun r hr => hc r (List.mem_cons_of_mem _ hr))
      have hL : ContinuousOn L (Icc a b) := by
        unfold L
        split
        · exact continuousOn_const
        · exact continuousOn_const.mul (hi _ (fun r hr =>
            List.mem_cons_of_mem _ (List.dropLast_subset _ hr)))
      let G (t : ℝ) :=
        E p q * (K p t * I w t - K q t * I w t) + K p t * J t - K p t * L t
      have hG : ContinuousOn G (Icc a b) :=
        ((continuousOn_const.mul ((hK.mul hIw).sub (hKq.mul hIw))).add (hK.mul hJ)).sub (hK.mul hL)
      have hDer (t : ℝ) (ht : t ∈ Icc a b) :
          HasDerivWithinAt (B p) (velocity p * K p t ^ 2) (Icc a b) t :=
        (movingSlotPrimitive_deriv pole velocity p (hp p List.mem_cons_self t ht)).hasDerivWithinAt
      have hInt := integral_deriv_mul_eq_sub_of_hasDerivWithinAt
        (a := a) (b := b) (u := B p) (v := I (q :: w))
        (u' := fun t => velocity p * K p t ^ 2)
        (v' := fun t => K q t * I w t)
        (by rwa [uIcc_of_le hab])
        (by rw [uIcc_of_le hab]; exact fun t ht =>
          hasDerivWithinAt_iteratedCutoff_cons hab q w (fun r hr => hc r (List.mem_cons_of_mem _ hr)) ht)
        ((continuousOn_const.mul (hK.pow 2)).intervalIntegrable_of_Icc hab)
        ((hKq.mul hIw).intervalIntegrable_of_Icc hab)
      rw [show I (q :: w) a = 0 from cutoffCons_self K a q w, mul_zero, sub_zero] at hInt
      have he : cutoffVariation K (fun r t => velocity r * K r t ^ 2) a (p :: q :: w) b =
          (∫ t in a..b, velocity p * K p t ^ 2 * I (q :: w) t + B p t * (K q t * I w t)) +
            ∫ t in a..b, G t := by
        have hdi : IntervalIntegrable (fun t => velocity p * K p t ^ 2 * I (q :: w) t +
            B p t * (K q t * I w t)) volume a b :=
          (((continuousOn_const.mul (hK.pow 2)).mul hI).add (hB.mul (hKq.mul hIw)))
            |>.intervalIntegrable_of_Icc hab
        rw [← intervalIntegral.integral_add hdi (hG.intervalIntegrable_of_Icc hab)]
        rw [cutoffVariation]
        apply integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        dsimp only
        rw [ih ht.1 (fun r hr x hx => hp r (List.mem_cons_of_mem _ hr) x (Icc_subset_Icc_right ht.2 hx))]
        have hh := movingFace_kernel pole velocity hinj p q
          (hp p List.mem_cons_self t ht) (hp q (by simp) t ht)
        change K p t * B q t - B p t * K q t = E p q * (K p t - K q t) at hh
        change velocity p * K p t ^ 2 * I (q :: w) t + K p t * (B q t * I w t + J t - L t) =
          velocity p * K p t ^ 2 * I (q :: w) t + B p t * (K q t * I w t) + G t
        dsimp [G]
        linear_combination hh * I w t
      have hright : (∫ t in a..b, K p t * L t) =
          match (p :: q :: w).getLast? with
          | none => 0
          | some r => B r a * I (p :: q :: w).dropLast b := by
        unfold L
        rw [List.getLast?_cons_cons, List.dropLast_cons_cons]
        split
        · simp
        · rw [show I (p :: (q :: w).dropLast) b =
            (∫ t in a..b, K p t * I (q :: w).dropLast t) from rfl, ← intervalIntegral.integral_const_mul]
          apply integral_congr
          intro t _
          ring
      have hF : IntervalIntegrable (fun t => E p q * (K p t * I w t - K q t * I w t)) volume a b :=
        (continuousOn_const.mul ((hK.mul hIw).sub (hKq.mul hIw))).intervalIntegrable_of_Icc hab
      have hJ' : IntervalIntegrable (fun t => K p t * J t) volume a b := (hK.mul hJ).intervalIntegrable_of_Icc hab
      have hL' : IntervalIntegrable (fun t => K p t * L t) volume a b := (hK.mul hL).intervalIntegrable_of_Icc hab
      have hp' : IntervalIntegrable (fun t => K p t * I w t) volume a b := (hK.mul hIw).intervalIntegrable_of_Icc hab
      have hq' : IntervalIntegrable (fun t => K q t * I w t) volume a b := (hKq.mul hIw).intervalIntegrable_of_Icc hab
      rw [he, hInt]
      dsimp only [G]
      rw [intervalIntegral.integral_sub (hF.add hJ') hL', intervalIntegral.integral_add hF hJ',
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hp' hq', hright]
      rw [show (∫ t in a..b, K p t * J t) =
          signedInternalValue E (fun v => I (p :: v) b) (q :: w) from
        integral_mul_internalValue hab K E (q :: w) p hc]
      let last := match (p :: q :: w).getLast? with
        | none => 0
        | some r => B r a * I (p :: q :: w).dropLast b
      change B p b * I (q :: w) b + (E p q * (I (p :: w) b - I (q :: w) b) +
        signedInternalValue E (fun v => I (p :: v) b) (q :: w) - last) =
        B p b * I (q :: w) b + signedInternalValue E (fun v => I v b) (p :: q :: w) - last
      rw [signedInternalValue]
      simp only [smul_eq_mul]
      ring

/-- Finite-cutoff derivative in the exterior and adjacent-face form. -/
theorem hasDerivAt_cutoffIntegral_faces {a b z : ℝ} (hab : a ≤ b)
    (pole : ℝ → MovingLetter → ℝ) (velocity : MovingLetter → ℝ) (w : MovingWord)
    (hinj : Function.Injective (pole z))
    (hd : ∀ p ∈ w, HasDerivAt (fun s => pole s p) (velocity p) z)
    (hp : ∀ᶠ s in 𝓝 z, ∀ p ∈ w, ∀ t ∈ Icc a b, t ≠ pole s p) :
    HasDerivAt (fun s => cutoffIntegral a (w.map (pole s)) b)
      ((match (generalizing := false) w with
        | [] => 0
        | p :: v => movingSlotPrimitive (pole z) velocity p b * cutoffIntegral a (v.map (pole z)) b) +
        signedInternalValue (movingFace (pole z) velocity) (fun v => cutoffIntegral a (v.map (pole z)) b) w -
        (match w.getLast? with
        | none => 0
        | some p => movingSlotPrimitive (pole z) velocity p a *
            cutoffIntegral a (w.dropLast.map (pole z)) b)) z := by
  have h := hasDerivAt_cutoffIntegral hab pole velocity w hd hp
  change HasDerivAt _ (cutoffVariation (poleKernel (pole z))
    (fun p t => velocity p * poleKernel (pole z) p t ^ 2) a w b) z at h
  rw [cutoffVariation_eq_faces hab (pole z) velocity hinj w hp.self_of_nhds] at h
  have hk (v : MovingWord) : iteratedCutoff (poleKernel (pole z)) a v b =
      cutoffIntegral a (v.map (pole z)) b := iteratedCutoff_poles v (pole z) a b
  cases w <;> simpa only [hk] using h

end

end EulerFibonacci
