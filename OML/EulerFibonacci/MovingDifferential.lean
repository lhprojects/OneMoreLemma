import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import OML.EulerFibonacci.CutoffDifferential
import OML.EulerFibonacci.AnalyticConfluence

/-! # The two moving differential equations -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology MovingLetter DeletionPoint

private def firstVelocity : ℝ → MovingLetter → ℝ
  | z, A => (z ^ 2)⁻¹
  | _, _ => 0

private def squaredVelocity : ℝ → MovingLetter → ℝ
  | z, A => (z ^ 2)⁻¹
  | _, D => -1
  | _, X => 0

private theorem firstScaled_hasDerivAt {z : ℝ} (hz : 0 < z) (p : MovingLetter) :
    HasDerivAt (fun s => firstScaled s p) (firstVelocity z p) z := by
  have he : ∀ᶠ s in 𝓝 z, 0 < s := Ioi_mem_nhds hz
  cases p
  · exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (he.mono fun s hs => by simp only [firstScaled_formula hs])
  · exact ((hasDerivAt_inv hz.ne').neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq
      (he.mono fun s hs => by simp only [firstScaled_formula hs, Pi.neg_apply])
  · exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq
      (he.mono fun s hs => by simp only [firstScaled_formula hs])

private theorem squaredScaled_hasDerivAt {z : ℝ} (hz : 0 < z) (p : MovingLetter) :
    HasDerivAt (fun s => squaredScaled s p) (squaredVelocity z p) z := by
  have he : ∀ᶠ s in 𝓝 z, 0 < s := Ioi_mem_nhds hz
  cases p
  · exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (he.mono fun s hs => by simp only [squaredScaled_formula hs])
  · exact ((hasDerivAt_inv hz.ne').neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq
      (he.mono fun s hs => by simp only [squaredScaled_formula hs, Pi.neg_apply])
  · exact (hasDerivAt_id z).neg.congr_of_eventuallyEq
      (he.mono fun s hs => by simp only [squaredScaled_formula hs, Pi.neg_apply, id_eq])

private theorem firstScaled_injective {z : ℝ} (hz : 0 < z) :
    Function.Injective (firstScaled z) := by
  rw [firstScaled_formula hz]
  have hi := inv_pos.mpr hz
  intro p q he
  cases p <;> cases q <;> first | rfl | (dsimp at he; linarith)

private theorem squaredScaled_injective {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (squaredScaled z) := by
  rw [squaredScaled_formula hz.1]
  have hi : 1 < z⁻¹ := (one_lt_inv₀ hz.1).mpr hz.2
  have h₀ := hz.1
  have h₁ := hz.2
  intro p q he
  cases p <;> cases q <;> first | rfl | (dsimp at he; linarith)

private def realFaceValue (left right : MovingLetter → ℝ)
    (edge : MovingLetter → MovingLetter → ℝ)
    (F : MovingWord → ℝ) (w : MovingWord) : ℝ :=
  (match w with | [] => 0 | p :: v => left p * F v) +
  signedInternalValue edge F w -
  (match w.getLast? with | none => 0 | some p => right p * F w.dropLast)

private theorem realFaceValue_add_const (r : ℝ) (left right : MovingLetter → ℝ)
    (edge : MovingLetter → MovingLetter → ℝ) (F : MovingWord → ℝ) (w : MovingWord) :
    realFaceValue (fun p => left p + r) (fun p => right p + r) (fun p q => edge p q + r) F w =
      realFaceValue left right edge F w := by
  have ht (p : MovingLetter) (v : MovingWord) (G : MovingWord → ℝ) :
      signedInternalValue (fun p q => edge p q + r) G (p :: v) =
        signedInternalValue edge G (p :: v) + r * G (p :: v).dropLast - r * G v := by
    induction v generalizing p G with
    | nil => simp [signedInternalValue]
    | cons q v ih =>
      simp only [signedInternalValue, smul_eq_mul, List.dropLast_cons_cons]
      rw [ih q (fun k => G (p :: k))]
      ring
  cases w with
  | nil => rfl
  | cons p v =>
    unfold realFaceValue
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp
      (show (p :: v).getLast? ≠ none by simp)
    rw [hq, ht p v F]
    ring

private theorem realFaceValue_congr {l r l' r' : MovingLetter → ℝ}
    {e e' : MovingLetter → MovingLetter → ℝ} (F : MovingWord → ℝ) (w : MovingWord)
    (hl : ∀ p, w.head? = some p → l p = l' p)
    (hr : ∀ p, w.getLast? = some p → r p = r' p)
    (he : ∀ p q, p ≠ q → e p q = e' p q) :
    realFaceValue l r e F w = realFaceValue l' r' e' F w := by
  have hi (v : MovingWord) (G : MovingWord → ℝ) :
      signedInternalValue e G v = signedInternalValue e' G v := by
    induction v generalizing G with
    | nil => rfl
    | cons p v ih =>
      cases v with
      | nil => rfl
      | cons q v =>
        by_cases hp : p = q
        · subst q
          simp only [signedInternalValue, sub_self, zero_add]
          exact ih _
        · simp only [signedInternalValue, he p q hp]
          rw [ih]
  unfold realFaceValue
  rw [hi]
  clear hi
  cases w with
  | nil => rfl
  | cons p v =>
    simp only [hl p rfl]
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp
      (show (p :: v).getLast? ≠ none by simp)
    simp only [hq, hr q hq]

private theorem scaled_log_derivative {z k g' : ℝ} {g f : ℝ → ℝ}
    (hz : 0 < z) (hg : HasDerivAt g g' z) (hgz : g z ≠ 0)
    (hf : HasDerivAt (fun s => Real.log (f s)) k z)
    (he : ∀ᶠ s in 𝓝 z, f s = s * g s) :
    g' / g z + z⁻¹ = k := by
  have hd := ((hasDerivAt_id z).mul hg).log (mul_ne_zero hz.ne' hgz)
  have he' : (fun s => Real.log (f s)) =ᶠ[𝓝 z] fun s => Real.log (s * g s) :=
    he.mono fun s hs => congrArg Real.log hs
  have h := (hd.congr_of_eventuallyEq he').unique hf
  change (1 * g z + z * g') / (z * g z) = k at h
  rw [← h]
  field_simp [hz.ne', hgz]; ring

private theorem firstInner_shifted {z : ℝ} (hz : 0 < z) {p q : MovingLetter}
    (hpq : p ≠ q) :
    movingFace (firstScaled z) (firstVelocity z) p q + z⁻¹ =
      (firstInnerOrder zero p q : ℝ) / z + (firstInnerOrder negOne p q : ℝ) / (z + 1) := by
  apply scaled_log_derivative hz ((firstScaled_hasDerivAt hz p).sub (firstScaled_hasDerivAt hz q))
    (sub_ne_zero.mpr ((firstScaled_injective hz).ne hpq)) (hasDerivAt_log_firstInner p q hz)
  filter_upwards [Ioi_mem_nhds hz] with s hs
  change firstCoordinate p s - firstCoordinate q s = s * (firstScaled s p - firstScaled s q)
  unfold firstScaled
  field_simp [(show 0 < s from hs).ne']

private theorem squaredInner_shifted {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {p q : MovingLetter}
    (hpq : p ≠ q) :
    movingFace (squaredScaled z) (squaredVelocity z) p q + z⁻¹ =
      (innerOrder zero p q : ℝ) / z + (innerOrder one p q : ℝ) / (z - 1) +
        (innerOrder negOne p q : ℝ) / (z + 1) := by
  apply scaled_log_derivative hz.1
    ((squaredScaled_hasDerivAt hz.1 p).sub (squaredScaled_hasDerivAt hz.1 q))
    (sub_ne_zero.mpr ((squaredScaled_injective hz).ne hpq))
    (hasDerivAt_log_squaredInner p q hz.1 hz.2)
  filter_upwards [Ioi_mem_nhds hz.1] with s hs
  change squaredCoordinate p s - squaredCoordinate q s = s * (squaredScaled s p - squaredScaled s q)
  unfold squaredScaled
  field_simp [(show 0 < s from hs).ne']

private theorem firstOuter_shifted {z : ℝ} (hz : 0 < z) {p : MovingLetter} (hp : p ≠ D) :
    movingSlotPrimitive (firstScaled z) (firstVelocity z) p 1 + z⁻¹ =
      (firstOuterOrder zero p : ℝ) / z + (firstOuterOrder negOne p : ℝ) / (z + 1) := by
  have he : movingSlotPrimitive (firstScaled z) (firstVelocity z) p 1 =
      movingFace (firstScaled z) (firstVelocity z) D p := by
    have hD : firstScaled z D = 1 := congrFun (firstScaled_formula hz) D
    change -firstVelocity z p * (1 - firstScaled z p)⁻¹ = _
    simp [movingFace, firstVelocity, hD, div_eq_mul_inv]
  rw [he, firstInner_shifted hz hp.symm]
  cases p <;> rfl

private theorem firstRight_shifted {z : ℝ} (hz : 0 < z) {p : MovingLetter} (hp : p ≠ X) :
    movingSlotPrimitive (firstScaled z) (firstVelocity z) p 0 + z⁻¹ =
      (firstInnerOrder zero p X : ℝ) / z + (firstInnerOrder negOne p X : ℝ) / (z + 1) := by
  have he : movingSlotPrimitive (firstScaled z) (firstVelocity z) p 0 =
      movingFace (firstScaled z) (firstVelocity z) X p := by
    have hX : firstScaled z X = 0 := congrFun (firstScaled_formula hz) X
    change -firstVelocity z p * (0 - firstScaled z p)⁻¹ = _
    simp [movingFace, firstVelocity, hX, div_eq_mul_inv]
  rw [he, firstInner_shifted hz hp.symm]
  cases p <;> rfl

private theorem squaredOuter_shifted {z : ℝ} (hz : 0 < z) (p : MovingLetter) :
    movingSlotPrimitive (squaredScaled z) (squaredVelocity z) p 1 + z⁻¹ =
      (outerOrder zero p : ℝ) / z + (outerOrder negOne p : ℝ) / (z + 1) := by
  have hn : 1 - squaredScaled z p ≠ 0 := by
    rw [squaredScaled_formula hz]
    have hi := inv_pos.mpr hz
    cases p <;> dsimp <;> linarith
  change -squaredVelocity z p * (1 - squaredScaled z p)⁻¹ + z⁻¹ = _
  rw [← div_eq_mul_inv, ← zero_sub (squaredVelocity z p)]
  apply scaled_log_derivative hz ((hasDerivAt_const z (1 : ℝ)).sub (squaredScaled_hasDerivAt hz p)) hn
    (hasDerivAt_log_squaredOuter p hz)
  filter_upwards [Ioi_mem_nhds hz] with s hs
  change s - squaredCoordinate p s = s * (1 - squaredScaled s p)
  unfold squaredScaled
  field_simp [(show 0 < s from hs).ne']

private theorem squaredRight_shifted {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    {p : MovingLetter} (hp : p ≠ X) :
    movingSlotPrimitive (squaredScaled z) (squaredVelocity z) p 0 + z⁻¹ =
      (innerOrder zero p X : ℝ) / z + (innerOrder one p X : ℝ) / (z - 1) +
        (innerOrder negOne p X : ℝ) / (z + 1) := by
  have he : movingSlotPrimitive (squaredScaled z) (squaredVelocity z) p 0 =
      movingFace (squaredScaled z) (squaredVelocity z) X p := by
    have hX : squaredScaled z X = 0 := congrFun (squaredScaled_formula hz.1) X
    change -squaredVelocity z p * (0 - squaredScaled z p)⁻¹ = _
    simp [movingFace, squaredVelocity, hX, div_eq_mul_inv]
  rw [he, squaredInner_shifted hz hp.symm]
  cases p <;> rfl

private theorem realFaceValue_orders (labels : List DeletionPoint) (K : DeletionPoint → ℝ)
    (L R : DeletionPoint → MovingLetter → ℤ)
    (E : DeletionPoint → MovingLetter → MovingLetter → ℤ)
    (F : MovingWord → ℝ) (w : MovingWord) :
    realFaceValue (fun p => (labels.map fun c => K c * L c p).sum)
      (fun p => (labels.map fun c => K c * R c p).sum)
      (fun p q => (labels.map fun c => K c * E c p q).sum) F w =
    (labels.map fun c => K c * ((signedEdgePositions (E c) (R c) (L c) w).map
      fun (m, v) => (m : ℝ) * F v).sum).sum := by
  have hi (v : MovingWord) (G : MovingWord → ℝ) :
      signedInternalValue (fun p q => (labels.map fun c => K c * E c p q).sum) G v =
        (labels.map fun c => K c * signedInternalValue (E c) G v).sum := by
    induction v generalizing G with
    | nil => simp [signedInternalValue]
    | cons p v ih =>
      cases v with
      | nil => simp [signedInternalValue]
      | cons q v =>
        simp only [signedInternalValue, smul_eq_mul, zsmul_eq_mul]
        rw [ih]
        clear ih
        induction labels with
        | nil => simp
        | cons c labels ih' =>
          simp only [List.map_cons, List.sum_cons]
          linear_combination ih'
  simp only [← zsmul_eq_mul, signedEdgePositions_eval_faces]
  unfold realFaceValue
  rw [hi]
  clear hi
  cases w with
  | nil => simp [signedInternalValue]
  | cons p v =>
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp
      (show (p :: v).getLast? ≠ none by simp)
    simp only [hq, zsmul_eq_mul]
    induction labels with
    | nil => simp
    | cons c labels ih =>
      simp only [List.map_cons, List.sum_cons] at *
      linear_combination ih

private theorem scaled_slot_gap {pole velocity : MovingLetter → ℝ} {p : MovingLetter}
    {δ C a b : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : velocity p = 0 ∨ (pole p ≤ -δ ∧ |velocity p| ≤ C)) :
    |movingSlotPrimitive pole velocity p a - movingSlotPrimitive pole velocity p b| ≤
      (C * (δ ^ 2)⁻¹) * |a - b| := by
  rcases hp with hz | ⟨hp, hv⟩
  · have hn : 0 ≤ (C * (δ ^ 2)⁻¹) * |a - b| := by positivity
    simpa [movingSlotPrimitive, hz] using hn
  · have ha' : δ ≤ a - pole p := by linarith
    have hb' : δ ≤ b - pole p := by linarith
    have haz : 0 < a - pole p := hδ.trans_le ha'
    have hbz : 0 < b - pole p := hδ.trans_le hb'
    change |-velocity p * (a - pole p)⁻¹ - -velocity p * (b - pole p)⁻¹| ≤ _
    have he : -velocity p * (a - pole p)⁻¹ - -velocity p * (b - pole p)⁻¹ =
        velocity p * (a - b) * ((a - pole p) * (b - pole p))⁻¹ := by
      field_simp [haz.ne', hbz.ne']
      ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg haz.le hbz.le))]
    obtain hle := inv_anti₀ (sq_pos_of_pos hδ)
      (show δ ^ 2 ≤ (a - pole p) * (b - pole p) by
        simpa [pow_two] using (mul_le_mul ha' hb' hδ.le haz.le))
    calc
      _ = (|velocity p| * ((a - pole p) * (b - pole p))⁻¹) * |a - b| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hv hle (by positivity) hC) (abs_nonneg _)

private theorem firstScaled_velocity_bound {δ z : ℝ} (hδ : 0 < δ) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hzδ : δ ≤ z) (p : MovingLetter) :
    firstVelocity z p = 0 ∨ (firstScaled z p ≤ -δ ∧ |firstVelocity z p| ≤ (δ ^ 2)⁻¹ + 1) := by
  cases p
  · exact Or.inl rfl
  · right
    rw [firstScaled_formula hz.1]
    constructor
    · have h := (one_le_inv₀ hz.1).mpr hz.2.le
      linarith [hz.2]
    · simp only [firstVelocity, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg z))]
      exact (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hzδ 2)).trans (by linarith)
  · exact Or.inl rfl

private theorem squaredScaled_velocity_bound {δ z : ℝ} (hδ : 0 < δ) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hzδ : δ ≤ z) (p : MovingLetter) :
    squaredVelocity z p = 0 ∨ (squaredScaled z p ≤ -δ ∧ |squaredVelocity z p| ≤ (δ ^ 2)⁻¹ + 1) := by
  cases p
  · exact Or.inl rfl
  · have he : firstScaled z A = squaredScaled z A := by
      rw [firstScaled_formula hz.1, squaredScaled_formula hz.1]
    simpa only [he, firstVelocity, squaredVelocity] using firstScaled_velocity_bound hδ hz hzδ A
  · right
    rw [squaredScaled_formula hz.1]
    refine ⟨neg_le_neg hzδ, ?_⟩
    simp [squaredVelocity, inv_nonneg.mpr (sq_nonneg δ)]

private theorem tendstoUniformlyOn_slot_error
    (pole velocity : ℝ → MovingLetter → ℝ) (C : MovingWord → ℝ → ℝ → ℝ)
    (v : MovingWord) (p : MovingLetter) {δ : ℝ} (hδ : 0 < δ) (upper : Bool)
    (hvel : ∀ z ∈ Ioo δ (1 - δ), velocity z p = 0 ∨
      (pole z p ≤ -δ ∧ |velocity z p| ≤ (δ ^ 2)⁻¹ + 1))
    (hC : ∀ z ∈ Ioo δ (1 - δ), ∀ h ∈ Ioo (0 : ℝ) (1 / 2),
      |C v z h| ≤ (δ⁻¹ * (2 * |Real.log h|)) ^ v.length) :
    TendstoUniformlyOn
      (fun h z => (movingSlotPrimitive (pole z) (velocity z) p (if upper then 1 - h else h) -
        movingSlotPrimitive (pole z) (velocity z) p (if upper then 1 else 0)) * C v z h)
      (fun _ => 0) (𝓝[>] 0) (Ioo δ (1 - δ)) := by
  let B : ℝ := ((δ ^ 2)⁻¹ + 1) * (δ ^ 2)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht := (tendsto_mul_abs_log_pow v.length).const_mul (B * (δ⁻¹ * 2) ^ v.length)
  rw [mul_zero] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall := (tendsto_order.mp ht).2 ε hε
  filter_upwards [hsmall, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hs hh z hz
  have hh' : 0 ≤ h := hh.1.le
  have hs' : 0 ≤ 1 - h := by linarith [hh.2]
  have hgap : |movingSlotPrimitive (pole z) (velocity z) p (if upper then 1 - h else h) -
      movingSlotPrimitive (pole z) (velocity z) p (if upper then 1 else 0)| ≤ B * h := by
    have hg := scaled_slot_gap hδ (show 0 ≤ (δ ^ 2)⁻¹ + 1 by positivity)
      (p := p) (a := if upper then 1 - h else h) (b := if upper then 1 else 0)
      (by cases upper <;> assumption) (by cases upper <;> norm_num) (hvel z hz)
    have hdist : |(if upper then 1 - h else h) - (if upper then 1 else 0)| = h := by
      cases upper <;> simp [abs_of_nonneg hh']
    rw [hdist] at hg
    exact hg
  rw [Real.dist_eq, zero_sub, abs_neg, abs_mul]
  have hb := mul_le_mul hgap (hC z hz h hh) (abs_nonneg _) (mul_nonneg hB hh')
  refine hb.trans_lt ?_
  convert hs using 1
  rw [← mul_assoc, mul_pow]
  ring

private theorem scaled_domain {δ z : ℝ} (hδ : 0 < δ) (hz : z ∈ Ioo δ (1 - δ)) :
    z ∈ Ioo (0 : ℝ) 1 :=
  ⟨hδ.trans hz.1, hz.2.trans (sub_lt_self _ hδ)⟩

private theorem fixedKernel_bound {δ z : ℝ} (hδ : 0 < δ) (hz : z ∈ Ioo δ (1 - δ))
    (c : DeletionPoint) : |(z - fixedPole c)⁻¹| ≤ δ⁻¹ := by
  rw [abs_inv]
  refine inv_anti₀ hδ ?_
  cases c
  · simpa [fixedPole, abs_of_nonneg (hδ.trans hz.1).le] using hz.1.le
  · have h : z - 1 ≤ 0 := sub_nonpos.mpr (scaled_domain hδ hz).2.le
    simp only [fixedPole, abs_of_nonpos h]
    linarith [hz.2]
  · have h : 0 ≤ z - -1 := by linarith [hz.1]
    simp only [fixedPole, abs_of_nonneg h]
    linarith [hz.1]

private theorem uniform_mul_bounded {f : ℝ → ℝ → ℝ} {g k : ℝ → ℝ} {s : Set ℝ}
    (hu : TendstoUniformlyOn f g (𝓝[>] 0) s) {B : ℝ} (hB : 0 < B)
    (hk : ∀ z ∈ s, |k z| ≤ B) :
    TendstoUniformlyOn (fun h z => k z * f h z) (fun z => k z * g z) (𝓝[>] 0) s := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu (ε / B) (div_pos hε hB)] with h hh z hz
  simp only [Real.dist_eq] at hh ⊢
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ B * |g z - f h z| := mul_le_mul_of_nonneg_right (hk z hz) (abs_nonneg _)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left (hh z hz) hB
    _ = ε := by field_simp [hB.ne']

private theorem uniform_list_sum {α : Type*} (q : List α) {f : α → ℝ → ℝ → ℝ}
    {g : α → ℝ → ℝ} {s : Set ℝ}
    (ht : ∀ a ∈ q, TendstoUniformlyOn (f a) (g a) (𝓝[>] 0) s) :
    TendstoUniformlyOn (fun h z => (q.map fun a => f a h z).sum)
      (fun z => (q.map fun a => g a z).sum) (𝓝[>] 0) s := by
  induction q with
  | nil => exact tendsto_const_nhds.tendstoUniformlyOn_const s
  | cons a q ih =>
    exact (ht a List.mem_cons_self).add (ih fun b hb => ht b (List.mem_cons_of_mem _ hb))

private def exteriorError (pole velocity : ℝ → MovingLetter → ℝ)
    (C : MovingWord → ℝ → ℝ → ℝ) (w : MovingWord) (h z : ℝ) : ℝ :=
  (match w with
  | [] => 0
  | p :: v => (movingSlotPrimitive (pole z) (velocity z) p (1 - h) -
      movingSlotPrimitive (pole z) (velocity z) p 1) * C v z h) -
  (match w.getLast? with
  | none => 0
  | some p => (movingSlotPrimitive (pole z) (velocity z) p h -
      movingSlotPrimitive (pole z) (velocity z) p 0) * C w.dropLast z h)

private theorem uniform_exteriorError (pole velocity : ℝ → MovingLetter → ℝ)
    (C : MovingWord → ℝ → ℝ → ℝ) (w : MovingWord) {δ : ℝ} (hδ : 0 < δ)
    (hvel : ∀ z ∈ Ioo δ (1 - δ), ∀ p, velocity z p = 0 ∨
      (pole z p ≤ -δ ∧ |velocity z p| ≤ (δ ^ 2)⁻¹ + 1))
    (hC : ∀ v, ∀ z ∈ Ioo δ (1 - δ), ∀ h ∈ Ioo (0 : ℝ) (1 / 2),
      |C v z h| ≤ (δ⁻¹ * (2 * |Real.log h|)) ^ v.length) :
    TendstoUniformlyOn (exteriorError pole velocity C w) (fun _ => 0) (𝓝[>] 0)
      (Ioo δ (1 - δ)) := by
  cases w with
  | nil =>
    have he : exteriorError pole velocity C [] = fun _ _ => 0 := by
      funext h z
      simp [exteriorError]
    rw [he]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _
  | cons a w =>
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
      (show (a :: w).getLast? ≠ none by simp)
    convert
      (tendstoUniformlyOn_slot_error pole velocity C w a hδ true
        (fun z hz => hvel z hz a) (hC w)).sub
        (tendstoUniformlyOn_slot_error pole velocity C (a :: w).dropLast b hδ false
          (fun z hz => hvel z hz b) (hC _)) using 1
    · funext h z
      simp [exteriorError, hb, Pi.sub_apply]
    · funext z
      simp [Pi.sub_apply]

private def deletionValue {P : MovingWord → Prop} (labels : List DeletionPoint)
    (delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u}))
    (F : MovingWord → ℝ → ℝ) (u : {v // P v}) (z : ℝ) : ℝ :=
  (labels.map fun c => (z - fixedPole c)⁻¹ *
    ((delete c u).map fun (m, v) => (m : ℝ) * F v.val z).sum).sum

private theorem uniform_deletionValue {P : MovingWord → Prop} (labels : List DeletionPoint)
    (delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u}))
    (C : MovingWord → ℝ → ℝ → ℝ) (F : MovingWord → ℝ → ℝ)
    (u : {v // P v}) {δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ v, P v → TendstoUniformlyOn (fun h z => C v z h) (F v)
      (𝓝[>] 0) (Ioo δ (1 - δ))) :
    TendstoUniformlyOn (fun h => deletionValue labels delete (fun v z => C v z h) u)
      (deletionValue labels delete F u) (𝓝[>] 0) (Ioo δ (1 - δ)) := by
  unfold deletionValue
  apply uniform_list_sum
  intro c _
  apply uniform_mul_bounded _ (inv_pos.mpr hδ) (fun z hz => fixedKernel_bound hδ hz c)
  apply uniform_list_sum
  rintro ⟨m, v⟩ _
  refine uniform_mul_bounded (hC v.val v.property) (B := |(m : ℝ)| + 1) ?_ (fun _ _ => ?_)
  · linarith [abs_nonneg (m : ℝ)]
  · linarith

private theorem movingEquation_of_cutoff {P : MovingWord → Prop} (labels : List DeletionPoint)
    (delete : DeletionPoint → {u // P u} → List (ℤ × {u // P u}))
    (L R : DeletionPoint → MovingLetter → ℤ)
    (E : DeletionPoint → MovingLetter → MovingLetter → ℤ)
    (pole velocity : ℝ → MovingLetter → ℝ) (F : MovingWord → ℝ → ℝ)
    (C : MovingWord → ℝ → ℝ → ℝ)
    (hcut : ∀ w z h, C w z h = cutoffIntegral h (w.map (pole z)) (1 - h))
    (hpos : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p, pole z p ≤ 0 ∨ 1 ≤ pole z p)
    (hinj : ∀ z ∈ Ioo (0 : ℝ) 1, Function.Injective (pole z))
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p, HasDerivAt (fun s => pole s p) (velocity z p) z)
    (hleft : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ w, P w → ∀ p, w.head? = some p →
      movingSlotPrimitive (pole z) (velocity z) p 1 + z⁻¹ =
        (labels.map fun c => (z - fixedPole c)⁻¹ * L c p).sum)
    (hright : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ w, P w → ∀ p, w.getLast? = some p →
      movingSlotPrimitive (pole z) (velocity z) p 0 + z⁻¹ =
        (labels.map fun c => (z - fixedPole c)⁻¹ * R c p).sum)
    (hinner : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p q, p ≠ q →
      movingFace (pole z) (velocity z) p q + z⁻¹ =
        (labels.map fun c => (z - fixedPole c)⁻¹ * E c p q).sum)
    (hsigned : ∀ c u (G : MovingWord → ℝ),
      ((delete c u).map fun (m, v) => (m : ℝ) * G v.val).sum =
        ((signedEdgePositions (E c) (R c) (L c) u.val).map fun (m, v) => (m : ℝ) * G v).sum)
    (hvel : ∀ δ > 0, ∀ z ∈ Ioo δ (1 - δ), ∀ p, velocity z p = 0 ∨
      (pole z p ≤ -δ ∧ |velocity z p| ≤ (δ ^ 2)⁻¹ + 1))
    (hlog : ∀ δ > 0, ∀ v, ∀ z ∈ Ioo δ (1 - δ), ∀ h ∈ Ioo (0 : ℝ) (1 / 2),
      |C v z h| ≤ (δ⁻¹ * (2 * |Real.log h|)) ^ v.length)
    (hconv : ∀ δ > 0, ∀ v, P v → TendstoUniformlyOn (fun h z => C v z h) (F v)
      (𝓝[>] 0) (Ioo δ (1 - δ))) :
    MovingDifferentialEquation P labels delete F := by
  intro u z₀ hz₀
  let δ := min (z₀ / 2) ((1 - z₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2])
  have hz₀' : z₀ ∈ Ioo δ (1 - δ) := by
    exact ⟨(min_le_left _ _).trans_lt (by linarith [hz₀.1]),
      by linarith [min_le_right (z₀ / 2) ((1 - z₀) / 2), hz₀.2]⟩
  let Q (h z : ℝ) := deletionValue labels delete (fun v z => C v z h) u z
  let err := exteriorError pole velocity C u.val
  change HasDerivAt (F u.val) (deletionValue labels delete F u z₀) z₀
  apply hasDerivAt_of_tendstoUniformlyOn (l := 𝓝[>] (0 : ℝ)) (f := fun h z => C u.val z h)
    (f' := fun h z => Q h z + err h z) isOpen_Ioo _ _ _ hz₀'
  · have hq := uniform_deletionValue labels delete C F u hδ (hconv δ hδ)
    have he := uniform_exteriorError pole velocity C u.val hδ (hvel δ hδ) (hlog δ hδ)
    convert hq.add he using 1
    funext z
    simp [Pi.add_apply]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh z hz
    have hz' := scaled_domain hδ hz
    have hp : ∀ᶠ s in 𝓝 z, ∀ p ∈ u.val, ∀ t ∈ Icc h (1 - h), t ≠ pole s p := by
      filter_upwards [isOpen_Ioo.mem_nhds hz'] with s hs p _ t ht he
      rcases hpos s hs p with h₁ | h₁ <;> linarith [hh.1, ht.1, ht.2]
    have hb : h ≤ 1 - h := by linarith [hh.2]
    have hdiff := hasDerivAt_cutoffIntegral_faces hb pole (velocity z) u.val
      (hinj z hz') (fun p _ => hd z hz' p) hp
    simp_rw [← hcut] at hdiff
    let B p t := movingSlotPrimitive (pole z) (velocity z) p t
    let G v := C v z h
    have hdiff' : HasDerivAt (fun s => C u.val s h)
        (realFaceValue (fun p => B p (1 - h)) (fun p => B p h)
          (movingFace (pole z) (velocity z)) G u.val) z := by
      exact hdiff
    have hfaces :
        realFaceValue (fun p => B p 1) (fun p => B p 0)
          (movingFace (pole z) (velocity z)) G u.val = Q h z := by
      rw [← realFaceValue_add_const z⁻¹]
      rw [realFaceValue_congr G u.val (hleft z hz' u.val u.property)
        (hright z hz' u.val u.property) (hinner z hz')]
      rw [realFaceValue_orders]
      dsimp [Q, deletionValue, G]
      congr 1
      apply List.map_congr_left
      intro c _
      exact congrArg ((z - fixedPole c)⁻¹ * ·) (hsigned c u G).symm
    have heq : realFaceValue (fun p => B p (1 - h)) (fun p => B p h)
          (movingFace (pole z) (velocity z)) G u.val =
        realFaceValue (fun p => B p 1) (fun p => B p 0)
          (movingFace (pole z) (velocity z)) G u.val + err h z := by
      dsimp [realFaceValue, err, exteriorError, B, G]
      cases u.val with
      | nil => simp
      | cons a v => cases (a :: v).getLast? <;> ring
    rw [heq, hfaces] at hdiff'
    exact hdiff'
  · intro z hz
    exact (hconv δ hδ u.val u.property).tendsto_at hz

/-- The deletion differential equation for the alphabet with moving upper endpoint. -/
theorem firstMovingDifferentialEquation :
    MovingDifferentialEquation firstMovingAdmissible [zero, negOne]
      signedFirstDeletions firstMovingValue := by
  refine movingEquation_of_cutoff [zero, negOne] signedFirstDeletions
    (fun c p => firstOuterOrder c p) (fun c p => firstInnerOrder c p X)
    (fun c p q => firstInnerOrder c p q) firstScaled firstVelocity firstMovingValue firstMovingCutoff
    (fun _ _ _ => rfl) (fun _ hz => firstScaled_outside hz.1) (fun _ hz => firstScaled_injective hz.1)
    (fun _ hz => firstScaled_hasDerivAt hz.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz w hw p hp
    have hp' : p ≠ D := fun he => hw.1 (he ▸ hp)
    simpa [fixedPole, div_eq_mul_inv, mul_comm] using firstOuter_shifted hz.1 hp'
  · intro z hz w hw p hp
    have hp' : p ≠ X := fun he => hw.2 (he ▸ hp)
    simpa [fixedPole, div_eq_mul_inv, mul_comm] using firstRight_shifted hz.1 hp'
  · intro z hz p q hpq
    simpa [fixedPole, div_eq_mul_inv, mul_comm] using firstInner_shifted hz.1 hpq
  · intro c u G
    simpa only [signedFirstDeletions, signedFirstPositions, zsmul_eq_mul] using
      restrictPositions_sum firstMovingAdmissible (signedFirstPositions c u.val)
        (fun _ ht hm => signedFirstPositions_admissible u.property ht hm)
        (fun v => G v.val) G (fun _ => rfl)
  · intro δ hδ z hz
    exact firstScaled_velocity_bound hδ (scaled_domain hδ hz) hz.1.le
  · intro δ hδ v z hz h hh
    exact firstMovingCutoff_log_bound v hδ (scaled_domain hδ hz) hz.1.le hh
  · intro δ hδ w hw
    exact (tendstoUniformlyOn_firstMovingCutoffs w hw hδ).mono
      (fun z hz => ⟨scaled_domain hδ hz, hz.1.le⟩)

/-- The deletion differential equation for the alphabet with negative squared pole. -/
theorem squaredMovingDifferentialEquation :
    MovingDifferentialEquation squaredMovingAdmissible [zero, one, negOne]
      signedSquaredDeletions squaredMovingValue := by
  refine movingEquation_of_cutoff [zero, one, negOne] signedSquaredDeletions
    (fun c p => outerOrder c p) (fun c p => innerOrder c p X)
    (fun c p q => innerOrder c p q) squaredScaled squaredVelocity squaredMovingValue squaredMovingCutoff
    (fun _ _ _ => rfl) (fun _ hz => squaredScaled_outside hz.1) (fun _ hz => squaredScaled_injective hz)
    (fun _ hz => squaredScaled_hasDerivAt hz.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz w hw p hp
    have h : outerOrder one p = 0 := by cases p <;> rfl
    simpa [fixedPole, div_eq_mul_inv, mul_comm, h] using squaredOuter_shifted hz.1 p
  · intro z hz w hw p hp
    have hp' : p ≠ X := fun he => hw (he ▸ hp)
    simpa [fixedPole, div_eq_mul_inv, mul_comm, add_assoc] using squaredRight_shifted hz hp'
  · intro z hz p q hpq
    simpa [fixedPole, div_eq_mul_inv, mul_comm, add_assoc] using squaredInner_shifted hz hpq
  · intro c u G
    simpa only [signedSquaredDeletions, signedSquaredPositions, zsmul_eq_mul] using
      restrictPositions_sum squaredMovingAdmissible (signedSquaredPositions c u.val)
        (fun _ ht hm => signedSquaredPositions_admissible u.property ht hm)
        (fun v => G v.val) G (fun _ => rfl)
  · intro δ hδ z hz
    exact squaredScaled_velocity_bound hδ (scaled_domain hδ hz) hz.1.le
  · intro δ hδ v z hz h hh
    exact squaredMovingCutoff_log_bound v hδ (scaled_domain hδ hz) hz.1.le hh
  · intro δ hδ w hw
    exact (tendstoUniformlyOn_squaredMovingCutoffs w hw hδ).mono
      (fun z hz => ⟨scaled_domain hδ hz, hz.1.le⟩)

/-- In every positive weight the three Fibonacci families each span the
numerical Euler module over the rationals with odd denominator. -/
theorem numericalSpanningAt {w : ℕ} (hw : 0 < w) : NumericalSpanningAt w :=
  numericalSpanningAt_of_moving_differentials hw firstMovingDifferentialEquation
    squaredMovingDifferentialEquation

end

end EulerFibonacci
