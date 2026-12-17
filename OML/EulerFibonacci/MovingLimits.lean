import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OML.EulerFibonacci.CutoffUniform
import OML.EulerFibonacci.FixedReduction

/-! # Cutoff convergence for both moving alphabets -/

namespace EulerFibonacci

noncomputable section

open Set Filter Topology MovingLetter MeasureTheory intervalIntegral

def firstScaled (z : ℝ) (p : MovingLetter) : ℝ := firstCoordinate p z / z

def squaredScaled (z : ℝ) (p : MovingLetter) : ℝ := squaredCoordinate p z / z

private def firstAtOne (p : MovingLetter) : ℝ := fixedPole (firstFixedLetter p)

private def squaredAtOne (p : MovingLetter) : ℝ :=
  match p with
  | X => 0
  | A | D => -1

private def squaredFixedLetter : MovingLetter → DeletionPoint
  | X => .zero
  | A | D => .negOne

theorem firstScaled_formula {z : ℝ} (hz : 0 < z) :
    firstScaled z = fun p => match p with | X => 0 | A => -z⁻¹ | D => 1 := by
  funext p
  cases p <;> simp [firstScaled, firstCoordinate, hz.ne', div_eq_mul_inv]

theorem squaredScaled_formula {z : ℝ} (hz : 0 < z) :
    squaredScaled z = fun p => match p with | X => 0 | A => -z⁻¹ | D => -z := by
  funext p
  cases p
  · simp [squaredScaled, squaredCoordinate]
  · simp [squaredScaled, squaredCoordinate, div_eq_mul_inv]
  · simp only [squaredScaled, squaredCoordinate]
    field_simp [hz.ne']

private theorem firstAtOne_outside (p : MovingLetter) : firstAtOne p ≤ 0 ∨ 1 ≤ firstAtOne p := by
  cases p <;> norm_num [firstAtOne, firstFixedLetter, fixedPole]

private theorem squaredAtOne_outside (p : MovingLetter) : squaredAtOne p ≤ 0 ∨ 1 ≤ squaredAtOne p := by
  cases p <;> norm_num [squaredAtOne]

theorem firstScaled_outside {z : ℝ} (hz : 0 < z) (p : MovingLetter) :
    firstScaled z p ≤ 0 ∨ 1 ≤ firstScaled z p := by
  rw [firstScaled_formula hz]
  cases p <;> simp [hz.le]

theorem squaredScaled_outside {z : ℝ} (hz : 0 < z) (p : MovingLetter) :
    squaredScaled z p ≤ 0 ∨ 1 ≤ squaredScaled z p := by
  rw [squaredScaled_formula hz]
  cases p <;> simp [hz.le]

private theorem weighted_inverse_bounds {z a b : ℝ} (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (h₁ : z * a ≤ b) (h₂ : z * b ≤ a) : b⁻¹ ≤ z⁻¹ * a⁻¹ ∧ a⁻¹ ≤ z⁻¹ * b⁻¹ := by
  rw [← mul_inv, ← mul_inv]
  exact ⟨inv_anti₀ (mul_pos hz ha) h₁, inv_anti₀ (mul_pos hz hb) h₂⟩

private theorem fixed_negative_kernel_bounds {t z : ℝ} (ht : 0 < t)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    |(t - -z⁻¹)⁻¹| ≤ z⁻¹ * |(t - (-1))⁻¹| ∧
      |(t - (-1))⁻¹| ≤ z⁻¹ * |(t - -z⁻¹)⁻¹| := by
  have ha : 0 < t + 1 := by positivity
  have hb : 0 < t + z⁻¹ := add_pos ht (inv_pos.mpr hz.1)
  simp only [sub_neg_eq_add, abs_of_nonneg (inv_nonneg.mpr ha.le), abs_of_nonneg (inv_nonneg.mpr hb.le)]
  apply weighted_inverse_bounds hz.1 ha hb
  · have hi : 1 ≤ z⁻¹ := (one_le_inv₀ hz.1).mpr hz.2.le
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hz.2.le)]
  · rw [mul_add, mul_inv_cancel₀ hz.1.ne']
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hz.2.le)]

private theorem moving_negative_kernel_bounds {t z : ℝ} (ht : 0 < t)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    |(t - -z)⁻¹| ≤ z⁻¹ * |(t - (-1))⁻¹| ∧
      |(t - (-1))⁻¹| ≤ z⁻¹ * |(t - -z)⁻¹| := by
  have ha : 0 < t + 1 := by positivity
  have hb : 0 < t + z := add_pos ht hz.1
  simp only [sub_neg_eq_add, abs_of_nonneg (inv_nonneg.mpr ha.le), abs_of_nonneg (inv_nonneg.mpr hb.le)]
  apply weighted_inverse_bounds hz.1 ha hb
  · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hz.2.le)]
  · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hz.2.le), mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)]

private theorem kernel_le_rescale {z x : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    |x| ≤ z⁻¹ * |x| := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ((one_le_inv₀ hz.1).mpr hz.2.le) (abs_nonneg x)

private theorem firstScaled_kernel_bounds {z t : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : MovingLetter) :
    |(t - firstScaled z p)⁻¹| ≤ z⁻¹ * |(t - firstAtOne p)⁻¹| ∧
      |(t - firstAtOne p)⁻¹| ≤ z⁻¹ * |(t - firstScaled z p)⁻¹| := by
  rw [firstScaled_formula hz.1]
  cases p
  · exact ⟨kernel_le_rescale hz, kernel_le_rescale hz⟩
  · exact fixed_negative_kernel_bounds ht.1 hz
  · exact ⟨kernel_le_rescale hz, kernel_le_rescale hz⟩

private theorem squaredScaled_kernel_bounds {z t : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : MovingLetter) :
    |(t - squaredScaled z p)⁻¹| ≤ z⁻¹ * |(t - squaredAtOne p)⁻¹| ∧
      |(t - squaredAtOne p)⁻¹| ≤ z⁻¹ * |(t - squaredScaled z p)⁻¹| := by
  rw [squaredScaled_formula hz.1]
  cases p
  · exact ⟨kernel_le_rescale hz, kernel_le_rescale hz⟩
  · exact fixed_negative_kernel_bounds ht.1 hz
  · exact moving_negative_kernel_bounds ht.1 hz

private theorem firstFixedCutoff_tendsto (w : MovingWord) (hw : firstMovingAdmissible w) :
    Tendsto (fun h => cutoffIntegral h (w.map firstAtOne) (1 - h))
      (𝓝[>] 0) (𝓝 (fixedValue (w.map firstFixedLetter))) := by
  have hlast : (w.map firstFixedLetter).getLast? ≠ some .zero := by
    rw [List.getLast?_map]
    intro he
    obtain ⟨a, ha, he'⟩ := Option.mem_map.mp (show .zero ∈ w.getLast?.map firstFixedLetter from he)
    cases a <;> simp [firstFixedLetter] at he'
    exact hw.2 ha
  have hhead : (w.map firstFixedLetter).head? ≠ some .one := by
    rw [List.head?_map]
    intro he
    obtain ⟨a, ha, he'⟩ := Option.mem_map.mp (show .one ∈ w.head?.map firstFixedLetter from he)
    cases a <;> simp [firstFixedLetter] at he'
    exact hw.1 ha
  simpa only [List.map_map, show fixedPole ∘ firstFixedLetter = firstAtOne from rfl, id_eq] using
    tendsto_cutoffIntegral_fixedWord tendsto_id tendsto_id _ hlast hhead

private theorem squaredFixedCutoff_tendsto (w : MovingWord) (hw : squaredMovingAdmissible w) :
    Tendsto (fun h => cutoffIntegral h (w.map squaredAtOne) (1 - h))
      (𝓝[>] 0) (𝓝 (fixedValue (w.map squaredFixedLetter))) := by
  have hlast : (w.map squaredFixedLetter).getLast? ≠ some .zero := by
    rw [List.getLast?_map]
    intro he
    obtain ⟨a, ha, he'⟩ := Option.mem_map.mp (show .zero ∈ w.getLast?.map squaredFixedLetter from he)
    cases a <;> simp [squaredFixedLetter] at he'
    exact hw ha
  have hhead : (w.map squaredFixedLetter).head? ≠ some .one := by
    rw [List.head?_map]
    intro he
    obtain ⟨a, _, he'⟩ := Option.mem_map.mp (show .one ∈ w.head?.map squaredFixedLetter from he)
    cases a <;> simp [squaredFixedLetter] at he'
  have he : fixedPole ∘ squaredFixedLetter = squaredAtOne := by
    funext a
    cases a <;> rfl
  simpa only [List.map_map, he, id_eq] using
    tendsto_cutoffIntegral_fixedWord tendsto_id tendsto_id _ hlast hhead

theorem tendsto_firstMovingCutoff (w : MovingWord) (hw : firstMovingAdmissible w)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (firstMovingCutoff w z) (𝓝[>] 0) (𝓝 (firstMovingValue w z)) := by
  obtain ⟨x, hx⟩ := exists_tendsto_symmetricCutoff_of_domination (firstScaled z) firstAtOne w
    (fun _ => z⁻¹) (firstFixedCutoff_tendsto w hw)
    (fun p _ => firstScaled_outside hz.1 p) (fun p _ => firstAtOne_outside p)
    (fun _ _ => inv_nonneg.mpr hz.1.le) (fun p _ t ht => (firstScaled_kernel_bounds hz ht p).1)
  change Tendsto (firstMovingCutoff w z) _ _ at hx
  rw [firstMovingValue, hx.limUnder_eq]
  exact hx

theorem tendsto_squaredMovingCutoff (w : MovingWord) (hw : squaredMovingAdmissible w)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (squaredMovingCutoff w z) (𝓝[>] 0) (𝓝 (squaredMovingValue w z)) := by
  obtain ⟨x, hx⟩ := exists_tendsto_symmetricCutoff_of_domination (squaredScaled z) squaredAtOne w
    (fun _ => z⁻¹) (squaredFixedCutoff_tendsto w hw)
    (fun p _ => squaredScaled_outside hz.1 p) (fun p _ => squaredAtOne_outside p)
    (fun _ _ => inv_nonneg.mpr hz.1.le) (fun p _ t ht => (squaredScaled_kernel_bounds hz ht p).1)
  change Tendsto (squaredMovingCutoff w z) _ _ at hx
  rw [squaredMovingValue, hx.limUnder_eq]
  exact hx

/-- The first moving family converges to the specialized fixed word at one. -/
theorem tendsto_firstMovingValue_one (w : MovingWord) (hw : firstMovingAdmissible w) :
    Tendsto (firstMovingValue w) (𝓝[<] 1) (𝓝 (fixedValue (w.map firstFixedLetter))) := by
  refine tendsto_symmetricCutoff_limit_at_one firstScaled firstAtOne w _ _
    (fun z hz => tendsto_firstMovingCutoff w hw hz) (firstFixedCutoff_tendsto w hw)
    (fun z hz p _ => firstScaled_outside hz.1 p) (fun p _ => firstAtOne_outside p) ?_ ?_
  · intro z hz p _
    rw [firstScaled_formula hz.1]
    cases p <;> simp [firstAtOne, firstFixedLetter, fixedPole, hz.1.le]
  · exact fun z hz p _ t ht => firstScaled_kernel_bounds hz ht p

/-- The squared moving family converges to the fixed word in which the
two negative poles have coalesced. -/
theorem tendsto_squaredMovingValue_one (w : MovingWord) (hw : squaredMovingAdmissible w) :
    Tendsto (squaredMovingValue w) (𝓝[<] 1)
      (𝓝 (fixedValue ((w.map collapseMovingLetter).map negativeLetter))) := by
  have hcomp : negativeLetter ∘ collapseMovingLetter = squaredFixedLetter := by
    funext a
    cases a <;> rfl
  rw [List.map_map, hcomp]
  refine tendsto_symmetricCutoff_limit_at_one squaredScaled squaredAtOne w _ _
    (fun z hz => tendsto_squaredMovingCutoff w hw hz) (squaredFixedCutoff_tendsto w hw)
    (fun z hz p _ => squaredScaled_outside hz.1 p) (fun p _ => squaredAtOne_outside p) ?_ ?_
  · intro z hz p _
    rw [squaredScaled_formula hz.1]
    cases p <;> simp [squaredAtOne, hz.1.le]
  · exact fun z hz p _ t ht => squaredScaled_kernel_bounds hz ht p

private theorem scale_product_by_negative_count (r : ℝ) (w : MovingWord) :
    (w.map fun p => if p = A then r else 1).prod = r ^ w.count A := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases p <;> simp [ih, pow_succ, mul_comm]

private theorem firstScaled_kernel_initial {z t : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : MovingLetter) :
    |(t - firstScaled z p)⁻¹| ≤ (if p = A then 2 * z else 1) * |(t - firstAtOne p)⁻¹| := by
  rw [firstScaled_formula hz.1]
  cases p
  · simp [firstAtOne, firstFixedLetter, fixedPole]
  · have h₀ : 0 < t + z⁻¹ := add_pos ht.1 (inv_pos.mpr hz.1)
    have h₁ : 0 < t + 1 := by linarith [ht.1]
    simp only [firstAtOne, firstFixedLetter, fixedPole, sub_neg_eq_add,
      abs_of_nonneg (inv_nonneg.mpr h₀.le), abs_of_nonneg (inv_nonneg.mpr h₁.le)]
    rw [← div_eq_mul_inv, ← one_div (t + z⁻¹)]
    apply (div_le_div_iff₀ h₀ h₁).mpr
    simp only [ite_true, mul_add, mul_assoc, mul_inv_cancel₀ hz.1.ne', mul_one, one_mul]
    nlinarith [mul_nonneg hz.1.le ht.1.le, ht.2]
  · simp [firstAtOne, firstFixedLetter, fixedPole]

/-- Every occurrence of the fixed negative pole contributes a vanishing
factor at the initial endpoint of the first alphabet. -/
theorem tendsto_firstMovingValue_zero_of_negative (w : MovingWord)
    (hw : firstMovingAdmissible w) (hA : A ∈ w) :
    Tendsto (firstMovingValue w) (𝓝[>] 0) (𝓝 0) := by
  have hn : 0 < w.count A := List.count_pos_iff.mpr hA
  have hlim : Tendsto (fun z : ℝ => (2 * z) ^ w.count A *
      |fixedValue (w.map firstFixedLetter)|) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => (2 * z) ^ w.count A *
        |fixedValue (w.map firstFixedLetter)|) := by fun_prop
    simpa [zero_pow hn.ne'] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with z hz
  have h := abs_limit_le_weighted w (fun p => if p = A then 2 * z else 1)
    (tendsto_firstMovingCutoff w hw hz) (firstFixedCutoff_tendsto w hw)
    (fun p _ => firstScaled_outside hz.1 p) (fun p _ => firstAtOne_outside p)
    (fun p _ => by split; exact mul_nonneg (by norm_num) hz.1.le; exact zero_le_one)
    (fun p _ t ht => firstScaled_kernel_initial hz ht p)
  rw [Real.norm_eq_abs]
  rwa [scale_product_by_negative_count] at h

/-- Replace a fixed minus-one pole by the moving negative pole. -/
def replaceFixedNegative : MovingLetter → MovingLetter
  | X => X
  | A | D => D

theorem replaceFixedNegative_no_negative (w : MovingWord) : A ∉ w.map replaceFixedNegative := by
  intro h
  obtain ⟨p, _, hp⟩ := List.mem_map.mp h
  cases p <;> cases hp

theorem replaceFixedNegative_last {w : MovingWord} (hw : squaredMovingAdmissible w) (hne : w ≠ []) :
    (w.map replaceFixedNegative).getLast? = some D := by
  rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]
  cases h : w.getLast hne
  · exact (hw ((List.getLast?_eq_some_getLast hne).trans (congrArg some h))).elim
  · rfl
  · rfl

theorem replaceFixedNegative_admissible {w : MovingWord} (hw : squaredMovingAdmissible w) :
    squaredMovingAdmissible (w.map replaceFixedNegative) := by
  by_cases hn : w = []
  · subst w
    simp [squaredMovingAdmissible]
  · unfold squaredMovingAdmissible
    rw [replaceFixedNegative_last hw hn]
    decide

private theorem squaredScaled_kernel_initial {z t : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : MovingLetter) :
    |(t - squaredScaled z p)⁻¹| ≤ (if p = A then z else 1) *
      |(t - squaredScaled z (replaceFixedNegative p))⁻¹| := by
  rw [squaredScaled_formula hz.1]
  cases p
  · simp [replaceFixedNegative]
  · have h₀ : 0 < t + z⁻¹ := add_pos ht.1 (inv_pos.mpr hz.1)
    have h₁ : 0 < t + z := add_pos ht.1 hz.1
    simp only [replaceFixedNegative, sub_neg_eq_add,
      abs_of_nonneg (inv_nonneg.mpr h₀.le), abs_of_nonneg (inv_nonneg.mpr h₁.le)]
    rw [← div_eq_mul_inv, ← one_div (t + z⁻¹)]
    apply (div_le_div_iff₀ h₀ h₁).mpr
    simp only [ite_true, mul_add, mul_inv_cancel₀ hz.1.ne', one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.le) (sub_nonneg.mpr ht.2.le)]
  · simp [replaceFixedNegative]

/-- In a squared-alphabet word, each occurrence of minus one is bounded by
the replacement kernel times the moving parameter. The estimate holds
for the actual cutoff limits. -/
theorem squaredMovingValue_abs_le_replacement (w : MovingWord) (hw : squaredMovingAdmissible w)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    |squaredMovingValue w z| ≤ z ^ w.count A * |squaredMovingValue (w.map replaceFixedNegative) z| := by
  have h₂ : Tendsto (fun h => cutoffIntegral h (w.map (squaredScaled z ∘ replaceFixedNegative)) (1 - h))
      (𝓝[>] 0) (𝓝 (squaredMovingValue (w.map replaceFixedNegative) z)) := by
    rw [← List.map_map]
    exact tendsto_squaredMovingCutoff _ (replaceFixedNegative_admissible hw) hz
  have h := abs_limit_le_weighted w (fun p => if p = A then z else 1)
    (tendsto_squaredMovingCutoff w hw hz) h₂ (fun p _ => squaredScaled_outside hz.1 p)
    (fun p _ => squaredScaled_outside hz.1 (replaceFixedNegative p))
    (fun p _ => by split; exact hz.1.le; exact zero_le_one)
    (fun p _ t ht => squaredScaled_kernel_initial hz ht p)
  rwa [scale_product_by_negative_count] at h

theorem tendstoUniformlyOn_firstMovingCutoffs (w : MovingWord) (hw : firstMovingAdmissible w)
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun h z => firstMovingCutoff w z h) (firstMovingValue w)
      (𝓝[>] 0) (Ioo (0 : ℝ) 1 ∩ Ici δ) := by
  refine tendstoUniformlyOn_cutoffLimit firstScaled firstAtOne w (fun _ => δ⁻¹) _ _ _
    (fun z hz => tendsto_firstMovingCutoff w hw hz.1) (firstFixedCutoff_tendsto w hw)
    (fun z hz p _ => firstScaled_outside hz.1.1 p) (fun p _ => firstAtOne_outside p)
    (fun _ _ => inv_nonneg.mpr hδ.le) ?_
  intro z hz p _ t ht
  exact (firstScaled_kernel_bounds hz.1 ht p).1.trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hz.2) (abs_nonneg _))

theorem tendstoUniformlyOn_squaredMovingCutoffs (w : MovingWord) (hw : squaredMovingAdmissible w)
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun h z => squaredMovingCutoff w z h) (squaredMovingValue w)
      (𝓝[>] 0) (Ioo (0 : ℝ) 1 ∩ Ici δ) := by
  refine tendstoUniformlyOn_cutoffLimit squaredScaled squaredAtOne w (fun _ => δ⁻¹) _ _ _
    (fun z hz => tendsto_squaredMovingCutoff w hw hz.1) (squaredFixedCutoff_tendsto w hw)
    (fun z hz p _ => squaredScaled_outside hz.1.1 p) (fun p _ => squaredAtOne_outside p)
    (fun _ _ => inv_nonneg.mpr hδ.le) ?_
  intro z hz p _ t ht
  exact (squaredScaled_kernel_bounds hz.1 ht p).1.trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hz.2) (abs_nonneg _))

private theorem iteratedCutoff_le_mass_power
    {α : Type*} (w : List α) {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ g t) :
    iteratedCutoff (fun _ : α => g) a w b ≤ (∫ t in a..b, g t) ^ w.length := by
  induction w generalizing b with
  | nil => simp [iteratedCutoff]
  | cons p w ih =>
    let F (t : ℝ) := iteratedCutoff (fun _ : α => g) a w t
    let m := ∫ t in a..b, g t
    have hm : 0 ≤ m := integral_nonneg hab hn
    have hcont : ContinuousOn F (Icc a b) := continuousOn_iteratedCutoff hab w (fun _ _ => hg)
    have hle (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ m ^ w.length := by
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hh := ih ht.1 (hg.mono hsub) (fun s hs => hn s (hsub hs))
      have ht' : (∫ u in a..t, g u) ≤ m :=
        integral_mono_interval le_rfl ht.1 ht.2
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hn s (Ioc_subset_Icc_self hs))
          (hg.intervalIntegrable_of_Icc hab)
      exact hh.trans (pow_le_pow_left₀ (integral_nonneg ht.1 (fun s hs => hn s (hsub hs))) ht' _)
    change (∫ t in a..b, g t * F t) ≤ m ^ (w.length + 1)
    rw [pow_succ, mul_comm, ← intervalIntegral.integral_mul_const]
    apply integral_mono_on hab ((hg.mul hcont).intervalIntegrable_of_Icc hab)
      ((hg.mul continuousOn_const).intervalIntegrable_of_Icc hab)
    intro t ht
    exact mul_le_mul_of_nonneg_left (hle t ht) (hn t ht)

private def endpointKernels (t : ℝ) : ℝ := t⁻¹ + (1 - t)⁻¹

private theorem endpointKernels_nonneg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ endpointKernels t :=
  add_nonneg (inv_nonneg.mpr ht.1.le) (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))

private theorem fixed_abs_kernel_le_endpointKernels (p : DeletionPoint) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : |(t - fixedPole p)⁻¹| ≤ endpointKernels t := by
  have h₀ : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1.le
  have h₁ : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht.2.le)
  cases p
  · simpa [fixedPole, endpointKernels, abs_of_nonneg h₀] using le_add_of_nonneg_right (a := t⁻¹) h₁
  · have he : |(t - 1)⁻¹| = (1 - t)⁻¹ := by
      rw [show t - 1 = -(1 - t) by ring, inv_neg, abs_neg, abs_of_nonneg h₁]
    simpa [fixedPole, he, endpointKernels] using le_add_of_nonneg_left (a := (1 - t)⁻¹) h₀
  · have ht' : 0 < t + 1 := by linarith [ht.1]
    have he : (t + 1)⁻¹ ≤ t⁻¹ := inv_anti₀ ht.1 (by linarith)
    simpa [fixedPole, endpointKernels, abs_of_nonneg (inv_nonneg.mpr ht'.le)] using
      he.trans (le_add_of_nonneg_right h₁)

private theorem abs_cutoffIntegral_le_endpoint_log
    {α : Type*} (w : List α) (pole : α → ℝ) {h C : ℝ} (hh : h ∈ Ioo (0 : ℝ) (1 / 2))
    (hC : 0 ≤ C) (hp : ∀ p ∈ w, pole p ≤ 0 ∨ 1 ≤ pole p)
    (hk : ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - pole p)⁻¹| ≤ C * endpointKernels t) :
    |cutoffIntegral h (w.map pole) (1 - h)| ≤ (C * (2 * |Real.log h|)) ^ w.length := by
  have hb : h ≤ 1 - h := by linarith [hh.2]
  have hb' : 1 - h < 1 := by linarith [hh.1]
  have hI : Icc h (1 - h) ⊆ Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨hh.1.trans_le ht.1, ht.2.trans_lt hb'⟩
  have hz : ContinuousOn (fun t : ℝ => t⁻¹) (Icc h (1 - h)) :=
    continuous_id.continuousOn.inv₀ (fun t ht => (hI ht).1.ne')
  have ho : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Icc h (1 - h)) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀
      (fun t ht => sub_ne_zero.mpr (hI ht).2.ne')
  have hG : ContinuousOn endpointKernels (Icc h (1 - h)) := hz.add ho
  have hmass : (∫ t in h..1-h, endpointKernels t) ≤ 2 * |Real.log h| := by
    unfold endpointKernels
    rw [intervalIntegral.integral_add (hz.intervalIntegrable_of_Icc hb) (ho.intervalIntegrable_of_Icc hb),
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1, sub_sub_cancel,
      integral_inv_of_pos hh.1 (by linarith [hh.2]),
      Real.log_div (by linarith [hh.2]) hh.1.ne']
    have h₀ : Real.log h ≤ 0 := Real.log_nonpos hh.1.le (by linarith [hh.2])
    have h₁ : Real.log (1 - h) ≤ 0 :=
      Real.log_nonpos (by linarith [hh.2]) (by linarith [hh.1])
    rw [abs_of_nonpos h₀]
    linarith
  rw [abs_cutoffIntegral_eq hh.1 hb hb' w hp]
  have hpCont (p : α) (hm : p ∈ w) : ContinuousOn (fun t : ℝ => |(t - pole p)⁻¹|) (Icc h (1 - h)) := by
    apply ContinuousOn.abs
    apply (continuous_id.sub continuous_const).continuousOn.inv₀
    intro t ht he
    have hEq : t = pole p := sub_eq_zero.mp he
    rcases hp p hm with h₁ | h₁ <;> linarith [(hI ht).1, (hI ht).2]
  have hcomp := iteratedCutoff_le_weighted (f := fun p : α => fun t => |(t - pole p)⁻¹|)
    (g := fun _ => endpointKernels) le_rfl hb le_rfl w (fun _ => C) hpCont (fun _ _ => hG)
    (fun _ _ _ _ => abs_nonneg _) (fun _ _ _ ht => endpointKernels_nonneg (hI ht))
    (fun _ _ => hC) (fun p hw t ht => hk p hw t (hI ht))
  simp only [List.map_const', List.prod_replicate] at hcomp
  refine hcomp.trans ?_
  have hgn : 0 ≤ ∫ t in h..1-h, endpointKernels t :=
    integral_nonneg hb (fun _ ht => endpointKernels_nonneg (hI ht))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((iteratedCutoff_le_mass_power w hb endpointKernels hG
    (fun _ ht => endpointKernels_nonneg (hI ht))).trans (pow_le_pow_left₀ hgn hmass _)) (pow_nonneg hC _)

/-- The first cutoff for an arbitrary word has at most logarithmic growth
uniformly when the parameter is bounded below away from zero. -/
theorem firstMovingCutoff_log_bound (w : MovingWord) {δ z h : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hzδ : δ ≤ z) (hh : h ∈ Ioo (0 : ℝ) (1 / 2)) :
    |firstMovingCutoff w z h| ≤ (δ⁻¹ * (2 * |Real.log h|)) ^ w.length := by
  refine abs_cutoffIntegral_le_endpoint_log w (firstScaled z) hh (inv_nonneg.mpr hδ.le)
    (fun p _ => firstScaled_outside hz.1 p) ?_
  intro p _ t ht
  exact (firstScaled_kernel_bounds hz ht p).1.trans
    (mul_le_mul (inv_anti₀ hδ hzδ) (fixed_abs_kernel_le_endpointKernels _ ht)
      (abs_nonneg _) (inv_nonneg.mpr hδ.le))

/-- The squared cutoff has the same logarithmic bound for arbitrary words. -/
theorem squaredMovingCutoff_log_bound (w : MovingWord) {δ z h : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hzδ : δ ≤ z) (hh : h ∈ Ioo (0 : ℝ) (1 / 2)) :
    |squaredMovingCutoff w z h| ≤ (δ⁻¹ * (2 * |Real.log h|)) ^ w.length := by
  refine abs_cutoffIntegral_le_endpoint_log w (squaredScaled z) hh (inv_nonneg.mpr hδ.le)
    (fun p _ => squaredScaled_outside hz.1 p) ?_
  intro p _ t ht
  have hp : squaredAtOne p = fixedPole (squaredFixedLetter p) := by cases p <;> rfl
  exact (squaredScaled_kernel_bounds hz ht p).1.trans
    (mul_le_mul (inv_anti₀ hδ hzδ) (by rw [hp]; exact fixed_abs_kernel_le_endpointKernels _ ht)
      (abs_nonneg _) (inv_nonneg.mpr hδ.le))

end

end EulerFibonacci
