import OML.EulerFibonacci.CutoffPullback
import OML.EulerFibonacci.ConfluenceEstimates

/-! # The fractional linear substitutions in the numerical proof -/

namespace EulerFibonacci

noncomputable section

open Set DeletionPoint

/-- The pullback from the half-argument interval to the unit interval. -/
def halfPullbackLetters : DeletionPoint → List (ℤ × DeletionPoint)
  | zero => [(1, zero), (-1, negOne)]
  | one => [(-1, negOne)]
  | negOne => []

private def halfPoles (p : ℝ) : List (ℝ × ℝ) :=
  if p = 0 then [(1, 0), (-1, -1)] else if p = 1 then [(-1, -1)] else []

private theorem halfPoles_fixedPole (p : DeletionPoint) :
    halfPoles (fixedPole p) = (halfPullbackLetters p).map (fun x => ((x.1 : ℝ), fixedPole x.2)) := by
  cases p <;> norm_num [halfPoles, halfPullbackLetters, fixedPole]

/-- Pull back a cut-off word of zeros and ones by the half-argument substitution. -/
theorem cutoffIntegral_half_pullback {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (w : List DeletionPoint) (hw : ∀ p ∈ w, p ≠ negOne) :
    cutoffIntegral (a / (1 + a)) (w.map fixedPole) (b / (1 + b)) =
      ((pullbackWords halfPullbackLetters w).map fun x =>
        (x.1 : ℝ) * cutoffIntegral a (x.2.map fixedPole) b).sum := by
  let φ (t : ℝ) := t / (1 + t)
  have ht (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t :=
    ha.trans_le ((mem_Icc.mp (uIcc_of_le hab ▸ ht)).1)
  have ht₁ (t : ℝ) (h : 0 < t) : 0 < 1 + t := by linarith
  have hd (t : ℝ) (h : t ∈ uIcc a b) : HasDerivAt φ (1 / (1 + t) ^ 2) t := by
    have hh := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) (ht₁ t (ht t h)).ne'
    change HasDerivAt φ ((1 * (1 + t) - t * 1) / (1 + t) ^ 2) t at hh
    rwa [show 1 * (1 + t) - t * 1 = 1 by ring] at hh
  have hc : ContinuousOn (fun t : ℝ => 1 / (1 + t) ^ 2) (uIcc a b) := by
    exact continuousOn_const.div (((continuous_const.add continuous_id).pow 2).continuousOn)
      (fun t h => pow_ne_zero _ (ht₁ t (ht t h)).ne')
  have hm : MonotoneOn φ (uIcc a b) := by
    intro x hx y hy hxy
    apply (div_le_div_iff₀ (ht₁ x (ht x hx)) (ht₁ y (ht y hy))).mpr
    nlinarith
  have hab' := hm left_mem_uIcc right_mem_uIcc hab
  have ha' : 0 < φ a := div_pos ha (ht₁ a ha)
  have hb' : φ b < 1 := (div_lt_iff₀ (ht₁ b (ha.trans_le hab))).mpr (by linarith)
  have he := cutoffIntegral_pullback hd hc hm halfPoles (w.map fixedPole)
    (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      rw [uIcc_of_le hab']
      cases q <;> simp only [fixedPole, mem_Icc] <;> rintro ⟨hl, hr⟩ <;> linarith)
    (by
      intro p hp x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      rw [halfPoles_fixedPole q] at hx
      obtain ⟨⟨c, r⟩, hr, rfl⟩ := List.mem_map.mp hx
      rw [uIcc_of_le hab]
      have hr' : r = zero ∨ r = negOne := by
        cases q
        · simp only [halfPullbackLetters, List.mem_cons, Prod.ext_iff, List.not_mem_nil, or_false] at hr
          exact hr.imp And.right And.right
        · exact Or.inr (congrArg Prod.snd (List.mem_singleton.mp hr))
        · exact (List.not_mem_nil hr).elim
      rcases hr' with rfl | rfl <;> simp only [fixedPole, mem_Icc] <;> rintro ⟨hl, _⟩ <;> linarith)
    (by
      intro p hp t h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hk := half_pullback_kernels (ht t h)
      cases q
      · simpa [φ, halfPoles, fixedPole, div_eq_mul_inv, sub_eq_add_neg, add_comm 1 t] using hk.1
      · simpa [φ, halfPoles, fixedPole, div_eq_mul_inv, sub_eq_add_neg, add_comm 1 t] using hk.2
      · exact (hw negOne hq rfl).elim)
  rw [pullbackWords_map fixedPole fixedPole (Int.castRingHom ℝ).toMonoidHom
    halfPullbackLetters halfPoles halfPoles_fixedPole w, List.map_map] at he
  exact he

open MovingLetter in
/-- Substitution by the inverse fractional linear map gives the two forms
at zero and one for the scaled squared alphabet with minus one omitted. -/
def squaredPullbackLetters : MovingLetter → List (ℤ × DeletionPoint)
  | X => [(1, zero), (-1, one)]
  | D => [(-1, one)]
  | A => []

private def squaredPoles (c p : ℝ) : List (ℝ × ℝ) :=
  if p = 0 then [(1, 0), (-1, 1)] else if p = -c then [(-1, 1)] else []

private theorem squaredPoles_coordinate (p : MovingLetter) {z : ℝ} (hz : 0 < z) (hz₁ : z < 1) :
    squaredPoles (z ^ 2) (squaredCoordinate p z) =
      (squaredPullbackLetters p).map (fun x => ((x.1 : ℝ), fixedPole x.2)) := by
  have hsq : z ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hz₁) (show 0 < 1 + z by linarith)]
  have he : (-1 : ℝ) ≠ -(z ^ 2) := by linarith
  have hs : -(z ^ 2) ≠ 0 := neg_ne_zero.mpr (sq_pos_of_pos hz).ne'
  cases p <;> norm_num [squaredPoles, squaredCoordinate, squaredPullbackLetters, fixedPole, he, hs]

/-- The finite-cutoff substitution from the squared alphabet with the
fixed negative pole omitted to words in zero and one. -/
theorem cutoffIntegral_squared_pullback {z a b : ℝ} (hz : 0 < z) (hz₁ : z < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (w : MovingWord) (hw : MovingLetter.A ∉ w) :
    cutoffIntegral (z ^ 2 * a / (1 - a)) (w.map (fun p => squaredCoordinate p z))
      (z ^ 2 * b / (1 - b)) =
      ((pullbackWords squaredPullbackLetters w).map fun x =>
        (x.1 : ℝ) * cutoffIntegral a (x.2.map fixedPole) b).sum := by
  let c := z ^ 2
  let φ (t : ℝ) := c * t / (1 - t)
  have hc : 0 < c := sq_pos_of_pos hz
  have hl (t : ℝ) (h : t ∈ uIcc a b) : 0 < t ∧ t < 1 := by
    rw [uIcc_of_le hab] at h
    exact ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hd (t : ℝ) (h : t ∈ uIcc a b) : HasDerivAt φ (c / (1 - t) ^ 2) t := by
    have hh := ((hasDerivAt_id t).const_mul c).div ((hasDerivAt_id t).const_sub 1)
      (sub_pos.mpr (hl t h).2).ne'
    change HasDerivAt φ ((c * 1 * (1 - t) - c * t * (-1)) / (1 - t) ^ 2) t at hh
    rwa [show c * 1 * (1 - t) - c * t * (-1) = c by ring] at hh
  have hd' : ContinuousOn (fun t : ℝ => c / (1 - t) ^ 2) (uIcc a b) := by
    exact continuousOn_const.div (((continuous_const.sub continuous_id).pow 2).continuousOn)
      (fun t h => pow_ne_zero _ (sub_pos.mpr (hl t h).2).ne')
  have hm : MonotoneOn φ (uIcc a b) := by
    intro x hx y hy hxy
    apply (div_le_div_iff₀ (sub_pos.mpr (hl x hx).2) (sub_pos.mpr (hl y hy).2)).mpr
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hxy)]
  have hab' := hm left_mem_uIcc right_mem_uIcc hab
  have ha' : 0 < φ a := div_pos (mul_pos hc ha) (sub_pos.mpr (hab.trans_lt hb))
  have he := cutoffIntegral_pullback hd hd' hm (squaredPoles c)
    (w.map (fun p => squaredCoordinate p z))
    (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      rw [uIcc_of_le hab']
      cases q <;> simp only [squaredCoordinate, mem_Icc] <;> rintro ⟨ht, _⟩ <;> linarith)
    (by
      intro p hp x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      rw [squaredPoles_coordinate q hz hz₁] at hx
      obtain ⟨⟨d, r⟩, hr, rfl⟩ := List.mem_map.mp hx
      have hr' : r = zero ∨ r = one := by
        cases q
        · simp only [squaredPullbackLetters, List.mem_cons, Prod.ext_iff, List.not_mem_nil, or_false] at hr
          exact hr.imp And.right And.right
        · exact (List.not_mem_nil hr).elim
        · exact Or.inr (congrArg Prod.snd (List.mem_singleton.mp hr))
      rw [uIcc_of_le hab]
      rcases hr' with rfl | rfl <;> simp only [fixedPole, mem_Icc] <;> rintro ⟨ht, ht'⟩ <;> linarith)
    (by
      intro p hp t h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have ht := hl t h
      have hn : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hn' : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
      have hφ : φ t + c = c / (1 - t) := by
        dsimp [φ]
        field_simp
        ring
      rw [squaredPoles_coordinate q hz hz₁]
      cases q
      · simp [squaredPullbackLetters, fixedPole, squaredCoordinate, φ]
        field_simp [hc.ne', ht.1.ne', hn, hn']
        ring
      · exact (hw hq).elim
      · change c / (1 - t) ^ 2 * (φ t - -c)⁻¹ = _
        rw [sub_neg_eq_add, hφ]
        simp [squaredPullbackLetters, fixedPole]
        field_simp [hc.ne', hn, hn']
        ring)
  rw [pullbackWords_map (fun p => squaredCoordinate p z) fixedPole
    (Int.castRingHom ℝ).toMonoidHom squaredPullbackLetters (squaredPoles c)
    (fun p => squaredPoles_coordinate p hz hz₁) w, List.map_map] at he
  exact he

/-- The actual scaled symmetric cutoff expressed in the new variable of
the squared-alphabet substitution. -/
theorem squaredMovingCutoff_pullback {z h : ℝ} (hz : 0 < z) (hz₁ : z < 1)
    (hh : 0 < h) (hh₁ : h ≤ 1 / 2) (w : MovingWord) (hw : MovingLetter.A ∉ w) :
    squaredMovingCutoff w z h =
      ((pullbackWords squaredPullbackLetters w).map fun x => (x.1 : ℝ) *
        cutoffIntegral (h / (h + z)) (x.2.map fixedPole) ((1 - h) / (1 - h + z))).sum := by
  have hh' : 0 < 1 - h := by linarith
  have hp : 0 < h + z := by linarith
  have hq : 0 < 1 - h + z := by linarith
  have hab : h / (h + z) ≤ (1 - h) / (1 - h + z) := by
    apply (div_le_div_iff₀ hp hq).mpr
    nlinarith [mul_nonneg hz.le (show 0 ≤ 1 - 2 * h by linarith)]
  have he := cutoffIntegral_squared_pullback hz hz₁ (div_pos hh hp) hab
    ((div_lt_iff₀ hq).mpr (by linarith)) w hw
  have hf (t : ℝ) (ht : 0 < t + z) :
      z ^ 2 * (t / (t + z)) / (1 - t / (t + z)) = z * t := by
    rw [show 1 - t / (t + z) = z / (t + z) by field_simp; ring]
    field_simp
  rw [hf h hp, hf (1 - h) hq, ← squaredMovingCutoff_eq_unscaled w hz] at he
  exact he

open Filter Topology MovingLetter

theorem squaredPullbackWords_last {w : MovingWord} (hw : w.getLast? = some D)
    {x : ℤ × List DeletionPoint} (hx : x ∈ pullbackWords squaredPullbackLetters w) :
    x.2.getLast? = some one := by
  obtain ⟨c, q, hq, hlast⟩ := getLast?_of_mem_pullbackWords hx hw
  have he : q = one := congrArg Prod.snd (List.mem_singleton.mp hq)
  rwa [he] at hlast

theorem squaredPullbackWords_letters {w : MovingWord}
    {x : ℤ × List DeletionPoint} (hx : x ∈ pullbackWords squaredPullbackLetters w)
    (q : DeletionPoint) (hq : q ∈ x.2) : q ≠ negOne := by
  obtain ⟨p, _, d, hd⟩ := mem_letter_of_mem_pullbackWords hx hq
  intro he
  subst q
  cases p <;> simp [squaredPullbackLetters, Prod.ext_iff] at hd

/-- For the squared alphabet with minus one omitted, taking the cutoff
limit gives a finite integral combination of interior zero-one word values. -/
theorem tendsto_squaredMovingCutoff_without_negative (w : MovingWord)
    (hw : A ∉ w) (hadm : w.getLast? = some D) {z : ℝ} (hz : 0 < z) (hz₁ : z < 1) :
    Tendsto (squaredMovingCutoff w z) (𝓝[>] 0)
      (𝓝 (((pullbackWords squaredPullbackLetters w).map fun x =>
        (x.1 : ℝ) * fixedInterior x.2 (1 / (1 + z))).sum)) := by
  have ha : Tendsto (fun h : ℝ => h / (h + z)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : ContinuousAt (fun h : ℝ => h / (h + z)) 0 :=
        continuous_id.continuousAt.div (continuous_id.add continuous_const).continuousAt
          (by simpa using hz.ne')
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      exact div_pos hh (add_pos hh hz)
  have hb : Tendsto (fun h : ℝ => (1 - h) / (1 - h + z)) (𝓝[>] 0) (𝓝 (1 / (1 + z))) := by
    have hc : Continuous (fun h : ℝ => 1 - h) := continuous_const.sub continuous_id
    have h : ContinuousAt (fun h : ℝ => (1 - h) / (1 - h + z)) 0 :=
      hc.continuousAt.div (hc.add continuous_const).continuousAt (by simp; positivity)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hx : 1 / (1 + z) ∈ Ioo (0 : ℝ) 1 := by
    have hpos : 0 < 1 + z := by linarith
    exact ⟨div_pos one_pos hpos, (div_lt_iff₀ hpos).mpr (by linarith)⟩
  have ht := tendsto_list_sum_map (pullbackWords squaredPullbackLetters w) (by
    intro x h
    have hl := squaredPullbackWords_last hadm h
    exact (tendsto_cutoffIntegral_fixedInterior ha hb hx x.2 (by simp [hl])).const_mul (x.1 : ℝ))
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with h hh
  exact (squaredMovingCutoff_pullback hz hz₁ hh.1 hh.2.le w hw).symm

theorem squaredMovingValue_without_negative (w : MovingWord)
    (hw : A ∉ w) (hadm : w.getLast? = some D) {z : ℝ} (hz : 0 < z) (hz₁ : z < 1) :
    squaredMovingValue w z =
      ((pullbackWords squaredPullbackLetters w).map fun x =>
        (x.1 : ℝ) * fixedInterior x.2 (1 / (1 + z))).sum :=
  (tendsto_squaredMovingCutoff_without_negative w hw hadm hz hz₁).limUnder_eq

/-- Taking the half-argument cutoff to its endpoints gives the sum of
regularized fixed-word values with the integer substitution coefficients. -/
theorem fixedInterior_half_pullback (w : List DeletionPoint)
    (hw : ∀ p ∈ w, p ≠ negOne) (hlast : w.getLast? = some one) :
    fixedInterior w (1 / 2) =
      ((pullbackWords halfPullbackLetters w).map fun x => (x.1 : ℝ) * fixedValue x.2).sum := by
  have ha : Tendsto (fun h : ℝ => h / (1 + h)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : ContinuousAt (fun h : ℝ => h / (1 + h)) 0 :=
        continuous_id.continuousAt.div (continuous_const.add continuous_id).continuousAt (by norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      exact div_pos hh (by linarith)
  have hb : Tendsto (fun h : ℝ => (1 - h) / (1 + (1 - h))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : Continuous (fun h : ℝ => 1 - h) := continuous_const.sub continuous_id
    have h : ContinuousAt (fun h : ℝ => (1 - h) / (1 + (1 - h))) 0 :=
      hc.continuousAt.div (continuous_const.add hc).continuousAt (by norm_num)
    have ht := h.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    norm_num at ht ⊢
    exact ht
  have ht := tendsto_cutoffIntegral_fixedInterior ha hb (by norm_num) w (by simp [hlast])
  apply tendsto_nhds_unique ht
  have h := tendsto_list_sum_map (pullbackWords halfPullbackLetters w)
    (f := fun x h => (x.1 : ℝ) * cutoffIntegral h (x.2.map fixedPole) (1 - h))
    (g := fun x => (x.1 : ℝ) * fixedValue x.2) (by
      intro x hx
      obtain ⟨c, q, hq, hl⟩ := getLast?_of_mem_pullbackWords hx hlast
      have hq' : q = negOne := congrArg Prod.snd (List.mem_singleton.mp hq)
      have hh : x.2.head? ≠ some one := by
        intro he
        obtain ⟨p, _, d, hp⟩ := mem_letter_of_mem_pullbackWords hx (List.mem_of_head? he)
        cases p <;> simp [halfPullbackLetters, Prod.ext_iff] at hp
      exact (tendsto_cutoffIntegral_fixedWord tendsto_id tendsto_id _ (by simp [hl, hq']) hh).const_mul _)
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  exact (cutoffIntegral_half_pullback ht.1 (by linarith [ht.2]) w hw).symm

end

end EulerFibonacci
