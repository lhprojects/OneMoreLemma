import OML.EulerFibonacci.MovingIntegral

/-! # Comparison of iterated cutoffs on nested compact intervals -/

namespace EulerFibonacci

noncomputable section

open Set Filter MeasureTheory intervalIntegral Topology

variable {α : Type*}

/-- The compact iterated integral of the given kernels in outermost-first order. -/
def iteratedCutoff (f : α → ℝ → ℝ) (a : ℝ) : List α → ℝ → ℝ
  | [], _ => 1
  | p :: w, b => ∫ t in a..b, f p t * iteratedCutoff f a w t

theorem iteratedCutoff_poles (w : List α) (pole : α → ℝ) (a b : ℝ) :
    iteratedCutoff (fun p t => (t - pole p)⁻¹) a w b = cutoffIntegral a (w.map pole) b := by
  induction w generalizing b with
  | nil => rfl
  | cons p w ih => simp only [iteratedCutoff, List.map_cons, cutoffIntegral, ih]

theorem iteratedCutoff_congr {f g : α → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (w : List α)
    (h : ∀ p ∈ w, ∀ t ∈ Icc a b, f p t = g p t) :
    iteratedCutoff f a w b = iteratedCutoff g a w b := by
  induction w generalizing b with
  | nil => rfl
  | cons p w ih =>
    rw [iteratedCutoff, iteratedCutoff]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [h p List.mem_cons_self t ht, ih ht.1]
    exact fun q hq s hs => h q (List.mem_cons_of_mem _ hq) s ⟨hs.1, hs.2.trans ht.2⟩

theorem continuousOn_iteratedCutoff {f : α → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (w : List α)
    (h : ∀ p ∈ w, ContinuousOn (f p) (Icc a b)) : ContinuousOn (iteratedCutoff f a w) (Icc a b) := by
  rw [← uIcc_of_le hab] at h ⊢
  induction w with
  | nil => exact continuousOn_const
  | cons p w ih =>
    exact continuousOn_primitive_interval'
      ((h p List.mem_cons_self).mul (ih fun q hq => h q (List.mem_cons_of_mem _ hq))).intervalIntegrable
      left_mem_uIcc

theorem iteratedCutoff_nonneg {f : α → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (w : List α)
    (h : ∀ p ∈ w, ∀ t ∈ Icc a b, 0 ≤ f p t) : 0 ≤ iteratedCutoff f a w b := by
  induction w generalizing b with
  | nil => exact zero_le_one
  | cons p w ih =>
    rw [iteratedCutoff]
    exact integral_nonneg hab fun t ht => mul_nonneg (h p List.mem_cons_self t ht)
      (ih ht.1 (fun q hq s hs => h q (List.mem_cons_of_mem _ hq) s ⟨hs.1, hs.2.trans ht.2⟩))

/-- Pointwise comparison for nonnegative kernels, with independent lower
and upper cutoffs and one scalar comparison factor per letter. -/
theorem iteratedCutoff_le_weighted {f g : α → ℝ → ℝ} {a b c d : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (w : List α) (k : α → ℝ)
    (hf : ∀ p ∈ w, ContinuousOn (f p) (Icc a b))
    (hg : ∀ p ∈ w, ContinuousOn (g p) (Icc c d))
    (hf₀ : ∀ p ∈ w, ∀ t ∈ Icc a b, 0 ≤ f p t)
    (hg₀ : ∀ p ∈ w, ∀ t ∈ Icc c d, 0 ≤ g p t)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Icc a b, f p t ≤ k p * g p t) :
    iteratedCutoff f a w b ≤ (w.map k).prod * iteratedCutoff g c w d := by
  induction w generalizing b d with
  | nil => simp [iteratedCutoff]
  | cons p w ih =>
    have hcd := hca.trans (hab.trans hbd)
    have hsub : Icc a b ⊆ Icc c d := Icc_subset_Icc hca hbd
    have hg₁ (q : α) (hq : q ∈ w) := hg q (List.mem_cons_of_mem _ hq)
    have hgpos (q : α) (hq : q ∈ w) := hg₀ q (List.mem_cons_of_mem _ hq)
    have hfp (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ f p t := hf₀ p List.mem_cons_self t ht
    have hK : 0 ≤ (w.map k).prod :=
      List.prod_nonneg (fun _ hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hk q (List.mem_cons_of_mem _ hq))
    have htail (t : ℝ) (ht : t ∈ Icc a b) :
        iteratedCutoff f a w t ≤ (w.map k).prod * iteratedCutoff g c w t := by
      have ha' : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hgsub : Icc c t ⊆ Icc c d := Icc_subset_Icc_right (hsub ht).2
      exact ih ht.1 le_rfl (fun q hq => (hf q (List.mem_cons_of_mem _ hq)).mono ha')
        (fun q hq => (hg₁ q hq).mono hgsub)
        (fun q hq s hs => hf₀ q (List.mem_cons_of_mem _ hq) s (ha' hs))
        (fun q hq s hs => hgpos q hq s (hgsub hs))
        (fun q hq => hk q (List.mem_cons_of_mem _ hq))
        (fun q hq s hs => hle q (List.mem_cons_of_mem _ hq) s (ha' hs))
    let g₁ (t : ℝ) := g p t * iteratedCutoff g c w t
    have hgCont : ContinuousOn g₁ (Icc c d) :=
      (hg p List.mem_cons_self).mul (continuousOn_iteratedCutoff hcd w hg₁)
    have hgNonneg (t : ℝ) (ht : t ∈ Icc c d) : 0 ≤ g₁ t :=
      mul_nonneg (hg₀ p List.mem_cons_self t ht)
        (iteratedCutoff_nonneg ht.1 w (fun q hq s hs => hgpos q hq s ⟨hs.1, hs.2.trans ht.2⟩))
    have hs : (∫ t in a..b, g₁ t) ≤ ∫ t in c..d, g₁ t := by
      apply integral_mono_interval hca hab hbd
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hgNonneg t (Ioc_subset_Icc_self ht)
      · exact hgCont.intervalIntegrable_of_Icc hcd
    simp only [iteratedCutoff, List.map_cons, List.prod_cons]
    calc
      _ ≤ ∫ t in a..b, (k p * (w.map k).prod) * g₁ t := by
        apply integral_mono_on hab
        · exact ((hf p List.mem_cons_self).mul (continuousOn_iteratedCutoff hab w
            (fun q hq => hf q (List.mem_cons_of_mem _ hq)))).intervalIntegrable_of_Icc hab
        · exact (continuousOn_const.mul (hgCont.mono hsub)).intervalIntegrable_of_Icc hab
        · intro t ht
          have hgval : 0 ≤ iteratedCutoff g c w t :=
            iteratedCutoff_nonneg (hsub ht).1 w
              (fun q hq s hs => hgpos q hq s ⟨hs.1, hs.2.trans (hsub ht).2⟩)
          calc
            _ ≤ f p t * ((w.map k).prod * iteratedCutoff g c w t) :=
              mul_le_mul_of_nonneg_left (htail t ht) (hfp t ht)
            _ ≤ (k p * g p t) * ((w.map k).prod * iteratedCutoff g c w t) :=
              mul_le_mul_of_nonneg_right (hle p List.mem_cons_self t ht) (mul_nonneg hK hgval)
            _ = _ := by dsimp [g₁]; ring
      _ = (k p * (w.map k).prod) * (∫ t in a..b, g₁ t) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg (hk p List.mem_cons_self) hK)

theorem iteratedCutoff_scale_kernels (f : α → ℝ → ℝ) (k : α → ℝ)
    (w : List α) (a b : ℝ) :
    iteratedCutoff (fun p t => k p * f p t) a w b =
      (w.map k).prod * iteratedCutoff f a w b := by
  induction w generalizing b with
  | nil => simp [iteratedCutoff]
  | cons p w ih =>
    simp only [iteratedCutoff, ih, List.map_cons, List.prod_cons]
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t _
    ring

def poleOrientation (p : ℝ) : ℝ := if p ≤ 0 then 1 else -1

private theorem abs_poleOrientation (p : ℝ) : |poleOrientation p| = 1 := by
  unfold poleOrientation
  split <;> simp

theorem abs_orientation_prod (pole : α → ℝ) (w : List α) :
    |(w.map (poleOrientation ∘ pole)).prod| = 1 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, ih, Function.comp_apply, abs_poleOrientation, one_mul]

private theorem orientation_kernel {p t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hp : p ≤ 0 ∨ 1 ≤ p) :
    (t - p)⁻¹ = poleOrientation p * |(t - p)⁻¹| := by
  rcases hp with h | h
  · have hh : 0 ≤ t - p := by linarith [ht.1]
    simp [poleOrientation, h, abs_of_nonneg (inv_nonneg.mpr hh)]
  · have hh : t - p ≤ 0 := by linarith [ht.2]
    have hn : ¬ p ≤ 0 := by linarith
    simp [poleOrientation, hn, abs_of_nonpos (inv_nonpos.mpr hh)]

private theorem continuousOn_abs_pole_kernel {a b p : ℝ}
    (ha : 0 < a) (hb : b < 1) (hp : p ≤ 0 ∨ 1 ≤ p) :
    ContinuousOn (fun t : ℝ => |(t - p)⁻¹|) (Icc a b) := by
  apply ContinuousOn.abs
  apply ((continuous_id.sub continuous_const).continuousOn.inv₀)
  intro t ht hn
  have he : t = p := sub_eq_zero.mp hn
  rcases hp with h | h <;> linarith [ht.1, ht.2]

/-- Every letter contributes a constant orientation sign on the interior;
the remaining iterated integral has nonnegative kernels. -/
theorem cutoffIntegral_orientation {pole : α → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (w : List α)
    (h : ∀ p ∈ w, pole p ≤ 0 ∨ 1 ≤ pole p) :
    cutoffIntegral a (w.map pole) b =
      (w.map (poleOrientation ∘ pole)).prod *
        iteratedCutoff (fun p t => |(t - pole p)⁻¹|) a w b := by
  rw [← iteratedCutoff_scale_kernels, ← iteratedCutoff_poles]
  exact iteratedCutoff_congr hab w (fun p hp t ht =>
    orientation_kernel ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩ (h p hp))

theorem abs_cutoffIntegral_eq {pole : α → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (w : List α)
    (h : ∀ p ∈ w, pole p ≤ 0 ∨ 1 ≤ pole p) :
    |cutoffIntegral a (w.map pole) b| = iteratedCutoff (fun p t => |(t - pole p)⁻¹|) a w b := by
  rw [cutoffIntegral_orientation ha hab hb w h, abs_mul, abs_orientation_prod,
    one_mul, abs_of_nonneg (iteratedCutoff_nonneg hab w (fun _ _ _ _ => abs_nonneg _))]

/-- Absolute cutoffs admit the same weighted comparison on nested intervals. -/
theorem abs_cutoffIntegral_le_weighted {f g : α → ℝ} {a b c d : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hd : d < 1)
    (w : List α) (k : α → ℝ)
    (hf : ∀ p ∈ w, f p ≤ 0 ∨ 1 ≤ f p) (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - f p)⁻¹| ≤ k p * |(t - g p)⁻¹|) :
    |cutoffIntegral a (w.map f) b| ≤ (w.map k).prod * |cutoffIntegral c (w.map g) d| := by
  have ha := hc.trans_le hca
  have hb := hbd.trans_lt hd
  rw [abs_cutoffIntegral_eq ha hab hb w hf,
    abs_cutoffIntegral_eq hc (hca.trans (hab.trans hbd)) hd w hg]
  exact iteratedCutoff_le_weighted hca hab hbd w k
    (fun p hp => continuousOn_abs_pole_kernel ha hb (hf p hp))
    (fun p hp => continuousOn_abs_pole_kernel hc hd (hg p hp))
    (fun _ _ _ _ => abs_nonneg _) (fun _ _ _ _ => abs_nonneg _) hk
    (fun p hp t ht => hle p hp t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)

theorem abs_limit_le_weighted {f g : α → ℝ} (w : List α) (k : α → ℝ)
    {x y : ℝ} (hx : Tendsto (fun h => cutoffIntegral h (w.map f) (1 - h)) (𝓝[>] 0) (𝓝 x))
    (hy : Tendsto (fun h => cutoffIntegral h (w.map g) (1 - h)) (𝓝[>] 0) (𝓝 y))
    (hf : ∀ p ∈ w, f p ≤ 0 ∨ 1 ≤ f p) (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - f p)⁻¹| ≤ k p * |(t - g p)⁻¹|) :
    |x| ≤ (w.map k).prod * |y| := by
  apply le_of_tendsto_of_tendsto hx.abs (hy.abs.const_mul _)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh
  exact abs_cutoffIntegral_le_weighted hh.1 le_rfl (by linarith [hh.2]) le_rfl
    (by linarith [hh.1]) w k hf hg hk hle

private theorem abs_symmetricCutoff_antitone (poles : α → ℝ) (w : List α)
    (h : ∀ p ∈ w, poles p ≤ 0 ∨ 1 ≤ poles p) :
    AntitoneOn (fun s => |cutoffIntegral s (w.map poles) (1 - s)|) (Ioo (0 : ℝ) (1 / 2)) := by
  intro s hs t ht hst
  simpa using abs_cutoffIntegral_le_weighted hs.1 hst (by linarith [ht.2])
    (by linarith) (by linarith [hs.1]) w (fun _ => 1) h h (fun _ _ => zero_le_one)
    (fun _ _ _ _ => by rw [one_mul])

/-- Domination in value by cutoffs with a known limit is enough for the
monotone absolute cutoffs to converge. The orientation restores the signed limit. -/
theorem exists_tendsto_symmetricCutoff_of_domination (f g : α → ℝ)
    (w : List α) (k : α → ℝ) {y : ℝ}
    (hy : Tendsto (fun h => cutoffIntegral h (w.map g) (1 - h)) (𝓝[>] 0) (𝓝 y))
    (hf : ∀ p ∈ w, f p ≤ 0 ∨ 1 ≤ f p) (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - f p)⁻¹| ≤ k p * |(t - g p)⁻¹|) :
    ∃ x, Tendsto (fun h => cutoffIntegral h (w.map f) (1 - h)) (𝓝[>] 0) (𝓝 x) := by
  let A (t : ℝ) := |cutoffIntegral t (w.map f) (1 - t)|
  have hne : (Ioo (0 : ℝ) (1 / 2)).Nonempty := nonempty_Ioo.mpr (by norm_num)
  have hbd : BddAbove (A '' Ioo (0 : ℝ) (1 / 2)) := by
    refine ⟨(w.map k).prod * |y|, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    apply ge_of_tendsto (hy.abs.const_mul ((w.map k).prod))
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact abs_cutoffIntegral_le_weighted hs.1 hs.2.le (by linarith [ht.2])
      (by linarith [hs.2]) (by linarith [hs.1]) w k hf hg hk hle
  have hA := AntitoneOn.tendsto_nhdsWithin_Ioo_right hne
    (abs_symmetricCutoff_antitone f w hf) hbd
  refine ⟨(w.map (poleOrientation ∘ f)).prod * sSup (A '' Ioo (0 : ℝ) (1 / 2)), ?_⟩
  apply (hA.const_mul _).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with h hh
  have hsym : h ≤ 1 - h := by linarith [hh.2]
  have hlt : 1 - h < 1 := by linarith [hh.1]
  rw [abs_cutoffIntegral_eq hh.1 hsym hlt w hf, cutoffIntegral_orientation hh.1 hsym hlt w hf]

theorem limit_orientation {f g : α → ℝ} (w : List α) {v : ℝ}
    (hv : Tendsto (fun h => cutoffIntegral h (w.map f) (1 - h)) (𝓝[>] 0) (𝓝 v))
    (hf : ∀ p ∈ w, f p ≤ 0 ∨ 1 ≤ f p)
    (hs : ∀ p ∈ w, f p ≤ 0 ↔ g p ≤ 0) :
    v = (w.map (poleOrientation ∘ g)).prod * |v| := by
  apply tendsto_nhds_unique hv
  apply (hv.abs.const_mul _).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh
  have ha : h ≤ 1 - h := by linarith [hh.2]
  have hb : 1 - h < 1 := by linarith [hh.1]
  have he : w.map (poleOrientation ∘ g) = w.map (poleOrientation ∘ f) := by
    apply List.map_congr_left
    intro p hp
    simp [poleOrientation, hs p hp]
  rw [he, abs_cutoffIntegral_eq hh.1 ha hb w hf, cutoffIntegral_orientation hh.1 ha hb w hf]

/-- If the kernels are squeezed by reciprocal factors converging to one
and have matching orientations, the cut-off limits converge to the
reference cut-off limit at the upper endpoint. -/
theorem tendsto_symmetricCutoff_limit_at_one
    (f : ℝ → α → ℝ) (g : α → ℝ) (w : List α) (V : ℝ → ℝ) (y : ℝ)
    (hV : ∀ z ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun h => cutoffIntegral h (w.map (f z)) (1 - h)) (𝓝[>] 0) (𝓝 (V z)))
    (hy : Tendsto (fun h => cutoffIntegral h (w.map g) (1 - h)) (𝓝[>] 0) (𝓝 y))
    (hf : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p ∈ w, f z p ≤ 0 ∨ 1 ≤ f z p)
    (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p)
    (hs : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p ∈ w, f z p ≤ 0 ↔ g p ≤ 0)
    (hk : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1,
      |(t - f z p)⁻¹| ≤ z⁻¹ * |(t - g p)⁻¹| ∧ |(t - g p)⁻¹| ≤ z⁻¹ * |(t - f z p)⁻¹|) :
    Tendsto V (𝓝[<] 1) (𝓝 y) := by
  have hlim : Tendsto (fun z => |V z|) (𝓝[<] 1) (𝓝 |y|) := by
    have h₁ : Tendsto (fun z : ℝ => z ^ w.length * |y|) (𝓝[<] 1) (𝓝 |y|) := by
      have h : Continuous (fun z : ℝ => z ^ w.length * |y|) := by fun_prop
      simpa using (h.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun z : ℝ => z⁻¹ ^ w.length * |y|) (𝓝[<] 1) (𝓝 |y|) := by
      have h : ContinuousAt (fun z : ℝ => z⁻¹ ^ w.length * |y|) 1 := by fun_prop (disch := norm_num)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hb (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
        |V z| ≤ z⁻¹ ^ w.length * |y| ∧ z ^ w.length * |y| ≤ |V z| := by
      have hle := abs_limit_le_weighted w (fun _ => z⁻¹) (hV z hz) hy (hf z hz) hg
        (fun _ _ => inv_nonneg.mpr hz.1.le) (fun p hp t ht => (hk z hz p hp t ht).1)
      have hge := abs_limit_le_weighted w (fun _ => z⁻¹) hy (hV z hz) hg (hf z hz)
        (fun _ _ => inv_nonneg.mpr hz.1.le) (fun p hp t ht => (hk z hz p hp t ht).2)
      simp only [List.map_const', List.prod_replicate] at hle hge
      refine ⟨hle, ?_⟩
      have hh := mul_le_mul_of_nonneg_left hge (pow_nonneg hz.1.le w.length)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz.1.ne', one_pow, one_mul] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      exact (hb z hz).2
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      exact (hb z hz).1
  have hy' := limit_orientation w hy hg (fun _ _ => Iff.rfl)
  rw [hy']
  apply (hlim.const_mul _).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  exact (limit_orientation w (hV z hz) (hf z hz) (hs z hz)).symm

end

end EulerFibonacci
