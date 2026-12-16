import OML.Zlobin2.DualitySimplex
import Mathlib.MeasureTheory.Integral.Pi

namespace Zlobin2

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-- The product of the letter kernels in the ordered integration variables. -/
noncomputable def simplexWordDensity (w : Word) (x : Fin w.length → ℝ) : ℝ :=
  ∏ i : Fin w.length, letterKernel (w.get i) (x i)

private theorem measurable_letterKernel (a : Letter) : Measurable (letterKernel a) := by
  cases a <;> unfold letterKernel <;> fun_prop

theorem measurable_simplexWordDensity (w : Word) : Measurable (simplexWordDensity w) := by
  unfold simplexWordDensity
  exact Finset.measurable_prod _ fun i _ => (measurable_letterKernel _).comp (measurable_pi_apply i)

private theorem simplexWordDensity_cons (a : Letter) (w : Word) (x : Fin (w.length + 1) → ℝ) :
    simplexWordDensity (a :: w) x = letterKernel a (x 0) *
      simplexWordDensity w (fun j => x j.succ) := by
  change (∏ i : Fin (w.length + 1), letterKernel ((a :: w).get i) (x i)) = _
  rw [Fin.prod_univ_succ]
  rfl

private theorem abs_letterKernel_eq_sign_mul (a : Letter) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    |letterKernel a s| =
      (match a with | .zero => 1 | .sign b => signValue b) * letterKernel a s := by
  cases a with
  | zero => simp [letterKernel, abs_of_nonneg (inv_nonneg.mpr hs.1.le)]
  | sign b =>
    cases b
    · simp [letterKernel, signValue, hs.2.le]
    · have h : (-1 : ℝ) / (1 + s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hs.1])
      simp only [letterKernel, signValue, ite_true, neg_mul, one_mul, sub_neg_eq_add,
        abs_of_nonpos h]

private noncomputable def wordPolarity (w : Word) : ℝ :=
  ∏ i : Fin w.length, match w.get i with | .zero => 1 | .sign b => signValue b

private theorem abs_wordPolarity (w : Word) : |wordPolarity w| = 1 := by
  rw [wordPolarity, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i hi
  cases h : w.get i with
  | zero => simp
  | sign b => cases b <;> simp [signValue]

private theorem abs_simplexWordDensity_eq (w : Word) {t : ℝ} (ht : t ≤ 1)
    {x : Fin w.length → ℝ} (hx : x ∈ decreasingSimplex w.length t) :
    |simplexWordDensity w x| = wordPolarity w * simplexWordDensity w x := by
  rw [simplexWordDensity, Finset.abs_prod, wordPolarity, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => abs_letterKernel_eq_sign_mul _ ⟨(hx.1 i).1, (hx.1 i).2.trans_le ht⟩

private theorem integral_norm_simplexWordDensity_eq (w : Word) {t : ℝ} (ht : t ≤ 1) :
    (∫ x in decreasingSimplex w.length t, ‖simplexWordDensity w x‖) =
      ‖∫ x in decreasingSimplex w.length t, simplexWordDensity w x‖ := by
  have he : (∫ x in decreasingSimplex w.length t, ‖simplexWordDensity w x‖) =
      wordPolarity w * (∫ x in decreasingSimplex w.length t, simplexWordDensity w x) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_decreasingSimplex _ _) fun x hx =>
      abs_simplexWordDensity_eq w ht hx
  have hn : 0 ≤ ∫ x in decreasingSimplex w.length t, ‖simplexWordDensity w x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  calc
    _ = |∫ x in decreasingSimplex w.length t, ‖simplexWordDensity w x‖| := (abs_of_nonneg hn).symm
    _ = _ := by rw [he, abs_mul, abs_wordPolarity, one_mul, Real.norm_eq_abs]

private abbrev splitFirst (n : ℕ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))

private theorem splitFirst_mem (n : ℕ) (t : ℝ) (x : ℝ) (y : Fin n → ℝ) :
    (splitFirst n).symm (x, y) ∈ decreasingSimplex (n + 1) t ↔
      x ∈ Ioo 0 t ∧ y ∈ decreasingSimplex n x := by
  let z := (splitFirst n).symm (x, y)
  have hz0 : z 0 = x := by
    simp [z, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hzs (i : Fin n) : z i.succ = y i := by
    have hh := Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℝ) 0 x y i
    simpa only [z, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.succAbove_zero] using hh
  change ((∀ i, z i ∈ Ioo 0 t) ∧ StrictAnti z) ↔ x ∈ Ioo 0 t ∧ (∀ i, y i ∈ Ioo 0 x) ∧ StrictAnti y
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨hz0 ▸ h 0, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [← hzs]
      exact (h i.succ).1
    · rw [← hzs, ← hz0]
      exact hz (Fin.succ_pos i)
    · intro i j hij
      simpa only [hzs] using hz (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨hx, hy, hanti⟩
    constructor
    · rw [Fin.forall_fin_succ]
      exact ⟨hz0.symm ▸ hx, fun i => by rw [hzs]; exact ⟨(hy i).1, (hy i).2.trans hx.2⟩⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (by simp) (fun j _ => ?_) j
        rw [hz0, hzs]
        exact (hy j).2
      · refine Fin.cases (by simp) (fun j hij => ?_) j
        rw [hzs, hzs]
        exact hanti (Fin.succ_lt_succ_iff.mp hij)

private theorem splitFirst_density (a : Letter) (w : Word) (x : ℝ) (y : Fin w.length → ℝ) :
    simplexWordDensity (a :: w) ((splitFirst w.length).symm (x, y)) =
      letterKernel a x * simplexWordDensity w y := by
  rw [simplexWordDensity_cons]
  have h0 : (splitFirst w.length).symm (x, y) 0 = x := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hsucc (i : Fin w.length) : (splitFirst w.length).symm (x, y) i.succ = y i := by
    have hh := Fin.insertNth_apply_succAbove (α := fun _ : Fin (w.length + 1) => ℝ) 0 x y i
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.succAbove_zero] using hh
  rw [h0]
  congr 1

/-- On an interior interval the simplex density is integrable, and Fubini gives
the recursive integral of the corresponding word. -/
theorem simplexIntegral_eq_iteratedWordIntegral (w : Word) (hw : w = [] ∨ EndsInSign w)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    IntegrableOn (simplexWordDensity w) (decreasingSimplex w.length t) ∧
      (∫ x in decreasingSimplex w.length t, simplexWordDensity w x) = iteratedWordIntegral w t := by
  induction w generalizing t with
  | nil =>
    have he : decreasingSimplex 0 t = univ := by ext x; simp [decreasingSimplex, StrictAnti]
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ]
      simp
    simp [simplexWordDensity, he, iteratedWordIntegral, Measure.real, hv]
  | cons a w ih =>
    have ha := hw.resolve_left (List.cons_ne_nil a w)
    have htail : w = [] ∨ EndsInSign w := by
      cases ha with
      | last => exact Or.inl rfl
      | cons _ h => exact Or.inr h
    let e := splitFirst w.length
    let H := (decreasingSimplex (a :: w).length t).indicator (simplexWordDensity (a :: w))
    let F (z : ℝ × (Fin w.length → ℝ)) := H (e.symm z)
    have hpres : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove _ _
    have hHm : Measurable H :=
      (measurable_simplexWordDensity _).indicator (measurableSet_decreasingSimplex _ _)
    have hFm : Measurable F := hHm.comp e.symm.measurable
    have hinside {x : ℝ} (hx : x ∈ Ioo 0 t) (y : Fin w.length → ℝ) :
        F (x, y) = letterKernel a x *
          (decreasingSimplex w.length x).indicator (simplexWordDensity w) y := by
      have hh := splitFirst_mem w.length t x y
      by_cases hy : y ∈ decreasingSimplex w.length x
      · have hz : e.symm (x, y) ∈ decreasingSimplex (a :: w).length t := hh.mpr ⟨hx, hy⟩
        change (decreasingSimplex (a :: w).length t).indicator (simplexWordDensity (a :: w))
          (e.symm (x, y)) = _
        rw [indicator_of_mem hz, indicator_of_mem hy]
        exact splitFirst_density a w x y
      · have hz : (e.symm (x, y)) ∉ decreasingSimplex (a :: w).length t := fun h =>
          hy (hh.mp h).2
        change (decreasingSimplex (a :: w).length t).indicator (simplexWordDensity (a :: w))
          (e.symm (x, y)) = _
        rw [indicator_of_notMem hz, indicator_of_notMem hy, mul_zero]
    have houtside {x : ℝ} (hx : x ∉ Ioo 0 t) (y : Fin w.length → ℝ) : F (x, y) = 0 := by
      have hz : e.symm (x, y) ∉ decreasingSimplex (a :: w).length t := fun h =>
        hx ((splitFirst_mem w.length t x y).mp h).1
      change (decreasingSimplex (a :: w).length t).indicator (simplexWordDensity (a :: w))
        (e.symm (x, y)) = _
      exact indicator_of_notMem hz _
    have hinner (x : ℝ) :
        (∫ y, F (x, y)) =
          (Ioo 0 t).indicator (fun z => letterKernel a z * iteratedWordIntegral w z) x := by
      by_cases hx : x ∈ Ioo 0 t
      · simp_rw [hinside hx, integral_const_mul, integral_indicator (measurableSet_decreasingSimplex _ _)]
        rw [(ih htail hx.1.le (hx.2.trans ht₁)).2, indicator_of_mem hx]
      · simp [houtside hx, hx]
    have hinner_norm (x : ℝ) :
        (∫ y, ‖F (x, y)‖) = ‖(Ioo 0 t).indicator
          (fun z => letterKernel a z * iteratedWordIntegral w z) x‖ := by
      by_cases hx : x ∈ Ioo 0 t
      · simp_rw [hinside hx, norm_mul]
        rw [integral_const_mul, indicator_of_mem hx, norm_mul]
        congr 1
        have hn : (fun y => ‖(decreasingSimplex w.length x).indicator (simplexWordDensity w) y‖) =
            (decreasingSimplex w.length x).indicator (fun y => ‖simplexWordDensity w y‖) := by
          funext y
          by_cases hy : y ∈ decreasingSimplex w.length x <;> simp [hy]
        rw [hn, integral_indicator (measurableSet_decreasingSimplex _ _),
          integral_norm_simplexWordDensity_eq w (hx.2.trans ht₁).le,
          (ih htail hx.1.le (hx.2.trans ht₁)).2]
      · simp [houtside hx, hx]
    have houter := (integrable_indicator_iff measurableSet_Ioo).2
      (integrableOn_letterKernel_mul_iteratedWordIntegral a w ha ht₁)
    have hF : Integrable F (volume.prod volume) := by
      apply (integrable_prod_iff hFm.aestronglyMeasurable).2
      refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
      · by_cases hx : x ∈ Ioo 0 t
        · simp_rw [hinside hx]
          exact ((integrable_indicator_iff (measurableSet_decreasingSimplex _ _)).2
            (ih htail hx.1.le (hx.2.trans ht₁)).1).const_mul _
        · simp [houtside hx]
      · simp_rw [hinner_norm]
        exact houter.norm
    have hH : Integrable H volume :=
      ((hpres.symm e).integrable_comp_emb e.symm.measurableEmbedding (g := H)).1 hF
    refine ⟨(integrable_indicator_iff (measurableSet_decreasingSimplex _ _)).1 hH, ?_⟩
    rw [← integral_indicator (measurableSet_decreasingSimplex _ _)]
    change (∫ x : Fin (w.length + 1) → ℝ, H x ∂volume) = _
    rw [← (hpres.symm e).integral_comp' H]
    change (∫ z, F z ∂volume.prod volume) = _
    rw [integral_prod _ hF]
    simp_rw [hinner, integral_indicator measurableSet_Ioo]
    rw [iteratedWordIntegral, intervalIntegral.integral_of_le ht₀,
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]

private noncomputable def upperCutoff (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

private theorem upperCutoff_nonneg (n : ℕ) : 0 ≤ upperCutoff n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h : 1 / ((n : ℝ) + 1) ≤ 1 / (1 : ℝ) := one_div_le_one_div_of_le zero_lt_one (by linarith)
  have h' : 1 / ((n : ℝ) + 1) ≤ 1 := by simpa using h
  exact sub_nonneg.mpr h'

private theorem upperCutoff_lt_one (n : ℕ) : upperCutoff n < 1 :=
  sub_lt_self _ (by positivity)

private theorem upperCutoff_monotone : Monotone upperCutoff := by
  intro m n h
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

private theorem tendsto_upperCutoff : Tendsto upperCutoff atTop (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall upperCutoff_lt_one⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)
  rw [sub_zero] at h
  apply h.congr
  intro n
  simp [upperCutoff]

private theorem decreasingSimplex_mono (n : ℕ) : Monotone (decreasingSimplex n) := by
  intro s t hst x hx
  exact ⟨fun i => ⟨(hx.1 i).1, (hx.1 i).2.trans_le hst⟩, hx.2⟩

private theorem iUnion_decreasingSimplex_upperCutoff (d : ℕ) :
    (⋃ n, decreasingSimplex d (upperCutoff n)) = decreasingSimplex d 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact decreasingSimplex_mono d (upperCutoff_lt_one n).le hn
  · intro hx
    have h : ∀ᶠ n in atTop, ∀ i, x i < upperCutoff n :=
      eventually_all.mpr fun i => (tendsto_nhdsWithin_iff.mp tendsto_upperCutoff).1.eventually_const_lt (hx.1 i).2
    obtain ⟨n, hn⟩ := h.exists
    exact mem_iUnion.mpr ⟨n, ⟨fun i => ⟨(hx.1 i).1, hn i⟩, hx.2⟩⟩

/-- At the endpoint the simplex integral equals the outer-cutoff value. The
truncated simplices exhaust the open simplex, with bounded absolute integrals
because each word has a constant sign on the simplex. -/
theorem simplexIntegral_eq_outerCutoffValue (u : List Block) (hu : u = [] ∨ AdmissibleBlocks u) :
    IntegrableOn (simplexWordDensity (encode u)) (decreasingSimplex (encode u).length 1) ∧
      (∫ x in decreasingSimplex (encode u).length 1, simplexWordDensity (encode u) x) =
        outerCutoffValue u := by
  let w := encode u
  let s (n : ℕ) := decreasingSimplex w.length (upperCutoff n)
  let S := decreasingSimplex w.length 1
  let f := simplexWordDensity w
  have hsm (n : ℕ) : MeasurableSet (s n) := measurableSet_decreasingSimplex _ _
  have hS : MeasurableSet S := measurableSet_decreasingSimplex _ _
  have hmono : Monotone s := (decreasingSimplex_mono _).comp upperCutoff_monotone
  have hUnion : (⋃ n, s n) = S := iUnion_decreasingSimplex_upperCutoff _
  have hw : w = [] ∨ EndsInSign w := by
    rcases hu with h | h
    · simp [w, h, encode, encodeFrom]
    · exact Or.inr (((admissible_encode_iff u).mpr h).1)
  have hseq (n : ℕ) : IntegrableOn f (s n) ∧
      (∫ x in s n, f x) = iteratedWordIntegral w (upperCutoff n) :=
    simplexIntegral_eq_iteratedWordIntegral w hw (upperCutoff_nonneg n) (upperCutoff_lt_one n)
  have hlim : Tendsto (fun n => iteratedWordIntegral w (upperCutoff n)) atTop
      (nhds (outerCutoffValue u)) := (tendsto_iteratedWordIntegral u hu).comp tendsto_upperCutoff
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  have hf : IntegrableOn f S := by
    refine ⟨(measurable_simplexWordDensity w).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ← lintegral_indicator hS]
    have he : S.indicator (fun x => ‖f x‖ₑ) = fun x => ⨆ n, (s n).indicator (fun z => ‖f z‖ₑ) x := by
      funext x
      by_cases hx : x ∈ S
      · have : x ∈ ⋃ n, s n := hUnion.symm ▸ hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp this
        rw [indicator_of_mem hx]
        apply le_antisymm
        · exact (indicator_of_mem hn (fun z => ‖f z‖ₑ)).symm.le.trans
            (le_iSup (fun m => (s m).indicator (fun z => ‖f z‖ₑ) x) n)
        · apply iSup_le
          intro m
          by_cases h : x ∈ s m
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]
            exact bot_le
      · have hn (n : ℕ) : x ∉ s n := fun h => hx (hUnion ▸ mem_iUnion.mpr ⟨n, h⟩)
        simp only [indicator_of_notMem hx, indicator_of_notMem (hn _), iSup_const]
    rw [he, lintegral_iSup (fun n => (measurable_simplexWordDensity w).enorm.indicator (hsm n))]
    · refine (iSup_le (fun n => ?_)).trans_lt (ENNReal.ofReal_lt_top (r := C))
      rw [lintegral_indicator (hsm n), ← ofReal_integral_norm_eq_lintegral_enorm (hseq n).1,
        integral_norm_simplexWordDensity_eq w (upperCutoff_lt_one n).le, (hseq n).2]
      exact ENNReal.ofReal_le_ofReal (hC _ ⟨n, rfl⟩)
    · intro m n h x
      change (s m).indicator (fun z => ‖f z‖ₑ) x ≤ (s n).indicator (fun z => ‖f z‖ₑ) x
      by_cases hx : x ∈ s m
      · rw [indicator_of_mem hx, indicator_of_mem (hmono h hx)]
      · rw [indicator_of_notMem hx]
        exact bot_le
  refine ⟨hf, ?_⟩
  have htend := tendsto_setIntegral_of_monotone hsm hmono (hUnion.symm ▸ hf)
  rw [hUnion] at htend
  have hlim' := hlim.congr (fun n => (hseq n).2.symm)
  exact tendsto_nhds_unique htend hlim'

end Zlobin2
