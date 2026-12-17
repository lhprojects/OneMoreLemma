import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import OML.EulerFibonacci.CutoffBounds

/-! # Uniform estimates for shrinking the cutoffs -/

namespace EulerFibonacci

noncomputable section

open Set Filter MeasureTheory intervalIntegral Topology

variable {α : Type*}

private theorem split_cutoff_integral {f g : ℝ → ℝ} {a b c d : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hf : ContinuousOn f (Icc c d)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in c..d, f t) - (∫ t in a..b, g t) =
      (∫ t in c..a, f t) + (∫ t in a..b, f t - g t) + (∫ t in b..d, f t) := by
  have h₁ : IntervalIntegrable f volume c a := (hf.mono (Icc_subset_Icc le_rfl (hab.trans hbd))).intervalIntegrable_of_Icc hca
  have h₂ : IntervalIntegrable f volume a b := (hf.mono (Icc_subset_Icc hca hbd)).intervalIntegrable_of_Icc hab
  have h₃ : IntervalIntegrable f volume b d := (hf.mono (Icc_subset_Icc (hca.trans hab) le_rfl)).intervalIntegrable_of_Icc hbd
  rw [intervalIntegral.integral_sub h₂ (hg.intervalIntegrable_of_Icc hab)]
  -- Use the two adjacent interval identities before the scalar rearrangement.
  have he := integral_add_adjacent_intervals (h₁.trans h₂) h₃
  rw [← he, ← integral_add_adjacent_intervals h₁ h₂]
  ring

private theorem weighted_integral_mono {f g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, f t ≤ k * g t) :
    (∫ t in a..b, f t) ≤ k * ∫ t in a..b, g t := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
    ((continuousOn_const.mul hg).intervalIntegrable_of_Icc hab) h

/-- Domination of positive kernels bounds the change when a compact cutoff
is enlarged by the corresponding change for the dominating kernels. -/
theorem iteratedCutoff_gap_le_weighted
    {f g : α → ℝ → ℝ} {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (w : List α) (k : α → ℝ)
    (hf : ∀ p ∈ w, ContinuousOn (f p) (Icc c d))
    (hg : ∀ p ∈ w, ContinuousOn (g p) (Icc c d))
    (hf₀ : ∀ p ∈ w, ∀ t ∈ Icc c d, 0 ≤ f p t)
    (hg₀ : ∀ p ∈ w, ∀ t ∈ Icc c d, 0 ≤ g p t)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Icc c d, f p t ≤ k p * g p t) :
    iteratedCutoff f c w d - iteratedCutoff f a w b ≤
      (w.map k).prod * (iteratedCutoff g c w d - iteratedCutoff g a w b) := by
  induction w generalizing b d with
  | nil => simp [iteratedCutoff]
  | cons p w ih =>
    have hcd := hca.trans (hab.trans hbd)
    have hsub : Icc a b ⊆ Icc c d := Icc_subset_Icc hca hbd
    have hcF (q : α) (hq : q ∈ w) := hf q (List.mem_cons_of_mem _ hq)
    have hcG (q : α) (hq : q ∈ w) := hg q (List.mem_cons_of_mem _ hq)
    have hposF (q : α) (hq : q ∈ w) := hf₀ q (List.mem_cons_of_mem _ hq)
    have hposG (q : α) (hq : q ∈ w) := hg₀ q (List.mem_cons_of_mem _ hq)
    have hK : 0 ≤ (w.map k).prod := List.prod_nonneg (by
      intro _ hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hk q (List.mem_cons_of_mem _ hq))
    let outer (F : α → ℝ → ℝ) (r t : ℝ) := F p t * iteratedCutoff F r w t
    have hFc : ContinuousOn (outer f c) (Icc c d) :=
      (hf p List.mem_cons_self).mul (continuousOn_iteratedCutoff hcd w hcF)
    have hGc : ContinuousOn (outer g c) (Icc c d) :=
      (hg p List.mem_cons_self).mul (continuousOn_iteratedCutoff hcd w hcG)
    have hFa : ContinuousOn (outer f a) (Icc a b) :=
      ((hf p List.mem_cons_self).mono hsub).mul
        (continuousOn_iteratedCutoff hab w (fun q hq => (hcF q hq).mono hsub))
    have hGa : ContinuousOn (outer g a) (Icc a b) :=
      ((hg p List.mem_cons_self).mono hsub).mul
        (continuousOn_iteratedCutoff hab w (fun q hq => (hcG q hq).mono hsub))
    have hon (t : ℝ) (ht : t ∈ Icc c d) : outer f c t ≤ (k p * (w.map k).prod) * outer g c t := by
      have hsubt : Icc c t ⊆ Icc c d := Icc_subset_Icc_right ht.2
      have hh := iteratedCutoff_le_weighted le_rfl ht.1 le_rfl w k
        (fun q hq => (hcF q hq).mono hsubt) (fun q hq => (hcG q hq).mono hsubt)
        (fun q hq s hs => hposF q hq s (hsubt hs))
        (fun q hq s hs => hposG q hq s (hsubt hs))
        (fun q hq => hk q (List.mem_cons_of_mem _ hq))
        (fun q hq s hs => hle q (List.mem_cons_of_mem _ hq) s (hsubt hs))
      have hgn := iteratedCutoff_nonneg ht.1 w (fun q hq s hs => hposG q hq s (hsubt hs))
      calc
        _ ≤ f p t * ((w.map k).prod * iteratedCutoff g c w t) :=
          mul_le_mul_of_nonneg_left hh (hf₀ p List.mem_cons_self t ht)
        _ ≤ (k p * g p t) * ((w.map k).prod * iteratedCutoff g c w t) :=
          mul_le_mul_of_nonneg_right (hle p List.mem_cons_self t ht) (mul_nonneg hK hgn)
        _ = _ := by dsimp [outer]; ring
    have hgap (t : ℝ) (ht : t ∈ Icc a b) :
        outer f c t - outer f a t ≤ (k p * (w.map k).prod) * (outer g c t - outer g a t) := by
      have ht' := hsub ht
      have hsubt : Icc c t ⊆ Icc c d := Icc_subset_Icc_right ht'.2
      have hh := ih ht.1 le_rfl
        (fun q hq => (hcF q hq).mono hsubt) (fun q hq => (hcG q hq).mono hsubt)
        (fun q hq s hs => hposF q hq s (hsubt hs))
        (fun q hq s hs => hposG q hq s (hsubt hs))
        (fun q hq => hk q (List.mem_cons_of_mem _ hq))
        (fun q hq s hs => hle q (List.mem_cons_of_mem _ hq) s (hsubt hs))
      have ht₀ : 0 ≤ iteratedCutoff g c w t - iteratedCutoff g a w t := by
        apply sub_nonneg.mpr
        have hsuba : Icc a t ⊆ Icc c d := Icc_subset_Icc hca ht'.2
        simpa using iteratedCutoff_le_weighted hca ht.1 le_rfl w (fun _ => 1)
          (fun q hq => (hcG q hq).mono hsuba) (fun q hq => (hcG q hq).mono hsubt)
          (fun q hq s hs => hposG q hq s (hsuba hs))
          (fun q hq s hs => hposG q hq s (hsubt hs))
          (fun _ _ => zero_le_one) (fun _ _ _ _ => by rw [one_mul])
      calc
        _ = f p t * (iteratedCutoff f c w t - iteratedCutoff f a w t) := by dsimp [outer]; ring
        _ ≤ f p t * ((w.map k).prod * (iteratedCutoff g c w t - iteratedCutoff g a w t)) :=
          mul_le_mul_of_nonneg_left hh (hf₀ p List.mem_cons_self t ht')
        _ ≤ (k p * g p t) * ((w.map k).prod * (iteratedCutoff g c w t - iteratedCutoff g a w t)) :=
          mul_le_mul_of_nonneg_right (hle p List.mem_cons_self t ht') (mul_nonneg hK ht₀)
        _ = _ := by dsimp [outer]; ring
    change (∫ t in c..d, outer f c t) - (∫ t in a..b, outer f a t) ≤
      (k p * (w.map k).prod) * ((∫ t in c..d, outer g c t) - (∫ t in a..b, outer g a t))
    rw [split_cutoff_integral hca hab hbd hFc hFa, split_cutoff_integral hca hab hbd hGc hGa, mul_add, mul_add]
    have h₁ : Icc c a ⊆ Icc c d := Icc_subset_Icc_right (hab.trans hbd)
    have h₃ : Icc b d ⊆ Icc c d := Icc_subset_Icc_left (hca.trans hab)
    exact add_le_add (add_le_add (weighted_integral_mono hca (hFc.mono h₁) (hGc.mono h₁)
      (fun t ht => hon t (h₁ ht))) (weighted_integral_mono hab ((hFc.mono hsub).sub hFa)
        ((hGc.mono hsub).sub hGa) hgap))
      (weighted_integral_mono hbd (hFc.mono h₃) (hGc.mono h₃) (fun t ht => hon t (h₃ ht)))

theorem abs_cutoffIntegral_gap_le_weighted
    {f g : α → ℝ} {a b c d : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hd : d < 1)
    (w : List α) (k : α → ℝ)
    (hf : ∀ p ∈ w, f p ≤ 0 ∨ 1 ≤ f p) (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - f p)⁻¹| ≤ k p * |(t - g p)⁻¹|) :
    |cutoffIntegral c (w.map f) d| - |cutoffIntegral a (w.map f) b| ≤
      (w.map k).prod * (|cutoffIntegral c (w.map g) d| - |cutoffIntegral a (w.map g) b|) := by
  have ha := hc.trans_le hca
  have hb := hbd.trans_lt hd
  have hcd := hca.trans (hab.trans hbd)
  rw [abs_cutoffIntegral_eq ha hab hb w hf, abs_cutoffIntegral_eq ha hab hb w hg,
    abs_cutoffIntegral_eq hc hcd hd w hf, abs_cutoffIntegral_eq hc hcd hd w hg]
  have hcont {p : ℝ} (hp : p ≤ 0 ∨ 1 ≤ p) : ContinuousOn (fun t : ℝ => |(t - p)⁻¹|) (Icc c d) := by
    refine ((continuous_id.sub continuous_const).continuousOn.inv₀ ?_).abs
    intro t ht hn
    have he : t = p := sub_eq_zero.mp hn
    rcases hp with h | h <;> linarith [ht.1, ht.2]
  exact iteratedCutoff_gap_le_weighted hca hab hbd w k
    (fun p hp => hcont (hf p hp)) (fun p hp => hcont (hg p hp))
    (fun _ _ _ _ => abs_nonneg _) (fun _ _ _ _ => abs_nonneg _) hk
    (fun p hp t ht => hle p hp t ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩)

private theorem abs_cutoffIntegral_le_abs_limit {pole : α → ℝ} {w : List α} {v h : ℝ}
    (hv : Tendsto (fun s => cutoffIntegral s (w.map pole) (1 - s)) (𝓝[>] 0) (𝓝 v))
    (hh : h ∈ Ioo (0 : ℝ) (1 / 2)) (hp : ∀ p ∈ w, pole p ≤ 0 ∨ 1 ≤ pole p) :
    |cutoffIntegral h (w.map pole) (1 - h)| ≤ |v| := by
  apply ge_of_tendsto hv.abs
  filter_upwards [Ioo_mem_nhdsGT hh.1] with s hs
  simpa using abs_cutoffIntegral_le_weighted hs.1 hs.2.le
    (show h ≤ 1 - h by linarith [hh.2]) (by linarith [hs.2]) (by linarith [hs.1])
    w (fun _ => 1) hp hp (fun _ _ => zero_le_one) (fun _ _ _ _ => by rw [one_mul])

/-- The gap to the moving limit is bounded by the gap to a single
reference limit, with a product of the uniform letterwise constants. -/
theorem cutoffLimit_error_le_weighted
    {f g : α → ℝ} {w : List α} (k : α → ℝ) {v y h : ℝ}
    (hv : Tendsto (fun s => cutoffIntegral s (w.map f) (1 - s)) (𝓝[>] 0) (𝓝 v))
    (hy : Tendsto (fun s => cutoffIntegral s (w.map g) (1 - s)) (𝓝[>] 0) (𝓝 y))
    (hh : h ∈ Ioo (0 : ℝ) (1 / 2))
    (hf : ∀ p ∈ w, f p ≤ 0 ∨ 1 ≤ f p) (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p)
    (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - f p)⁻¹| ≤ k p * |(t - g p)⁻¹|) :
    |v - cutoffIntegral h (w.map f) (1 - h)| ≤
      (w.map k).prod * (|y| - |cutoffIntegral h (w.map g) (1 - h)|) := by
  have hmono := abs_cutoffIntegral_le_abs_limit hv hh hf
  let sign := (w.map (poleOrientation ∘ f)).prod
  have hv' : v = sign * |v| := limit_orientation w hv hf (fun _ _ => Iff.rfl)
  have he : cutoffIntegral h (w.map f) (1 - h) =
      sign * |cutoffIntegral h (w.map f) (1 - h)| := by
    have hab : h ≤ 1 - h := by linarith [hh.2]
    have hb : 1 - h < 1 := by linarith [hh.1]
    rw [abs_cutoffIntegral_eq hh.1 hab hb w hf]
    exact cutoffIntegral_orientation hh.1 hab hb w hf
  have hn : |sign| = 1 := abs_orientation_prod f w
  have habs : |v - cutoffIntegral h (w.map f) (1 - h)| =
      |v| - |cutoffIntegral h (w.map f) (1 - h)| := by
    conv_lhs =>
      congr
      congr
      · rw [hv']
      · rw [he]
    rw [← mul_sub, abs_mul, hn, abs_of_nonneg (sub_nonneg.mpr hmono), one_mul]
  rw [habs]
  apply le_of_tendsto_of_tendsto
    (hv.abs.sub_const _) ((hy.abs.sub_const _).const_mul ((w.map k).prod))
  filter_upwards [Ioo_mem_nhdsGT hh.1] with s hs
  exact abs_cutoffIntegral_gap_le_weighted hs.1 hs.2.le (by linarith [hh.2])
    (by linarith [hs.2]) (by linarith [hs.1]) w k hf hg hk hle

/-- Uniform letterwise domination by a fixed admissible reference gives
uniform convergence of all the moving cutoffs on the parameter set. -/
theorem tendstoUniformlyOn_cutoffLimit
    (f : ℝ → α → ℝ) (g : α → ℝ) (w : List α) (k : α → ℝ) (V : ℝ → ℝ) (y : ℝ)
    (s : Set ℝ)
    (hV : ∀ z ∈ s, Tendsto (fun h => cutoffIntegral h (w.map (f z)) (1 - h)) (𝓝[>] 0) (𝓝 (V z)))
    (hy : Tendsto (fun h => cutoffIntegral h (w.map g) (1 - h)) (𝓝[>] 0) (𝓝 y))
    (hf : ∀ z ∈ s, ∀ p ∈ w, f z p ≤ 0 ∨ 1 ≤ f z p)
    (hg : ∀ p ∈ w, g p ≤ 0 ∨ 1 ≤ g p) (hk : ∀ p ∈ w, 0 ≤ k p)
    (hle : ∀ z ∈ s, ∀ p ∈ w, ∀ t ∈ Ioo (0 : ℝ) 1, |(t - f z p)⁻¹| ≤ k p * |(t - g p)⁻¹|) :
    TendstoUniformlyOn (fun h z => cutoffIntegral h (w.map (f z)) (1 - h)) V (𝓝[>] 0) s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he := ((tendsto_const_nhds (x := |y|)).sub hy.abs).const_mul ((w.map k).prod)
  have h0 : Tendsto (fun h => (w.map k).prod * (|y| - |cutoffIntegral h (w.map g) (1 - h)|))
      (𝓝[>] 0) (𝓝 0) := by simpa only [sub_self, mul_zero] using he
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), h0.eventually_lt_const hε] with h hh hε'
  intro z hz
  have he' := cutoffLimit_error_le_weighted k (hV z hz) hy hh (hf z hz) hg hk (hle z hz)
  have hd : dist (V z) (cutoffIntegral h (w.map (f z)) (1 - h)) < ε := by
    rw [Real.dist_eq]
    exact he'.trans_lt hε'
  simpa [dist_comm] using hd

end

end EulerFibonacci
