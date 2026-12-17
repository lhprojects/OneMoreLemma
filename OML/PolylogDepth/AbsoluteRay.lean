module

public import OML.PolylogDepth.AbsoluteDecay
public import OML.PolylogDepth.RatiosIntegral

/-!
# Regularized integrals with a fixed interior base point

On either local ray the pulled-back form is constant in the logarithmic
parameter at a pole and decays exponentially everywhere else. Integration
preserves polynomial expansions with exponentially small errors.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Absolute
open Logarithms Asymptotics Filter Topology Set intervalIntegral Ratios.Shuffle
open scoped Interval
open MeasureTheory (volume)

variable {p : PathData} {u v x : ℝ} {w : Word} {a : Option Pole}

theorem allows_tail (hp : p.allows (a :: w)) : p.allows w :=
  fun _ h => hp _ (List.mem_cons_of_mem _ h)

theorem safe_of_mem (hp : p.allows w) (ha : a ∈ w) : Safe p (letterPole a) :=
  safe_of_allows (fun _ h => hp _ ((List.mem_singleton.mp h).symm ▸ ha))

theorem forms_of_allows (hp : p.allows w) (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    Forms p.γ u v w :=
  fun _ ha => (safe_of_mem hp ha).integrable hu hv

theorem raw_cont {γ : ℝ → ℂ} (h : Forms γ u v w) (hx : x ∈ [[u, v]]) :
    ContinuousOn (raw γ x w) [[u, v]] := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
    exact continuousOn_primitive_interval'
      ((h a List.mem_cons_self).mul_continuousOn
        (ih fun _ ha => h _ (List.mem_cons_of_mem _ ha))) hx

theorem raw_continuous (hp : p.allows w) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (raw p.γ u w) (Ioo (0 : ℝ) 1) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_between (lt_min hu.1 hx.1)
  obtain ⟨z, hxz, hz⟩ := exists_between (max_lt hu.2 hx.2)
  rw [lt_min_iff] at hxy
  rw [max_lt_iff] at hxz
  have hyz := hxy.2.trans hxz.2
  have hi := forms_of_allows hp (show y ∈ Ioo (0 : ℝ) 1 from ⟨hy, hyz.trans hz⟩)
    (show z ∈ Ioo (0 : ℝ) 1 from ⟨hy.trans hyz, hz⟩)
  have hc := raw_cont hi (show u ∈ [[y,z]] from mem_uIcc.mpr (.inl ⟨hxy.1.le, hxz.1.le⟩))
  rw [uIcc_of_le hyz.le] at hc
  exact (hc.continuousAt (Icc_mem_nhds hxy.2 hxz.2)).continuousWithinAt

theorem raw_integrable (hp : p.allows (a :: w)) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun t => form p (letterPole a) t * raw p.γ x w t) volume u v :=
  ((safe_of_mem hp List.mem_cons_self).integrable hu hv).mul_continuousOn
    ((raw_continuous (allows_tail hp) hx).mono (ordConnected_Ioo.uIcc_subset hu hv))

theorem raw_derivative (hp : p.allows (a :: w)) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) {r : ℂ} (hr : ∀ᶠ y in 𝓝 x, HasDerivAt p.γ r y) :
    HasDerivAt (raw p.γ u (a :: w)) (r / (p.γ x - letterPole a) * raw p.γ u w x) x := by
  have ha := safe_of_mem hp List.mem_cons_self
  let T := Ioo (0 : ℝ) 1 ∩ interior {y | HasDerivAt p.γ r y}
  have ho : IsOpen T := isOpen_Ioo.inter isOpen_interior
  have hxt : x ∈ T := ⟨hx, mem_interior_iff_mem_nhds.mpr hr⟩
  let f (t : ℝ) := form p (letterPole a) t * raw p.γ u w t
  have hc : ∀ y ∈ T, ContinuousAt f y := by
    intro y hy
    have hh : ContinuousAt (deriv p.γ) y := by
      apply (continuousAt_const (y := r)).congr
      filter_upwards [ho.mem_nhds hy] with z hz
      have hz' : z ∈ {y | HasDerivAt p.γ r y} := interior_subset hz.2
      exact (show HasDerivAt p.γ r z from hz').deriv.symm
    have hcy := Ioo_mem_nhds hy.1.1 hy.1.2
    exact (hh.div (((path_continuous p).continuousAt
      (Icc_mem_nhds hy.1.1 hy.1.2)).sub continuousAt_const)
      (sub_ne_zero.mpr (ha y hy.1))).mul
        ((raw_continuous (allows_tail hp) hu).continuousAt hcy)
  have h := integral_hasDerivAt_right (raw_integrable hp hu hx hu)
    (ContinuousAt.stronglyMeasurableAtFilter ho hc x hxt) (hc x hxt)
  simpa only [raw, form, hr.self_of_nhds.deriv] using h

def Ray (p : PathData) (ρ : ℝ → ℝ) (b c : ℂ) : Prop :=
  c ≠ 0 ∧ ∀ᶠ t : ℝ in atTop, ρ t ∈ Ioo (0 : ℝ) 1 ∧
    p.γ (ρ t) = b + (Real.exp (-t) : ℂ) * c ∧
    ∃ (d : ℝ) (r : ℂ), HasDerivAt ρ d t ∧ (∀ᶠ y in 𝓝 (ρ t), HasDerivAt p.γ r y) ∧
      (d : ℂ) * r = -(Real.exp (-t) : ℂ) * c

theorem source_ray (p : PathData) : Ray p (fun t => Real.exp (-t)) 0 1 := by
  refine ⟨one_ne_zero, ?_⟩
  filter_upwards [near_source, decay_positive.eventually (eventually_eventually_nhdsWithin.mpr
    p.initial)] with t ht he
  have hh : ∀ᶠ x in 𝓝 (Real.exp (-t)), p.γ x = (x : ℂ) := by
    rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht.1)] at he
  refine ⟨ht, by simpa using hh.self_of_nhds, -Real.exp (-t), 1, ?_, ?_, by simp⟩
  · simpa using (hasDerivAt_id' t).neg.exp
  filter_upwards [eventually_eventually_nhds.mpr hh] with y hy
  exact (by simpa using (hasDerivAt_id' y).ofReal_comp :
    HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y).congr_of_eventuallyEq hy

theorem target_ray (p : PathData) (hp : p.puncture) :
    Ray p (fun t => 1 - Real.exp (-t)) p.b (letterPole (some p.v)) := by
  have hv : letterPole (some p.v) ≠ 0 := by
    intro h
    exact p.v.ne_zero (Subtype.ext h)
  refine ⟨hv, ?_⟩
  filter_upwards [near_target, near_source, decay_positive.eventually
    (eventually_eventually_nhdsWithin.mpr (p.terminal hp))] with t ht h0 he
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds h0.1)] at he
  let c := letterPole (some p.v)
  refine ⟨ht, he.self_of_nhds, Real.exp (-t), -c, ?_, ?_, by simp [c]⟩
  · simpa using (hasDerivAt_id' t).neg.exp.const_sub 1
  have hh : ∀ᶠ y in 𝓝 (1 - Real.exp (-t)), p.γ y = (p.b : ℂ) + ((1-y : ℝ) : ℂ)*c := by
    have h : Tendsto (fun y : ℝ => 1-y) (𝓝 (1-Real.exp (-t))) (𝓝 (Real.exp (-t))) :=
      (continuous_const.sub continuous_id).tendsto' _ _ (by simp)
    filter_upwards [h.eventually he] with y hy
    simpa [c] using hy
  filter_upwards [eventually_eventually_nhds.mpr hh] with y hy
  have h := ((((hasDerivAt_id' y).const_sub 1).ofReal_comp).mul_const c).const_add (p.b : ℂ)
  exact (by simpa using h : HasDerivAt (fun x : ℝ => (p.b : ℂ) + ((1-x : ℝ) : ℂ)*c)
    (-c) y).congr_of_eventuallyEq hy

def pull (b c a : ℂ) (t : ℝ) : ℂ :=
  -(Real.exp (-t) : ℂ) * c / (b + (Real.exp (-t) : ℂ) * c - a)

theorem pull_accurate (b c a : ℂ) (hc : c ≠ 0) : ∃ z, Accurate (pull b c a) z := by
  by_cases he : b = a
  · subst a
    refine ⟨-1, (Accurate.const (-1)).congr (.of_forall fun t => ?_)⟩
    simp [pull, neg_mul, hc]
  have ht : Tendsto (fun t : ℝ => (Real.exp (-t) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      Real.tendsto_exp_neg_atTop_nhds_zero
  have hd : Tendsto (fun t : ℝ => (b + (Real.exp (-t) : ℂ)*c - a)⁻¹) atTop (𝓝 (b-a)⁻¹) := by
    apply Tendsto.inv₀ _ (sub_ne_zero.mpr he)
    simpa using ((ht.mul_const c).const_add b).sub_const a
  have hb : (fun t : ℝ => (Real.exp (-t) : ℂ)) =O[atTop] fun t => Real.exp (-(1*t)) :=
    isBigO_of_le _ (by intro t; simp only [one_mul, Complex.norm_real, le_refl])
  refine ⟨0, 0, by simp, 1, zero_lt_one, ?_⟩
  have hh := (hb.const_mul_left (-c)).mul (hd.isBigO_one ℝ)
  simpa only [pull, Polynomial.eval_zero, sub_zero, div_eq_mul_inv, mul_one, neg_mul, mul_comm c] using hh

theorem raw_accurate_from (hu : u ∈ Ioo (0 : ℝ) 1) (hp : p.allows w) {ρ : ℝ → ℝ} {b c : ℂ} (hr : Ray p ρ b c) :
    ∃ z, Accurate (fun t => raw p.γ u w (ρ t)) z := by
  induction w with
  | nil => exact ⟨1, Accurate.const 1⟩
  | cons a w ih =>
    obtain ⟨z, hz⟩ := ih (allows_tail hp)
    obtain ⟨y, hy⟩ := pull_accurate b c (letterPole a) hr.1
    apply (hy.mul hz).primitive
    filter_upwards [hr.2] with t ht
    obtain ⟨hx, he, d, r, hd, hs, hd'⟩ := ht
    have hh := (raw_derivative hp hu hx hs).scomp t hd
    rw [Complex.real_smul, he, ← mul_assoc, ← mul_div_assoc, hd'] at hh
    exact hh

theorem raw_accurate (hp : p.allows w) {ρ : ℝ → ℝ} {b c : ℂ} (hr : Ray p ρ b c) :
    ∃ z, Accurate (fun t => raw p.γ (1/2) w (ρ t)) z :=
  raw_accurate_from half_interior hp hr

theorem forms_ordinary (hu : u ∈ Ioo (0 : ℝ) 1) (hp : p.allows w) (h : ¬p.puncture) :
    Forms p.γ u 1 w := by
  intro a ha
  apply form_integrable
  · rw [uIcc_of_le hu.2.le]
    exact Icc_subset_Icc hu.1.le le_rfl
  intro x hx
  rw [uIcc_of_le hu.2.le] at hx
  rcases hx.2.eq_or_lt with rfl | hx'
  · rw [p.target]
    intro he
    cases a with
    | none => exact h (.inl (Subtype.ext he))
    | some a => exact h (.inr ⟨a, hp _ ha, Subtype.ext he.symm⟩)
  exact safe_of_mem hp ha x ⟨hu.1.trans_le hx.1, hx'⟩

theorem raw_ordinary_from (hu : u ∈ Ioo (0 : ℝ) 1) (hp : p.allows w) (h : ¬p.puncture) :
    Tendsto (fun t => raw p.γ u w (1 - Real.exp (-t))) atTop
      (𝓝 (raw p.γ u w 1)) := by
  have hf := forms_ordinary hu hp h
  apply (raw_cont hf left_mem_uIcc 1 right_mem_uIcc).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1, ?_⟩
  filter_upwards [near_target,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr hu.2)] with t ht he
  exact mem_uIcc.mpr (.inl ⟨by linarith, ht.2.le⟩)

theorem raw_ordinary (hp : p.allows w) (h : ¬p.puncture) :
    Tendsto (fun t => raw p.γ (1/2) w (1 - Real.exp (-t))) atTop
      (𝓝 (raw p.γ (1/2) w 1)) := raw_ordinary_from half_interior hp h

end PolylogDepth.Absolute
