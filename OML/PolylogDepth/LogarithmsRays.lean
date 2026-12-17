module

public import OML.PolylogDepth.LogarithmsIntegral
public import Mathlib.Topology.Separation.Lemmas

/-!
# Endpoint behavior of a logarithmic primitive

The primitive is based at the fixed interior point 1/2. At a regular
endpoint it extends continuously. At a pole its restriction to the
normalized local ray is exactly c − t for ε = exp(−t) small enough.
This works for any winding of the path.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Logarithms

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
variable {p : PathData} {u v : ℝ} {a : ℂ}

/-- Avoidance for the particular form under consideration. -/
def Safe (p : PathData) (a : ℂ) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, p.γ t ≠ a

def lift (p : PathData) (a : ℂ) : ℝ → ℂ := primitive p a (1/2)

theorem half_interior : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num

theorem Safe.integrable (h : Safe p a) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) : IntervalIntegrable (form p a) volume u v := by
  have hs := ordConnected_Ioo.uIcc_subset hu hv
  exact form_integrable (hs.trans Ioo_subset_Icc_self) (fun x hx => h _ (hs hx))

theorem Safe.primitive_eq (h : Safe p a) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) : primitive p a u v = lift p a v - lift p a u := by
  apply eq_sub_of_add_eq'
  exact integral_add_adjacent_intervals (h.integrable half_interior hu) (h.integrable hu hv)

theorem Safe.continuous (h : Safe p a) : ContinuousOn (lift p a) (Ioo (0 : ℝ) 1) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_between (lt_min half_interior.1 hx.1)
  obtain ⟨z, hxz, hz⟩ := exists_between (max_lt half_interior.2 hx.2)
  rw [lt_min_iff] at hxy
  rw [max_lt_iff] at hxz
  have hyz := hxy.2.trans hxz.2
  have hi := h.integrable (show y ∈ Ioo (0 : ℝ) 1 from ⟨hy, hyz.trans hz⟩)
    (show z ∈ Ioo (0 : ℝ) 1 from ⟨hy.trans hyz, hz⟩)
  have hc : ContinuousOn (lift p a) [[y,z]] :=
    continuousOn_primitive_interval' hi (mem_uIcc.mpr (.inl ⟨hxy.1.le, hxz.1.le⟩))
  rw [uIcc_of_le hyz.le] at hc
  exact (hc.continuousAt (Icc_mem_nhds hxy.2 hxz.2)).continuousWithinAt

theorem Safe.exp_lift (h : Safe p a) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Complex.exp (lift p a u) = (p.γ u - a) / (p.γ (1/2) - a) := by
  have hs := ordConnected_Ioo.uIcc_subset half_interior hu
  exact exp_primitive (hs.trans Ioo_subset_Icc_self) (fun x hx => h _ (hs hx))

/-- A continuous choice of a logarithm of a fixed nonzero number is
constant on an interval, since the fiber is countable. -/
private theorem eventually_constant_of_exp {f : ℝ → ℂ} {b : ℂ} (T : ℝ)
    (hc : ContinuousOn f (Ici T)) (he : ∀ t ≥ T, Complex.exp (f t) = b) :
    ∃ c, Complex.exp c = b ∧ ∀ᶠ t in atTop, f t = c := by
  have hcount : (f '' Ici T).Countable := by
    refine (Set.countable_range (fun j : ℤ =>
      f T + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).mono ?_
    rintro z ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ :=
      Complex.exp_eq_exp_iff_exists_int.mp ((he _ hu).trans (he T le_rfl).symm)
    exact ⟨j, hj.symm⟩
  have hs := hcount.isTotallyDisconnected _ (Set.Subset.refl _)
    (isPreconnected_Ici.image f hc)
  refine ⟨f T, he _ le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  exact hs ⟨t, ht, rfl⟩ ⟨T, mem_Ici.mpr le_rfl, rfl⟩

/-- At the pole the parameter ε specifies the tangent, so exponentiating
the primitive plus t removes all dependence on ε. -/
theorem Safe.on_ray (h : Safe p a) {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hi : ∀ᶠ t in atTop, ρ t ∈ Ioo (0 : ℝ) 1) {r : ℂ}
    (hr : ∀ᶠ t in atTop, p.γ (ρ t) - a = (Real.exp (-t) : ℂ) * r) :
    ∃ c, Complex.exp c = r / (p.γ (1/2) - a) ∧
      ∀ᶠ t : ℝ in atTop, lift p a (ρ t) = c - t := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hi.and hr)
  have hcont : ContinuousOn (fun t : ℝ => lift p a (ρ t) + t) (Ici T) :=
    (h.continuous.comp hc.continuousOn (fun t ht => (hT t ht).1)).add
      Complex.continuous_ofReal.continuousOn
  have he (t : ℝ) (ht : T ≤ t) :
      Complex.exp (lift p a (ρ t) + t) = r / (p.γ (1/2) - a) := by
    rw [Complex.exp_add, h.exp_lift (hT t ht).1, (hT t ht).2, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.exp_neg, div_mul_eq_mul_div, mul_right_comm,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  obtain ⟨c, hc', hc''⟩ := eventually_constant_of_exp T hcont he
  exact ⟨c, hc', hc''.mono fun _ ht => eq_sub_of_add_eq ht⟩

theorem decay_positive : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
    Eventually.of_forall fun _ => Real.exp_pos _⟩

theorem near_source : ∀ᶠ t : ℝ in atTop, Real.exp (-t) ∈ Ioo (0 : ℝ) 1 :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ h =>
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)⟩

theorem near_target : ∀ᶠ t : ℝ in atTop, 1 - Real.exp (-t) ∈ Ioo (0 : ℝ) 1 :=
  near_source.mono fun _ h => ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩

/-- The factor left after removing the initial logarithm. -/
def initialFactor (a : ℂ) : ℂ := if a = 0 then 1 else -a

/-- The corresponding factor at the target, either the actual difference
or the tangent scalar when that difference vanishes. -/
def terminalFactor (p : PathData) (a : ℂ) : ℂ :=
  if (p.b : ℂ) = a then letterPole (some p.v) else (p.b : ℂ) - a

def RayExpansion (f : ℝ → ℂ) (c : ℂ) : Prop :=
  Tendsto f atTop (𝓝 c) ∨ ∀ᶠ t : ℝ in atTop, f t = c - t

theorem Safe.at_source (h : Safe p a) :
    ∃ c, Complex.exp c = initialFactor a / (p.γ (1/2) - a) ∧
      RayExpansion (fun t => lift p a (Real.exp (-t))) c := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨c, hc, he⟩ := h.on_ray (ρ := fun t => Real.exp (-t)) (r := 1)
      (by fun_prop) near_source (by
        filter_upwards [decay_positive.eventually p.initial] with t ht
        simpa using ht)
    exact ⟨c, by simpa [initialFactor] using hc, .inr he⟩
  have hs : [[(1/2 : ℝ), 0]] ⊆ Icc (0 : ℝ) 1 :=
    ordConnected_Icc.uIcc_subset (mem_Icc_of_Ioo half_interior) (left_mem_Icc.mpr zero_le_one)
  have hav : ∀ x ∈ [[(1/2 : ℝ), 0]], p.γ x ≠ a := by
    intro x hx
    by_cases hz : x = 0
    · simpa [hz, p.source] using Ne.symm ha
    rw [uIcc_comm, uIcc_of_le half_interior.1.le] at hx
    exact h x ⟨lt_of_le_of_ne hx.1 (Ne.symm hz), hx.2.trans_lt half_interior.2⟩
  refine ⟨lift p a 0, ?_, .inl ?_⟩
  · simpa [lift, p.source, initialFactor, ha] using exp_primitive hs hav
  have he := (primitive_continuous (form_integrable hs hav)) 0 right_mem_uIcc
  apply he.tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero, ?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const half_interior.1]
    with t ht
  exact mem_uIcc.mpr (.inr ⟨(Real.exp_pos _).le, ht.le⟩)

theorem Safe.at_target (h : Safe p a) (hp : (p.b : ℂ) = a → p.puncture) :
    ∃ c, Complex.exp c = terminalFactor p a / (p.γ (1/2) - a) ∧
      RayExpansion (fun t => lift p a (1 - Real.exp (-t))) c ∧
      (¬p.puncture → Tendsto (fun t => lift p a (1 - Real.exp (-t))) atTop (𝓝 c)) := by
  by_cases ha : (p.b : ℂ) = a
  · obtain ⟨c, hc, he⟩ := h.on_ray (ρ := fun t => 1 - Real.exp (-t))
      (r := letterPole (some p.v)) (by fun_prop) near_target (by
        filter_upwards [decay_positive.eventually (p.terminal (hp ha))] with t ht
        rw [ht, ha, add_sub_cancel_left])
    exact ⟨c, by simpa [terminalFactor, ha] using hc, .inr he, fun hnp => (hnp (hp ha)).elim⟩
  have hs : [[(1/2 : ℝ), 1]] ⊆ Icc (0 : ℝ) 1 :=
    ordConnected_Icc.uIcc_subset (mem_Icc_of_Ioo half_interior) (right_mem_Icc.mpr zero_le_one)
  have hav : ∀ x ∈ [[(1/2 : ℝ), 1]], p.γ x ≠ a := by
    intro x hx
    by_cases hz : x = 1
    · simpa [hz, p.target] using ha
    rw [uIcc_of_le half_interior.2.le] at hx
    exact h x ⟨half_interior.1.trans_le hx.1, lt_of_le_of_ne hx.2 hz⟩
  have he := (primitive_continuous (form_integrable hs hav)) 1 right_mem_uIcc
  have ht : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have hc : Tendsto (fun t => lift p a (1 - Real.exp (-t))) atTop (𝓝 (lift p a 1)) := by
    apply he.tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [ht.eventually_const_lt half_interior.2] with t ht'
    exact mem_uIcc.mpr (.inl ⟨ht'.le, sub_le_self _ (Real.exp_pos _).le⟩)
  refine ⟨lift p a 1, ?_, .inl hc, fun _ => hc⟩
  simpa [lift, p.target, terminalFactor, ha] using exp_primitive hs hav

end PolylogDepth.Logarithms
