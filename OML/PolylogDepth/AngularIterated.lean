module

public import OML.PolylogDepth.AngularExpansion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Telescoping the iterated integrals in Appendix B

The estimates use integrable one-forms and allow both orientations.
In particular they apply to the interval from 1/√t down to zero.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set intervalIntegral
open MeasureTheory (volume)
open scoped Interval

variable {ι : Type*}

def iter (ω : ι → ℝ → ℂ) (a : ℝ) : List ι → ℝ → ℂ
  | [], _ => 1
  | i :: w, b => ∫ x in a..b, ω i x * iter ω a w x

theorem iter_raw (γ : ℝ → ℂ) (w : Word) (a b : ℝ) :
    iter (fun i x => deriv γ x / (γ x - letterPole i)) a w b = raw γ a w b := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => simp only [iter, raw, ih]

def mass (f : ℝ → ℂ) (a b : ℝ) : ℝ := ∫ u in min a b..max a b, ‖f u‖

variable {a b x M E : ℝ} {w : List ι} {f g : ℝ → ℂ} {ω η : ι → ℝ → ℂ}

theorem mass_of_le (h : a ≤ b) : mass f a b = ∫ u in a..b, ‖f u‖ := by
  simp [mass, min_eq_left h, max_eq_right h]

theorem mass_rev (f : ℝ → ℂ) (a b : ℝ) : mass f a b = mass f b a := by
  rw [mass, mass, min_comm, max_comm]

theorem mass_nonneg (f : ℝ → ℂ) (a b : ℝ) : 0 ≤ mass f a b :=
  integral_nonneg (min_le_max ..) fun _ _ => norm_nonneg _

theorem mass_mono (hf : IntervalIntegrable f volume a b) (hx : x ∈ [[a,b]]) :
    mass f a x ≤ mass f a b := by
  have h := uIcc_subset_uIcc_iff_le.mp (uIcc_subset_uIcc_left hx)
  exact integral_mono_interval h.1 (min_le_max ..) h.2
    (Eventually.of_forall fun _ => norm_nonneg _)
    (hf.norm.mono_set (by rw [uIcc_of_le (min_le_max ..)]; exact Subset.rfl))

theorem norm_integral_le_mass (f : ℝ → ℂ) (a b : ℝ) :
    ‖∫ u in a..b, f u‖ ≤ mass f a b := by
  rcases le_total a b with h | h
  · rw [mass_of_le h]
    exact norm_integral_le_integral_norm h
  rw [mass_rev, mass_of_le h, integral_symm, norm_neg]
  exact norm_integral_le_integral_norm h

theorem weighted_integral_bound (hf : IntervalIntegrable f volume a b)
    (hg : ContinuousOn g [[a,b]]) (hM : ∀ u ∈ [[a,b]], ‖g u‖ ≤ M) :
    ‖∫ u in a..b, f u * g u‖ ≤ mass f a b * M := by
  refine (norm_integral_le_mass _ _ _).trans ?_
  unfold mass
  rw [← integral_mul_const]
  have hs : [[min a b, max a b]] ⊆ [[a,b]] := by
    rw [uIcc_of_le (min_le_max ..)]
    exact Subset.rfl
  exact integral_mono_on (min_le_max ..) (((hf.mul_continuousOn hg).norm).mono_set hs)
    ((hf.norm.mul_const M).mono_set hs)
    (fun u hu => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hM _ hu) (norm_nonneg _)))

theorem iter_continuous (hi : ∀ i ∈ w, IntervalIntegrable (ω i) volume a b) :
    ContinuousOn (iter ω a w) [[a,b]] := by
  induction w with
  | nil => exact continuousOn_const
  | cons i w ih =>
    exact continuousOn_primitive_interval'
      ((hi i List.mem_cons_self).mul_continuousOn
        (ih fun j hj => hi j (List.mem_cons_of_mem _ hj))) left_mem_uIcc

theorem iter_bound (hM : 0 ≤ M) (hi : ∀ i ∈ w, IntervalIntegrable (ω i) volume a b)
    (hm : ∀ i ∈ w, mass (ω i) a b ≤ M) : ‖iter ω a w b‖ ≤ M ^ w.length := by
  induction w generalizing b with
  | nil => simp [iter]
  | cons i w ih =>
    have h₁ (j) (hj : j ∈ w) := hi j (List.mem_cons_of_mem i hj)
    rw [iter, List.length_cons, pow_succ']
    refine (weighted_integral_bound (hi i List.mem_cons_self) (iter_continuous h₁) ?_).trans
      (mul_le_mul_of_nonneg_right (hm i List.mem_cons_self) (pow_nonneg hM _))
    exact fun u hu => ih (fun j hj => (h₁ j hj).mono_set (uIcc_subset_uIcc_left hu))
      fun j hj => (mass_mono (h₁ j hj) hu).trans (hm j (List.mem_cons_of_mem i hj))

/-- Each of the length-many error terms has one error norm and the
remaining factors contribute their individual L¹ norms. -/
theorem iter_error (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hi : ∀ i ∈ w, IntervalIntegrable (ω i) volume a b)
    (hj : ∀ i ∈ w, IntervalIntegrable (η i) volume a b)
    (hm : ∀ i ∈ w, mass (ω i) a b ≤ M)
    (hn : ∀ i ∈ w, mass (η i) a b ≤ M)
    (he : ∀ i ∈ w, mass (ω i - η i) a b ≤ E) :
    ‖iter ω a w b - iter η a w b‖ ≤ (w.length : ℝ) * E * M ^ (w.length - 1) := by
  induction w generalizing b with
  | nil => simp [iter]
  | cons i w ih =>
    have hi' (j) (hj : j ∈ w) := hi j (List.mem_cons_of_mem i hj)
    have hj' (j) (hk : j ∈ w) := hj j (List.mem_cons_of_mem i hk)
    have hω := iter_continuous hi'
    have hη := iter_continuous hj'
    have h₁ := hi i List.mem_cons_self
    have h₂ := hj i List.mem_cons_self
    have hp : ‖iter ω a (i :: w) b - iter η a (i :: w) b‖ ≤
        ‖∫ u in a..b, (ω i - η i) u * iter ω a w u‖ +
        ‖∫ u in a..b, η i u * (iter ω a w - iter η a w) u‖ := by
      rw [iter, iter, ← integral_sub (h₁.mul_continuousOn hω) (h₂.mul_continuousOn hη)]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      erw [← integral_add ((h₁.sub h₂).mul_continuousOn hω)
        (h₂.mul_continuousOn (hω.sub hη))]
      congr 1
      apply integral_congr
      intro u _
      simp only [Pi.sub_apply]
      ring
    have h₃ (u) (hu : u ∈ [[a,b]]) : ‖iter ω a w u‖ ≤ M ^ w.length :=
      iter_bound hM (fun j hk => (hi' j hk).mono_set (uIcc_subset_uIcc_left hu))
        fun j hk => (mass_mono (hi' j hk) hu).trans (hm j (List.mem_cons_of_mem _ hk))
    have h₄ (u) (hu : u ∈ [[a,b]]) : ‖(iter ω a w - iter η a w) u‖ ≤
        (w.length : ℝ) * E * M ^ (w.length - 1) :=
      ih (fun j hk => (hi' j hk).mono_set (uIcc_subset_uIcc_left hu))
        (fun j hk => (hj' j hk).mono_set (uIcc_subset_uIcc_left hu))
        (fun j hk => (mass_mono (hi' j hk) hu).trans (hm j (List.mem_cons_of_mem _ hk)))
        (fun j hk => (mass_mono (hj' j hk) hu).trans (hn j (List.mem_cons_of_mem _ hk)))
        fun j hk => (mass_mono ((hi' j hk).sub (hj' j hk)) hu).trans
          (he j (List.mem_cons_of_mem _ hk))
    refine hp.trans ((add_le_add
      ((weighted_integral_bound (h₁.sub h₂) hω h₃).trans
        (mul_le_mul_of_nonneg_right (he i List.mem_cons_self) (pow_nonneg hM _)))
      ((weighted_integral_bound h₂ (hω.sub hη) h₄).trans
        (mul_le_mul_of_nonneg_right (hn i List.mem_cons_self) (by positivity)))).trans ?_)
    cases w <;> simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, pow_succ] <;> ring_nf <;> simp

/-- Uniform integrability and the two different scales occurring in
the angular error estimate. -/
structure Bounds (a b : ℝ) (f g : ℝ → ℂ) (M E : ℝ) : Prop where
  left : IntervalIntegrable f volume a b
  right : IntervalIntegrable g volume a b
  left_mass : mass f a b ≤ M
  right_mass : mass g a b ≤ M
  error : mass (f - g) a b ≤ E

theorem Bounds.mono {M' E' : ℝ} (h : Bounds a b f g M E) (hm : M ≤ M') (he : E ≤ E') :
    Bounds a b f g M' E' :=
  ⟨h.left, h.right, h.left_mass.trans hm, h.right_mass.trans hm, h.error.trans he⟩

theorem Bounds.rev (h : Bounds a b f g M E) : Bounds b a f g M E :=
  ⟨h.left.symm, h.right.symm, by rw [mass_rev]; exact h.left_mass,
    by rw [mass_rev]; exact h.right_mass, by rw [mass_rev]; exact h.error⟩

variable {α β : ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {Ω Η : ℝ → ι → ℝ → ℂ}

def Approx (α β : ℝ → ℝ) (F G : ℝ → ℝ → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0,
    Bounds (α t) (β t) (F t) (G t) (K * growth t) (K * Real.sqrt t)

theorem Approx.rev (h : Approx α β F G) : Approx β α F G := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, h.mono fun _ ht => ht.rev⟩

theorem uniform_bounds (h : ∀ i ∈ w, Approx α β (fun t => Ω t i) (fun t => Η t i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] 0, ∀ i ∈ w,
      Bounds (α t) (β t) (Ω t i) (Η t i) (K * growth t) (K * Real.sqrt t) := by
  induction w with
  | nil => exact ⟨0, le_rfl, Eventually.of_forall fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons i w ih =>
    obtain ⟨x, hx, hi⟩ := h i List.mem_cons_self
    obtain ⟨y, _, hw⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨max x y, hx.trans (le_max_left ..), ?_⟩
    filter_upwards [hi, hw] with t ht hu j hj
    have hg : 0 ≤ growth t := by unfold growth; positivity
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ht.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hg)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
    exact (hu j hj).mono (mul_le_mul_of_nonneg_right (le_max_right ..) hg)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))

/-- The telescoping error has precisely the form allowed in (angle). -/
theorem iter_approx (h : ∀ i ∈ w, Approx α β (fun t => Ω t i) (fun t => Η t i)) :
    LogBound Real.sqrt (fun t => iter (Ω t) (α t) w (β t) - iter (Η t) (α t) w (β t)) := by
  obtain ⟨K, hK, hk⟩ := uniform_bounds h
  refine ⟨w.length - 1, IsBigO.of_bound (w.length * K * K ^ (w.length - 1)) ?_⟩
  filter_upwards [hk] with t ht
  have hg : 0 ≤ growth t := by unfold growth; positivity
  refine (iter_error (M := K * growth t) (E := K * Real.sqrt t)
    (by positivity) (by positivity) (fun i hi => (ht i hi).left)
    (fun i hi => (ht i hi).right) (fun i hi => (ht i hi).left_mass)
    (fun i hi => (ht i hi).right_mass) (fun i hi => (ht i hi).error)).trans ?_
  rw [Real.norm_of_nonneg (by positivity), mul_pow]
  exact le_of_eq (by ring)

theorem Expansion.of_error {P : Polynomial ℂ} (hg : Expansion g P)
    (he : LogBound Real.sqrt (fun t => f t - g t)) : Expansion f P := by
  refine (he.add hg).congr (Eventually.of_forall fun t => ?_)
  exact sub_add_sub_cancel _ _ _

theorem iter_expansion {P : Polynomial ℂ}
    (h : ∀ i ∈ w, Approx α β (fun t => Ω t i) (fun t => Η t i))
    (hP : Expansion (fun t => iter (Η t) (α t) w (β t)) P) :
    Expansion (fun t => iter (Ω t) (α t) w (β t)) P :=
  hP.of_error (iter_approx h)

end PolylogDepth.Angular
