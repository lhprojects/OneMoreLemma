module

public import OML.PolylogDepth.AngularExpansion
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.Separation.Lemmas

/-!
# Moving arguments and poles in Appendix B

A single angle is used for all variables. Products of subsets and their
reciprocals retain integer speeds, and all poles colliding with the
positive ray approach it from the same side.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Filter Finset Topology Polynomial

variable {ι κ : Type*} {d : ℕ}

def phase (c : ℤ) (t : ℝ) : ℂ := Complex.exp (↑((c : ℝ) * t) * Complex.I)

def deform (z : ℂ) (c : ℤ) (t : ℝ) : ℂ := z * phase c t

def SameSign (c : ι → ℤ) : Prop := (∀ i, 0 < c i) ∨ ∀ i, c i < 0

def speed (c : Fin d → ℤ) (i : Fin d) : ℤ := ∑ j ∈ Iic i, c j

theorem SameSign.sums {c : ι → ℤ} (hc : SameSign c) (S : κ → Finset ι)
    (hs : ∀ i, (S i).Nonempty) : SameSign fun i => ∑ j ∈ S i, c j := by
  rcases hc with h | h
  · exact .inl fun i => Finset.sum_pos (fun j _ => h j) (hs i)
  · exact .inr fun i => Finset.sum_neg (fun j _ => h j) (hs i)

theorem SameSign.neg {c : ι → ℤ} (hc : SameSign c) : SameSign (-c) := by
  rcases hc with h | h
  · exact .inr fun i => neg_lt_zero.mpr (h i)
  · exact .inl fun i => neg_pos.mpr (h i)

theorem SameSign.ne_zero {c : ι → ℤ} (hc : SameSign c) (i : ι) : c i ≠ 0 :=
  hc.elim (fun h => (h i).ne') (fun h => (h i).ne)

theorem SameSign.prefix {c : Fin d → ℤ} (hc : SameSign c) : SameSign (speed c) :=
  hc.sums Iic fun _ => nonempty_Iic

@[simp] theorem norm_phase (c : ℤ) (t : ℝ) : ‖phase c t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem norm_deform (z : ℂ) (c : ℤ) (t : ℝ) : ‖deform z c t‖ = ‖z‖ := by
  simp [deform]

theorem tendsto_deform (z : ℂ) (c : ℤ) : Tendsto (deform z c) (𝓝[>] 0) (𝓝 z) :=
  ((show Continuous (deform z c) by unfold deform phase; fun_prop).tendsto' 0 z
    (by simp [deform, phase])).mono_left nhdsWithin_le_nhds

theorem deform_mul (z w : ℂ) (c e : ℤ) (t : ℝ) :
    deform z c t * deform w e t = deform (z*w) (c+e) t := by
  simp only [deform, phase, Int.cast_add, add_mul, Complex.ofReal_add, Complex.exp_add]
  ring

theorem deform_inv (z : ℂ) (c : ℤ) (t : ℝ) :
    (deform z c t)⁻¹ = deform z⁻¹ (-c) t := by
  simp [deform, phase, Complex.exp_neg, mul_comm]

theorem prod_deform (z : ι → ℂ) (c : ι → ℤ) (S : Finset ι) (t : ℝ) :
    ∏ j ∈ S, deform (z j) (c j) t = deform (∏ j ∈ S, z j) (∑ j ∈ S, c j) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [deform, phase]
  | @insert i S hi ih => rw [prod_insert hi, ih, prod_insert hi, sum_insert hi, deform_mul]

theorem prod_deform_one (z : ι → ℂ) (S : Finset ι) (t : ℝ) :
    ∏ j ∈ S, deform (z j) 1 t = deform (∏ j ∈ S, z j) S.card t := by
  simpa using prod_deform z (fun _ => 1) S t

theorem moving_pole (z : Fin d → ℂ) (c : Fin d → ℤ) (i : Fin d) (t : ℝ) :
    (prefixProduct (fun j => deform (z j) (c j) t) i)⁻¹ =
      deform (prefixProduct z i)⁻¹ (-speed c i) t := by
  rw [prefixProduct, prod_deform, deform_inv]
  rfl

theorem radial_deform_iff (z : Fin d → ℂ) (c : Fin d → ℤ) (t : ℝ) :
    radial (fun j => deform (z j) (c j) t) ↔ radial z := by
  simp only [radial, prefixProduct, prod_deform, norm_deform]

private theorem angle_limit (c : ℤ) :
    Tendsto (fun t : ℝ => (c : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mul_zero] using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c : ℝ)

theorem phase_im_pos {c : ℤ} (hc : 0 < c) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (phase c t).im := by
  filter_upwards [self_mem_nhdsWithin, (angle_limit c).eventually_lt_const Real.pi_pos]
    with t ht ht'
  rw [phase, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hc) ht) ht'

theorem phase_im_neg {c : ℤ} (hc : c < 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, (phase c t).im < 0 := by
  filter_upwards [self_mem_nhdsWithin, (angle_limit c).eventually_const_lt
    (neg_lt_zero.mpr Real.pi_pos)] with t ht ht'
  rw [phase, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos (by exact_mod_cast hc) ht) ht'

/-- The assertion holds simultaneously at every positive real collision. -/
theorem SameSign.same_side {c : Fin d → ℤ} (hc : SameSign c) :
    (∀ᶠ t in 𝓝[>] 0, ∀ i, ∀ x : ℝ, 0 < x → (deform x (-speed c i) t).im < 0) ∨
    (∀ᶠ t in 𝓝[>] 0, ∀ i, ∀ x : ℝ, 0 < x → 0 < (deform x (-speed c i) t).im) := by
  rcases hc.prefix.neg with h | h
  · refine .inr (eventually_all.mpr fun i => ?_)
    filter_upwards [phase_im_pos (h i)] with t ht x hx
    simpa [deform] using mul_pos hx ht
  · refine .inl (eventually_all.mpr fun i => ?_)
    filter_upwards [phase_im_neg (h i)] with t ht x hx
    simpa [deform] using mul_neg_of_pos_of_neg hx ht

theorem deform_nonreal {z : ℂ} {c : ℤ} (hz : z ≠ 0) (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] 0, (deform z c t).im ≠ 0 := by
  by_cases hi : z.im = 0
  · have hr : z.re ≠ 0 := fun he => hz (Complex.ext he hi)
    have h : ∀ᶠ t in 𝓝[>] 0, (phase c t).im ≠ 0 :=
      hc.lt_or_gt.elim (fun he => (phase_im_neg he).mono fun _ ht => ht.ne)
        fun he => (phase_im_pos he).mono fun _ ht => ht.ne'
    filter_upwards [h] with t ht
    simpa [deform, hi] using mul_ne_zero hr ht
  exact (Complex.continuous_im.continuousAt.tendsto.comp (tendsto_deform z c)).eventually_ne hi

/-- All the products required by inversion and quasi-shuffles avoid
the real axis for the same sufficiently small positive t. -/
theorem all_products_nonreal [Finite ι] {z : ι → ℂ} {c : ι → ℤ}
    (hz : ∀ i, z i ≠ 0) (hc : SameSign c) :
    ∀ᶠ t in 𝓝[>] 0, ∀ S : Finset ι, S.Nonempty →
      (∏ j ∈ S, deform (z j) (c j) t).im ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  refine eventually_all.mpr fun S => ?_
  by_cases hs : S.Nonempty
  · have h₁ : ∏ j ∈ S, z j ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hz i
    have h₂ : ∑ j ∈ S, c j ≠ 0 := (hc.sums (fun _ : Unit => S) (fun _ => hs)).ne_zero ()
    filter_upwards [deform_nonreal h₁ h₂] with t ht _
    rw [prod_deform]
    exact ht
  exact Eventually.of_forall fun _ h => (hs h).elim

theorem small_sqrt {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : t ≤ Real.sqrt t := by
  nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]

/-- Every continuous logarithm of a rotating nonzero algebraic number
is affine in t on a small positive interval. Its constant belongs to L
independently of the chosen branch. A signed product is covered by
taking the corresponding signed algebraic value for z. -/
theorem logarithm {f : ℝ → ℂ} {c : ℤ} {z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : z ∈ k)
    (hf : ContinuousOn f (Set.Ioo 0 ε))
    (he : ∀ t ∈ Set.Ioo 0 ε, Complex.exp (f t) = deform z c t) :
    ∃ b ∈ L, Expansion f (C b) := by
  let g (t : ℝ) := f t - ↑((c : ℝ) * t) * Complex.I
  have hg : ContinuousOn g (Set.Ioo 0 ε) := hf.sub (by fun_prop)
  have he' (t : ℝ) (ht : t ∈ Set.Ioo 0 ε) : Complex.exp (g t) = z := by
    unfold g
    rw [Complex.exp_sub, he _ ht, deform, phase,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  obtain ⟨s, hs⟩ := Set.nonempty_Ioo.mpr hε
  have hcount : (g '' Set.Ioo 0 ε).Countable := by
    refine (Set.countable_range (fun j : ℤ =>
      g s + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).mono ?_
    rintro w ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ :=
      Complex.exp_eq_exp_iff_exists_int.mp ((he' _ hu).trans (he' _ hs).symm)
    exact ⟨j, hj.symm⟩
  have hconst := hcount.isTotallyDisconnected _ (Set.Subset.refl _)
    (isPreconnected_Ioo.image g hg)
  refine ⟨g s, IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _
    (show Complex.exp (g s) ∈ k from (he' _ hs).symm ▸ hz)), 0, ?_⟩
  apply Asymptotics.IsBigO.of_bound |(c : ℝ)|
  filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with t ht ht'
  have ha : g t = g s := hconst ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
  rw [eval_C, ← ha]
  simp only [g, sub_sub_cancel, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht.1, pow_zero, mul_one, abs_of_nonneg (Real.sqrt_nonneg t)]
  exact mul_le_mul_of_nonneg_left (small_sqrt ht.1.le ht'.2.le) (abs_nonneg _)

end PolylogDepth.Angular
