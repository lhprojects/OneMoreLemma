module

public import OML.PolylogDepth.AngularInitial
public import OML.PolylogDepth.AngularPrimitive
public import OML.PolylogDepth.AngularReversal

/-!
# The angular expansions on both sides of the cutoff

After the two estimates for moving forms, the left endpoint problem
has only fixed poles, while the right endpoint problem has poles ic.
Reversing the model integral and using the reciprocal coordinate in
its differential equation isolates the residue −1 at zero.
-/

@[expose] public noncomputable section
namespace PolylogDepth.Angular

open Asymptotics Filter Topology Set Polynomial

variable {ι : Type*} {ω : ι → ℝ → ℂ} {a : ℝ} {S : Set ℝ}
  {i : ι} {w : List ι} {β β' : ℝ → ℝ}

/-- The degree increases by at most one for each integrated letter. -/
theorem iter_endpoint (ho : IsOpen S) (hs : S.OrdConnected) (ha : a ∈ S)
    (hb : ∀ᶠ t in 𝓝[>] 0, β t ∈ S ∧ HasDerivAt β (β' t) t)
    (hω : ∀ i ∈ w, ContinuousOn (ω i) S)
    (hr : ∀ i ∈ w, ∃ r : ℂ, Expansion
      (fun t => (t : ℂ) * ((β' t : ℂ) * ω i (β t))) (C r)) :
    ∃ P : ℂ[X], P.natDegree ≤ w.length ∧ Expansion (fun t => iter ω a w (β t)) P := by
  induction w with
  | nil => exact ⟨C 1, by simp, Expansion.const 1⟩
  | cons i w ih =>
    obtain ⟨P, hp, he⟩ := ih (fun j hj => hω j (List.mem_cons_of_mem _ hj))
      (fun j hj => hr j (List.mem_cons_of_mem _ hj))
    obtain ⟨r, hr⟩ := hr i List.mem_cons_self
    let f' (t : ℝ) := (β' t : ℂ) * ω i (β t) * iter ω a w (β t)
    have hd : ∀ᶠ t in 𝓝[>] 0, HasDerivAt (fun t => iter ω a (i :: w) (β t)) (f' t) t := by
      filter_upwards [hb] with t ht
      simpa only [Function.comp_def, f', Complex.real_smul, mul_assoc] using
        (iter_deriv ho hs ha ht.1 hω).scomp t ht.2
    have hu : Expansion (fun t => (t : ℂ) * f' t) (C r * P) := by
      simpa only [f', mul_assoc] using hr.mul he
    obtain ⟨Q, _, hQ, hq⟩ := primitive_expansion hd hu
    exact ⟨Q, hQ.trans (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans hp) 1), hq⟩

theorem sqrt_times {f : ℝ → ℂ} {z : ℂ} (h : Tendsto f (𝓝[>] 0) (𝓝 z)) :
    LogBound Real.sqrt (fun t => (Real.sqrt t : ℂ) * f t) := by
  have hs : LogBound Real.sqrt (fun t => (Real.sqrt t : ℂ)) :=
    ⟨0, isBigO_of_le _ fun t => by simp⟩
  simpa only [Pi.one_apply, mul_one] using hs.mul (LogBound.of_limit h)

def leftSlope (t : ℝ) : ℝ := -(1 / (2 * Real.sqrt t))

private def rightSlope (t : ℝ) : ℝ := -(1 / (2 * Real.sqrt t)) / (Real.sqrt t)^2

private theorem left_identity {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * (leftSlope t : ℂ) = -(Real.sqrt t : ℂ) / 2 := by
  have h : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  simp only [leftSlope, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]

theorem left_residue (z : ℂ) : Expansion
    (fun t => (t : ℂ) * ((leftSlope t : ℂ) * density z (1 - Real.sqrt t))) (C (if z = 1 then 1/2 else 0)) := by
  by_cases hz : z = 1
  · subst z
    simp only [↓reduceIte]
    apply (Expansion.const (1/2)).congr
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have h : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
    rw [← mul_assoc, left_identity ht, density, Complex.ofReal_sub, Complex.ofReal_one,
      sub_right_comm, sub_self, zero_sub]
    field_simp
  have h : Tendsto (fun t => density z (1 - Real.sqrt t)) (𝓝[>] 0) (𝓝 (1 - z)⁻¹) := by
    have hu := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (sqrt_limit.const_sub 1)).sub_const z
    simp only [Function.comp_def, sub_zero, Complex.ofReal_one] at hu
    exact hu.inv₀ (sub_ne_zero.mpr (Ne.symm hz))
  rw [ite_eq_right hz]
  apply (sqrt_times (h.const_mul (-1/2))).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [eval_C, sub_zero, ← mul_assoc, left_identity (show 0 < t from ht)]
  ring

private theorem right_residue {c : ℤ} (hc : c ≠ 0) : Expansion
    (fun t => (t : ℂ) * ((rightSlope t : ℂ) * density (modelPole c) (Real.sqrt t)⁻¹))
    (C (-1/2)) := by
  have hz : modelPole c ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
  have h : Tendsto (fun t => density (modelPole c)⁻¹ (Real.sqrt t)) (𝓝[>] 0)
      (𝓝 (0 - (modelPole c)⁻¹)⁻¹) := by
    have hu := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      sqrt_limit).sub_const (modelPole c)⁻¹
    simp only [Function.comp_def, Complex.ofReal_zero] at hu
    exact hu.inv₀ (by simp [hz])
  apply (sqrt_times (h.const_mul (1/2))).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hs : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have he : (t : ℂ) * (rightSlope t : ℂ) =
      (Real.sqrt t : ℂ) / 2 * (-((Real.sqrt t : ℂ)^2)⁻¹) := by
    change (t : ℂ) * ↑(leftSlope t / (Real.sqrt t)^2) = _
    rw [Complex.ofReal_div, Complex.ofReal_pow, ← mul_div_assoc, left_identity ht]
    ring
  simp only [eval_C]
  rw [← mul_assoc (t : ℂ), he, mul_assoc ((Real.sqrt t : ℂ) / 2), density_reciprocal (Real.sqrt_pos.mpr ht) hc,
    show density 0 (Real.sqrt t) = (Real.sqrt t : ℂ)⁻¹ by simp [density]]
  field_simp
  ring

/-- The fixed-pole side, on a straight neighborhood of one. -/
theorem fixed_first_expansion (z : ι → ℂ) (w : List ι) {b : ℝ}
    (ha : a ∈ Ioo b 1)
    (hz : ∀ i ∈ w, z i ≠ 1 → ∀ x ∈ Ioo b 1, (x : ℂ) ≠ z i) :
    ∃ P : ℂ[X], P.natDegree ≤ w.length ∧
      Expansion (fun t => iter (fun i => density (z i)) a w (1 - Real.sqrt t)) P := by
  refine iter_endpoint (β' := leftSlope) isOpen_Ioo ordConnected_Ioo ha ?_ ?_
    (fun i _ => ⟨_, left_residue _⟩)
  · filter_upwards [self_mem_nhdsWithin, sqrt_limit.eventually_lt_const
      (sub_pos.mpr (ha.1.trans ha.2))] with t ht ht'
    change 0 < t at ht
    exact ⟨⟨by linarith, sub_lt_self _ (Real.sqrt_pos.mpr ht)⟩,
      (Real.hasDerivAt_sqrt ht.ne').const_sub 1⟩
  intro i hi
  apply density_continuous
  intro x hx
  refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
  by_cases h : z i = 1
  · rw [h]
    exact_mod_cast hx.2.ne
  exact hz i hi h x hx

/-- The first piece through the cutoff has the same expansion as its
fixed-pole limit. -/
theorem first_expansion (z : ι → ℂ) (c : ι → ℤ) (w : List ι) {b : ℝ}
    (hb : 0 ≤ b) (ha : a ∈ Ioo b 1)
    (hz : ∀ i ∈ w, z i ≠ 1 → ∀ x ∈ Ioo b 1, (x : ℂ) ≠ z i) :
    ∃ P : ℂ[X], P.natDegree ≤ w.length ∧
      Expansion (fun t => iter (movingForm z c t) a w (1 - Real.sqrt t)) P := by
  obtain ⟨P, hp, he⟩ := fixed_first_expansion z w ha hz
  refine ⟨P, hp, he.of_error (first_error z c w ⟨hb.trans ha.1.le, ha.2⟩ ?_)⟩
  intro i hi h x hx
  rcases hx.2.eq_or_lt with rfl | hx'
  · simpa using h.symm
  exact hz i hi h x ⟨ha.1.trans_le hx.1, hx'⟩

/-- The entire final piece, including the case of regular letters,
admits the claimed analytic expansion and degree bound. -/
theorem last_expansion (z : ι → ℂ) (c : ι → ℤ) (w : List ι)
    (hc : ∀ i ∈ w, z i = 1 → c i ≠ 0) :
    ∃ P : ℂ[X], P.natDegree ≤ w.length ∧
      Expansion (fun t => iter (movingForm z c t) (1 - Real.sqrt t) w 1) P := by
  by_cases he : ∃ i ∈ w, z i ≠ 1
  · exact ⟨0, by simp, last_zero z c w hc he⟩
  push Not at he
  have hω (i) (hi : i ∈ w) : ContinuousOn (lastForm z c i) univ := by
    simp only [lastForm, he i hi, ↓reduceIte]
    exact density_continuous fun u _ => zero_lt_one.trans_le (model_im (hc i hi (he i hi)) u)
  have hβ : ∀ᶠ t in 𝓝[>] 0, (Real.sqrt t)⁻¹ ∈ (univ : Set ℝ) ∧
      HasDerivAt (fun t => (Real.sqrt t)⁻¹) (rightSlope t) t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact ⟨mem_univ _, (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'⟩
  have hr (i) (hi : i ∈ w.reverse) : ∃ r : ℂ, Expansion
      (fun t => (t : ℂ) * ((rightSlope t : ℂ) * lastForm z c i (Real.sqrt t)⁻¹)) (C r) := by
    rw [List.mem_reverse] at hi
    simp only [lastForm, he i hi, ↓reduceIte]
    exact ⟨_, right_residue (hc i hi (he i hi))⟩
  obtain ⟨P, hp, hP⟩ := iter_endpoint isOpen_univ ordConnected_univ (mem_univ (0 : ℝ)) hβ
    (fun i hi => hω i (List.mem_reverse.mp hi)) hr
  rw [List.length_reverse] at hp
  refine ⟨C ((-1 : ℂ)^w.length) * P, (natDegree_C_mul_le _ _).trans hp,
    Expansion.of_error ?_ (last_error z c w hc)⟩
  apply ((Expansion.const _).mul hP).congr
  exact Eventually.of_forall fun _ =>
    (iter_reverse isOpen_univ ordConnected_univ (mem_univ _) (mem_univ _) hω).symm

end PolylogDepth.Angular
