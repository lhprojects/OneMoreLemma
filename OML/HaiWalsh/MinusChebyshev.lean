import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Niven

/-! The squarefree part of the shifted Chebyshev polynomial of the second kind. -/

open Polynomial Polynomial.Chebyshev
open scoped Polynomial

namespace HaiWalsh

private theorem U_derivative_separable (d : ℕ) (hd : 2 ≤ d) :
    (U ℝ (d : ℤ)).derivative.Separable := by
  let u := U ℝ (d : ℤ)
  have hc : u.roots.toFinset.card = d := by
    change (U ℝ (d : ℤ)).roots.toFinset.card = d
    rw [roots_U_real, Finset.val_toFinset, Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range d).nodup_map_iff_injOn.mp (roots_U_real_nodup d)
  have hdeg : u.derivative.natDegree = d - 1 := by
    rw [natDegree_derivative, natDegree_U_natCast]
  have hne : u.derivative ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have h1 := u.card_roots_toFinset_le_derivative
  have h2 := Multiset.toFinset_card_le u.derivative.roots
  have h3 := card_roots' u.derivative
  have hsplit : u.derivative.Splits := by
    rw [splits_iff_card_roots]
    omega
  apply (nodup_roots_iff_of_splits hne hsplit).mp
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  omega

private theorem U_critical_value_identity (d : ℕ) {z s : ℂ}
    (hu : (U ℂ (d : ℤ)).eval z = s) (hder : (U ℂ (d : ℤ)).derivative.eval z = 0) :
    s ^ 2 * (((d : ℂ) + 1) ^ 2 - 1) * z ^ 2 = ((d : ℂ) + 1) ^ 2 * (s ^ 2 - 1) := by
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
  let c : ℂ := (d : ℂ) + 1
  let u := U ℂ (d : ℤ)
  have hsin (t : ℂ) : u.eval (Complex.cos t) * Complex.sin t = Complex.sin (c * t) := by
    simp [u, c, U_complex_cos]
  have hleft := ((u.hasDerivAt (Complex.cos θ)).comp θ
    (Complex.hasDerivAt_cos θ)).mul (Complex.hasDerivAt_sin θ)
  have hright := (Complex.hasDerivAt_sin (c * θ)).comp θ
    ((hasDerivAt_id θ).const_mul c)
  have hcos := (hleft.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (hsin t).symm)).unique hright
  change u.eval (Complex.cos θ) = s at hu
  change u.derivative.eval (Complex.cos θ) = 0 at hder
  have hsinθ : Complex.sin (c * θ) = s * Complex.sin θ := by
    simpa [hu] using (hsin θ).symm
  have hcosθ : s * Complex.cos θ = c * Complex.cos (c * θ) := by
    simpa [hu, hder, mul_comm, Function.comp_def] using hcos
  have hsin2 := congrArg (· ^ 2) hsinθ
  have hcos2 := congrArg (· ^ 2) hcosθ
  change s ^ 2 * (c ^ 2 - 1) * Complex.cos θ ^ 2 = c ^ 2 * (s ^ 2 - 1)
  linear_combination -c ^ 2 * Complex.sin_sq_add_cos_sq (c * θ) + c ^ 2 * hsin2 - hcos2 +
    c ^ 2 * s ^ 2 * Complex.sin_sq_add_cos_sq θ

private theorem U_derivative_norm_lt_one (d : ℕ) (hd : 2 ≤ d) {z : ℂ}
    (hz : (U ℂ (d : ℤ)).derivative.eval z = 0) : ‖z‖ < 1 := by
  let p := U ℂ (d : ℤ)
  have hdeg : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_U_natCast]
    omega
  have hder : p.derivative ≠ 0 := derivative_ne_zero.mpr
    (ne_of_gt (natDegree_pos_iff_degree_pos.mpr hdeg))
  have hr : z ∈ p.derivative.rootSet ℂ := by
    simpa [mem_rootSet, coe_aeval_eq_eval, hder] using hz
  have hsplit : (U ℝ (d : ℤ)).Splits := by
    rw [splits_iff_card_roots, roots_U_real, natDegree_U_natCast,
      Finset.card_val, Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range d).nodup_map_iff_injOn.mp (roots_U_real_nodup d)
  have hsub : p.rootSet ℂ ⊆ Metric.ball 0 1 := by
    intro w hw
    rw [mem_rootSet, coe_aeval_eq_eval] at hw
    have hmem := (mem_roots hw.1).mpr hw.2
    change w ∈ (U ℂ (d : ℤ)).roots at hmem
    rw [← map_U Complex.ofRealHom, hsplit.roots_map Complex.ofRealHom, Multiset.mem_map,
      roots_U_real] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ht)
    have hjd : (j : ℝ) < d := by exact_mod_cast Finset.mem_range.mp hj
    let θ : ℝ := ((j : ℝ) + 1) * Real.pi / ((d : ℝ) + 1)
    have hθ : 0 < θ := by dsimp [θ]; positivity
    have hπ : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [mul_pos (sub_pos.mpr hjd) Real.pi_pos]
    have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le le_rfl hπ
    have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hπ.le hθ
    rw [Real.cos_pi] at h₁
    rw [Real.cos_zero] at h₂
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(Real.cos θ : ℂ)‖ < 1
    rw [Complex.norm_real]
    exact abs_lt.mpr ⟨h₁, h₂⟩
  have hball := convexHull_min hsub (convex_ball (0 : ℂ) 1)
    (rootSet_derivative_subset_convexHull_rootSet hdeg hr)
  simpa [Metric.mem_ball, dist_zero_right] using hball

theorem monic_degree_S (d : ℕ) : (S ℤ (d : ℤ)).Monic ∧ (S ℤ (d : ℤ)).degree = d := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more d ih ih' =>
    rw [show (↑(d + 2) : ℤ) = (d : ℤ) + 2 by simp, S_add_two]
    have hmul : (X * S ℤ ((d : ℤ) + 1)).degree = (d : WithBot ℕ) + 2 := by
      rw [degree_mul, degree_X, ← Nat.cast_succ, ih'.2]
      exact_mod_cast (show 1 + (d + 1) = d + 2 by omega)
    have hlt : (S ℤ (d : ℤ)).degree < (X * S ℤ ((d : ℤ) + 1)).degree := by
      rw [ih.2, hmul]
      exact_mod_cast (show d < d + 2 by omega)
    refine ⟨(monic_X.mul ?_).sub_of_left hlt, ?_⟩
    · simpa only [Nat.cast_succ] using ih'.1
    · rw [degree_sub_eq_left_of_degree_lt hlt, hmul, Nat.cast_add]
      rfl

private theorem U_no_critical_value_of_integer_square (d : ℕ) (hd : 2 ≤ d) {s z : ℂ} {a : ℤ}
    (ha : 2 ≤ a) (hlarge : 3 ≤ d ∨ 4 ≤ a) (hs : s ^ 2 = a)
    (hu : (U ℂ (d : ℤ)).eval z = s) (hder : (U ℂ (d : ℤ)).derivative.eval z = 0) : False := by
  have hi := U_critical_value_identity d hu hder
  rw [hs] at hi
  let m : ℚ := (d : ℚ) + 1
  have hdQ : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hm : 1 < m := by dsimp [m]; linarith
  have hm2 : 0 < m ^ 2 - 1 := by nlinarith
  have haQ : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hi' : (a : ℂ) * ((m : ℂ) ^ 2 - 1) * z ^ 2 = (m : ℂ) ^ 2 * ((a : ℂ) - 1) := by
    simpa [m] using hi
  let q : ℚ := 4 * m ^ 2 * ((a : ℚ) - 1) / ((a : ℚ) * (m ^ 2 - 1))
  have hden : 0 < (a : ℚ) * (m ^ 2 - 1) := mul_pos (by linarith) hm2
  have hq : (2 * z) ^ 2 = (q : ℂ) := by
    dsimp [q]
    push_cast
    rw [eq_div_iff (by exact_mod_cast hden.ne')]
    linear_combination 4 * hi'
  have hq2 : 2 < q := by
    dsimp [q]
    rw [lt_div_iff₀ hden]
    nlinarith only [mul_nonneg (sq_nonneg m) (show 0 ≤ (a : ℚ) - 2 by linarith), haQ]
  obtain ⟨hmS, hdS⟩ := monic_degree_S d
  have hdSn : (S ℤ (d : ℤ)).natDegree = d := by
    rw [degree_eq_natDegree hmS.ne_zero] at hdS
    exact_mod_cast hdS
  have hmono : (S ℤ (d : ℤ) ^ 2 - Polynomial.C a).Monic := (hmS.pow 2).sub_of_left (by
    apply degree_C_le.trans_lt
    rw [← natDegree_pos_iff_degree_pos, hmS.natDegree_pow, hdSn]
    omega)
  have h2z : IsIntegral ℤ (2 * z) := by
    have hcomp := congrArg (eval z) (S_comp_two_mul_X ℂ (d : ℤ))
    simp [eval_comp, hu] at hcomp
    refine ⟨_, hmono, ?_⟩
    rw [← aeval_def]
    simp [hcomp, hs]
  obtain ⟨j, hj⟩ := ((h2z.pow 2).exists_int_iff_exists_rat).mp ⟨q, hq⟩
  have hjQ : (j : ℚ) = q := by exact_mod_cast hj.symm.trans hq
  have hj2 : 2 < j := by exact_mod_cast (hjQ ▸ hq2 : (2 : ℚ) < j)
  have hnorm := U_derivative_norm_lt_one d hd hder
  have hjnorm : ‖(j : ℂ)‖ < 4 := by
    rw [← hj, norm_pow, norm_mul]
    norm_num
    nlinarith only [mul_pos (show 0 < 1 - ‖z‖ by linarith)
      (show 0 < 1 + ‖z‖ by positivity)]
  have hj4 : j < 4 := by
    have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast (show 0 ≤ j by omega)
    rw [Complex.norm_intCast, abs_of_nonneg hj0] at hjnorm
    exact_mod_cast hjnorm
  have hq3 : q = 3 := by
    rw [← hjQ, show j = 3 by omega]
    norm_num
  have heq : 4 * m ^ 2 * ((a : ℚ) - 1) = 3 * ((a : ℚ) * (m ^ 2 - 1)) :=
    (div_eq_iff hden.ne').mp hq3
  by_cases ha4 : 4 ≤ a
  · have ha4Q : (4 : ℚ) ≤ a := by exact_mod_cast ha4
    nlinarith only [heq, mul_nonneg (sq_nonneg m) (show 0 ≤ (a : ℚ) - 4 by linarith), ha4Q]
  · have hd3 := hlarge.resolve_right ha4
    have hd3Q : (3 : ℚ) ≤ d := by exact_mod_cast hd3
    have hm4 : 4 ≤ m := by dsimp [m]; linarith
    have hm16 : 16 ≤ m ^ 2 := by nlinarith
    have ha3Q : (a : ℚ) ≤ 3 := by exact_mod_cast (show a ≤ 3 by omega)
    have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ 4 - (a : ℚ) by linarith) (sq_nonneg m)
    nlinarith only [heq, hm16, ha3Q, hprod]

theorem integer_shift_U_common_root (d : ℕ) (hd : 2 ≤ d) {s : ℤ} {z : ℂ}
    (hu : (U ℂ (d : ℤ)).eval z = s) (hder : (U ℂ (d : ℤ)).derivative.eval z = 0) :
    z = 0 ∧ (s = -1 ∨ s = 1) := by
  have hi := U_critical_value_identity d hu hder
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (d : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by linarith)
  have hm2 : ((d : ℂ) + 1) ^ 2 - 1 ≠ 0 := by
    exact_mod_cast (show ((d : ℝ) + 1) ^ 2 - 1 ≠ 0 by nlinarith)
  by_cases hs : s = -1 ∨ s = 1
  · refine ⟨eq_zero_of_pow_eq_zero (n := 2) ?_, hs⟩
    rcases hs with rfl | rfl <;> simpa [hm2, mul_eq_zero] using hi
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp [hm] at hi
    have hss : (4 : ℤ) ≤ s ^ 2 := by
      have h : s ≤ -2 ∨ 2 ≤ s := by omega
      rcases h with h | h
      · nlinarith only [mul_nonneg (show 0 ≤ -s - 2 by omega) (show 0 ≤ -s + 2 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ s - 2 by omega) (show 0 ≤ s + 2 by omega)]
    exact (U_no_critical_value_of_integer_square d hd (a := s ^ 2) (by omega)
      (Or.inr hss) (by push_cast; rfl) hu hder).elim

private theorem separable_of_no_common_root (p : ℂ[X])
    (h : ∀ z, p.eval z = 0 → p.derivative.eval z ≠ 0) : p.Separable := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p p.derivative]
  intro z
  simp only [coe_aeval_eq_eval]
  by_cases hz : p.eval z = 0
  · exact Or.inr (h z hz)
  · exact Or.inl hz

theorem shifted_U_separable_of_integer_square (d : ℕ) (hd : 3 ≤ d) {s : ℂ} {a : ℤ}
    (ha : 2 ≤ a) (hs : s ^ 2 = a) : (U ℂ (d : ℤ) - Polynomial.C s).Separable := by
  apply separable_of_no_common_root
  intro z hz hder
  simp only [eval_sub, eval_C, sub_eq_zero] at hz
  simp only [derivative_sub, derivative_C, sub_zero] at hder
  exact U_no_critical_value_of_integer_square d (by omega) ha (Or.inl hd) hs hz hder

private theorem separable_rat_of_complex (p : ℤ[X])
    (hp : (p.map (Int.castRingHom ℂ)).Separable) :
    (p.map (Int.castRingHom ℚ)).Separable := by
  apply (separable_map (algebraMap ℚ ℂ)).mp
  rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]

private theorem eval_zero_map_int_complex (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).eval 0 = 0 ↔ p.eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]
  exact map_eq_zero_iff _ (Int.cast_injective)

theorem integer_shifted_U_squarefree_core (d : ℕ) (hd : 2 ≤ d) (s : ℤ) :
    ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).Separable ∧ d - 1 ≤ p.natDegree ∧
      (U ℤ (d : ℤ) - Polynomial.C s = p ∨
        (U ℤ (d : ℤ) - Polynomial.C s = X * p ∧ X ∣ p ∧ (s = -1 ∨ s = 1))) := by
  let f : ℤ[X] := U ℤ (d : ℤ) - Polynomial.C s
  let g : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hdeg : f.natDegree = d := by
    change (U ℤ (d : ℤ) - Polynomial.C s).natDegree = d
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_U_natCast]
    rw [natDegree_C, natDegree_U_natCast]
    omega
  have hg : g = U ℂ (d : ℤ) - Polynomial.C (s : ℂ) := by simp [g, f, map_U]
  have hgd : g.derivative = (U ℂ (d : ℤ)).derivative := by simp [hg]
  have hds : g.derivative.Separable := by
    rw [hgd, ← map_U Complex.ofRealHom, derivative_map]
    exact (U_derivative_separable d hd).map
  have hroot (z : ℂ) (h1 : g.eval z = 0) (h2 : g.derivative.eval z = 0) :
      z = 0 ∧ (s = -1 ∨ s = 1) := by
    rw [hg, eval_sub, eval_C, sub_eq_zero] at h1
    exact integer_shift_U_common_root d hd h1 (hgd ▸ h2)
  by_cases h : g.eval 0 = 0 ∧ g.derivative.eval 0 = 0
  · have hf : X ∣ f := X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]
      exact (eval_zero_map_int_complex f).mp h.1)
    obtain ⟨p, hp⟩ := hf
    let q : ℂ[X] := p.map (Int.castRingHom ℂ)
    have hq : g = X * q := by
      change f.map (Int.castRingHom ℂ) = _
      rw [hp, Polynomial.map_mul, map_X]
    have hqzero : q.eval 0 = 0 := by
      simpa [hq, derivative_mul] using h.2
    have hqnd : q.derivative.eval 0 ≠ 0 := by
      intro hqdz
      have hgd2 : g.derivative.derivative.eval 0 = 0 := by
        simp [hq, derivative_mul, hqdz]
      have hcop := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ
        g.derivative g.derivative.derivative).mp hds 0
      simp [coe_aeval_eq_eval, h.2, hgd2] at hcop
    refine ⟨p, separable_rat_of_complex p (separable_of_no_common_root q ?_), ?_,
      Or.inr ⟨hp, ?_, (hroot 0 h.1 h.2).2⟩⟩
    · intro z hz hdz
      have h1 : g.eval z = 0 := by simp [hq, hz]
      have h2 : g.derivative.eval z = 0 := by simp [hq, derivative_mul, hz, hdz]
      rw [(hroot z h1 h2).1] at hdz
      exact hqnd hdz
    · have hpne : p ≠ 0 := by
        intro hz
        rw [hp, hz, mul_zero, natDegree_zero] at hdeg
        omega
      rw [hp, natDegree_mul X_ne_zero hpne, natDegree_X] at hdeg
      omega
    · rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      exact (eval_zero_map_int_complex p).mp hqzero
  · refine ⟨f, separable_rat_of_complex f (separable_of_no_common_root g ?_), by omega, Or.inl rfl⟩
    intro z h1 h2
    have hz := (hroot z h1 h2).1
    subst z
    exact h ⟨h1, h2⟩

theorem minus_shifted_U_squarefree_core (d : ℕ) (hd : 3 ≤ d) :
    ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).Separable ∧ d - 1 ≤ p.natDegree ∧
      (U ℤ (d : ℤ) - 1 = p ∨ (U ℤ (d : ℤ) - 1 = X * p ∧ X ∣ p)) := by
  obtain ⟨p, hsep, hdeg, hfac | ⟨hfac, hdiv, _⟩⟩ :=
    integer_shifted_U_squarefree_core d (by omega) 1
  · exact ⟨p, hsep, hdeg, Or.inl (by simpa using hfac)⟩
  · exact ⟨p, hsep, hdeg, Or.inr ⟨by simpa using hfac, hdiv⟩⟩

end HaiWalsh
