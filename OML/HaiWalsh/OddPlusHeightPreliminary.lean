import OML.HaiWalsh.OddPlusPolynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The elementary estimates at the start of the odd-power height argument. -/

namespace HaiWalsh

open Polynomial

private theorem shiftedPellCurve_eval_gt_two_add_power {m : ℕ} (hm : 2 ≤ m)
    {a : ℤ} (ha : 2 ≤ a) : a^(2*m-1)+2 < (shiftedPellCurve m).eval a := by
  let term (j : ℕ) := (Nat.choose (2*m-1-j) j : ℤ)*a^(2*m-1-2*j)
  have hsubset : ({0, 1} : Finset ℕ) ⊆ Finset.range m := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum : term 0 + term 1 ≤ ∑ j ∈ Finset.range m, term j := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (f := term) (fun j _ _ => by dsimp [term]; positivity)
    simpa using H
  have haPow : 1 ≤ a^(2*m-1-2) := one_le_pow₀ (by omega)
  have hd : (2 : ℤ) ≤ ((2*m-1-1 : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ≤ 2*m-1-1 by omega)
  have hsecond : 2 ≤ term 1 := by
    unfold term
    simp only [Nat.choose_one_right, mul_one]
    exact hd.trans (le_mul_of_one_le_right (by positivity) haPow)
  have hfirst : term 0 = a^(2*m-1) := by simp [term]
  rw [shiftedPellCurve_binomial_expansion (by omega : 0 < m)]
  simp only [eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  change a^(2*m-1)+2 < 1+∑ j ∈ Finset.range m, term j
  omega

/-- The non-leading terms strictly increase the absolute value beyond the
leading monomial, for either sign of a nonzero even argument. -/
theorem shiftedPellCurve_abs_gt_power {m : ℕ} (hm : 2 ≤ m)
    {a : ℤ} (ha : a ≠ 0) (he : Even a) :
    |a|^(2*m-1) < |(shiftedPellCurve m).eval a| := by
  obtain ⟨b, hb⟩ := he
  rcases le_or_gt 0 a with ha₀ | ha₀
  · rw [abs_of_nonneg ha₀]
    have h := shiftedPellCurve_eval_gt_two_add_power hm (a := a) (by omega)
    exact (show a^(2*m-1) < (shiftedPellCurve m).eval a by omega).trans_le (le_abs_self _)
  · rw [abs_of_neg ha₀, ← neg_neg a, shiftedPellCurve_eval_neg (by omega : 0 < m), neg_neg]
    have h := shiftedPellCurve_eval_gt_two_add_power hm (a := -a) (by omega)
    rw [abs_of_neg (by have := pow_nonneg (show 0 ≤ -a by omega) (2*m-1); omega)]
    omega

/-- The strict lower logarithmic height in the manuscript. -/
theorem odd_plus_log_height_lower {m p : ℕ} (hm : 2 ≤ m)
    {a w : ℤ} (ha : a ≠ 0) (he : Even a)
    (h : (shiftedPellCurve m).eval a = w^p) :
    Real.log |(a : ℝ)| < (p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)| := by
  have H := shiftedPellCurve_abs_gt_power hm ha he
  rw [h, abs_pow] at H
  have H' : |(a : ℝ)|^(2*m-1) < |(w : ℝ)|^p := by exact_mod_cast H
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have L := Real.log_lt_log (pow_pos (abs_pos.mpr haR) _) H'
  rw [Real.log_pow, Real.log_pow] at L
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : ((2*m-1 : ℕ) : ℝ) = 2*(m : ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  rw [hd] at L
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < 2*(m : ℝ)-1), mul_comm]
  exact L

private theorem pellPolynomial_eval_norm_strict {K : Type*} [NormedField K]
    {t : K} (ht : 2 ≤ ‖t‖) (j : ℕ) :
    ‖(rungePellPolynomial j).eval₂ (Int.castRingHom K) t‖ <
      ‖(rungePellPolynomial (j+1)).eval₂ (Int.castRingHom K) t‖ := by
  induction j with
  | zero => simp [rungePellPolynomial]
  | succ j ih =>
    let u := (rungePellPolynomial (j+1)).eval₂ (Int.castRingHom K) t
    let v := (rungePellPolynomial j).eval₂ (Int.castRingHom K) t
    change ‖v‖ < ‖u‖ at ih
    rw [show rungePellPolynomial (j+1+1) =
      X*rungePellPolynomial (j+1)+rungePellPolynomial j from rfl, eval₂_add, eval₂_mul, eval₂_X]
    change ‖u‖ < ‖t*u+v‖
    have htri := norm_add_le (t*u+v) (-v)
    rw [add_neg_cancel_right, norm_neg, norm_mul] at htri
    have hprod := mul_le_mul_of_nonneg_right ht (norm_nonneg u)
    linarith

/-- Every root lies strictly within the disk of radius two. -/
theorem shiftedPellCurve_root_norm_lt_two {K : Type*} [NormedField K]
    {m : ℕ} (hm : 2 ≤ m) {t : K}
    (ht : (shiftedPellCurve m).eval₂ (Int.castRingHom K) t = 0) : ‖t‖ < 2 := by
  by_contra! hlarge
  have hmono : StrictMono (fun j => ‖(rungePellPolynomial j).eval₂ (Int.castRingHom K) t‖) :=
    strictMono_nat_of_lt_succ (pellPolynomial_eval_norm_strict hlarge)
  have hN := hmono (show 1 < 2*m by omega)
  simp only [rungePellPolynomial, eval₂_one, norm_one] at hN
  rw [shiftedPellCurve, eval₂_add, eval₂_one, add_eq_zero_iff_eq_neg] at ht
  have hn := congrArg (fun x : K => ‖x‖) ht
  rw [norm_neg, norm_one] at hn
  rw [← hn] at hN
  exact (lt_irrefl _ hN)

private theorem norm_prod_map_sub_le {K : Type*} [NormedField K]
    (roots : Multiset K) (a : K) (r : ℝ) (hr : 0 ≤ r)
    (hroots : ∀ b ∈ roots, ‖a-b‖ ≤ r) :
    ‖(roots.map (fun b => a-b)).prod‖ ≤ r^roots.card := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons b roots ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    apply mul_le_mul
    · exact hroots b (Multiset.mem_cons_self _ _)
    · exact ih (fun c hc => hroots c (Multiset.mem_cons_of_mem hc))
    · exact norm_nonneg _
    · exact hr

/-- The factorization into complex roots bounds the geometric mean of the
distances from above by the absolute abscissa plus two. -/
theorem shiftedPellCurve_eval_norm_le {m : ℕ} (hm : 2 ≤ m) (a : ℂ) :
    ‖(shiftedPellCurve m).eval₂ (Int.castRingHom ℂ) a‖ ≤ (‖a‖+2)^(2*m-1) := by
  let f := (shiftedPellCurve m).map (Int.castRingHom ℂ)
  obtain ⟨hmonic, hdeg⟩ := shiftedPellCurve_monic_natDegree (show 0 < m by omega)
  have hmf : f.Monic := hmonic.map _
  have hs : f.Splits := IsAlgClosed.splits _
  have hc : f.roots.card = 2*m-1 := by
    rw [← hs.natDegree_eq_card_roots, hmonic.natDegree_map, hdeg]
  rw [← Polynomial.eval_map, hs.eval_eq_prod_roots_of_monic hmf, ← hc]
  apply norm_prod_map_sub_le _ _ _ (by positivity)
  intro b hb
  have hb₀ : (shiftedPellCurve m).eval₂ (Int.castRingHom ℂ) b = 0 := by
    rw [← Polynomial.eval_map]
    exact (Polynomial.mem_roots hmf.ne_zero).mp hb
  have hbN := shiftedPellCurve_root_norm_lt_two hm hb₀
  calc
    ‖a-b‖ ≤ ‖a‖+‖b‖ := norm_sub_le _ _
    _ ≤ ‖a‖+2 := by linarith

/-- The upper bound on the root distances gives the lower bound on the
absolute abscissa in terms of the logarithmic height. -/
theorem odd_plus_exp_height_le_abs_add_two {m p : ℕ} (hm : 2 ≤ m)
    {a w : ℤ} (hw : w ≠ 0) (h : (shiftedPellCurve m).eval a = w^p) :
    Real.exp ((p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)|) ≤ |(a : ℝ)|+2 := by
  have hC : (shiftedPellCurve m).eval₂ (Int.castRingHom ℂ) (a : ℂ) = (w : ℂ)^p := by
    have hh := congrArg (Int.castRingHom ℂ) h
    change (Int.castRingHom ℂ) ((shiftedPellCurve m).eval₂ (RingHom.id ℤ) a) =
      (Int.castRingHom ℂ) (w^p) at hh
    rwa [Polynomial.hom_eval₂, RingHom.comp_id, map_pow] at hh
  have H := shiftedPellCurve_eval_norm_le hm (a : ℂ)
  rw [hC, norm_pow] at H
  have H' : |(w : ℝ)|^p ≤ (|(a : ℝ)|+2)^(2*m-1) := by
    simpa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using H
  have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  have hlog := Real.log_le_log (pow_pos (abs_pos.mpr hwR) _) H'
  rw [Real.log_pow, Real.log_pow] at hlog
  have hd : ((2*m-1 : ℕ) : ℝ) = 2*(m : ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hpos : (0 : ℝ) < 2*(m : ℝ)-1 := by
    rw [← hd]
    exact_mod_cast (show 0 < 2*m-1 by omega)
  rw [hd] at hlog
  rw [← Real.le_log_iff_exp_le (by positivity), div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

end HaiWalsh
