import OML.HaiWalsh.Pell
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! The shifted Pell polynomials are separable. -/

open Polynomial Polynomial.Chebyshev
open scoped Polynomial

namespace HaiWalsh

noncomputable def shifted {R : Type*} [CommRing R] (n : ℕ) (s : R) : R[X] :=
  V X n - Polynomial.C s

theorem eval_shifted {R : Type*} [CommRing R] (y s : R) (n : ℕ) :
    (shifted n s).eval y = V y n - s := by
  simp only [shifted, eval_sub, eval_C]
  exact congrArg (· - s) (by
    simpa [V] using map_W (evalRingHom y) X (2 * n))

theorem natDegree_W {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (W (X : K[X]) (k + 1)).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    change (W (X : K[X]) (0 + 2)).natDegree = 1
    rw [W_step, W_one, W_zero, mul_one, add_zero]
    exact natDegree_C_mul_X 2 (by norm_num)
  | more k ih ih' =>
    change (W (X : K[X]) ((k + 1) + 2)).natDegree = k + 2
    rw [W_step]
    have hne : W (X : K[X]) (k + 1 + 1) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at ih'
      omega
    have hdegree : ((2 : K[X]) * X * W X (k + 1 + 1)).natDegree = k + 2 := by
      change (Polynomial.C (2 : K) * X * W X (k + 1 + 1)).natDegree = k + 2
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (by norm_num : (2 : K) ≠ 0)) X_ne_zero)
        hne, natDegree_C_mul_X 2 (by norm_num), ih']
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hdegree, ih]; omega), hdegree]

theorem natDegree_V {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    (V (X : K[X]) n).natDegree = 2 * n - 1 := by
  simpa only [V, show 2 * n - 1 + 1 = 2 * n by omega] using
    (natDegree_W (K := K) (2 * n - 1))

theorem natDegree_shifted {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) (s : K) : (shifted n s).natDegree = 2 * n - 1 := by
  unfold shifted
  rw [sub_eq_add_neg, ← map_neg, natDegree_add_eq_left_of_natDegree_lt, natDegree_V hn]
  rw [natDegree_C, natDegree_V hn]
  omega

theorem W_mul_I (k : ℕ) (t : ℂ) :
    W (Complex.I * t) (k + 1) = Complex.I ^ k * (U ℂ (k : ℤ)).eval t := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 : ℕ) + 1 = 0 + 2 by decide, W_step]
    simp [U_one]
    ring
  | more k ih ih' =>
    change W (Complex.I * t) ((k + 1) + 2) =
      Complex.I ^ (k + 2) * (U ℂ (↑(k + 2) : ℤ)).eval t
    rw [W_step, ih', ih, show (↑(k + 2) : ℤ) = (k : ℤ) + 2 by simp, U_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat, Nat.cast_add, Nat.cast_one]
    have hpow : Complex.I ^ (k + 2) = -(Complex.I ^ k) := by
      rw [pow_add, Complex.I_sq, mul_neg_one]
    rw [hpow, pow_succ Complex.I k]
    linear_combination
      2 * t * Complex.I ^ k * (U ℂ ((k : ℤ) + 1)).eval t * Complex.I_sq

theorem U_roots_real (k : ℕ) {z : ℂ} (hz : (U ℂ (k : ℤ)).eval z = 0) : z.im = 0 := by
  have hsplit : (U ℝ (k : ℤ)).Splits := by
    rw [splits_iff_card_roots, roots_U_real, natDegree_U_natCast,
      Finset.card_val, Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range k).nodup_map_iff_injOn.mp (roots_U_real_nodup k)
  have hp : U ℂ (k : ℤ) ≠ 0 := U_ne_zero ℂ _ (by omega)
  have hmem : z ∈ (U ℂ (k : ℤ)).roots := by
    exact (mem_roots hp).mpr hz
  rw [← map_U Complex.ofRealHom, hsplit.roots_map Complex.ofRealHom, Multiset.mem_map] at hmem
  obtain ⟨t, _, rfl⟩ := hmem
  rfl

theorem V_root_re_zero {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : (V (X : ℂ[X]) n).eval z = 0) : z.re = 0 := by
  let t := -Complex.I * z
  have hz' : Complex.I * t = z := by
    rw [show Complex.I * t = -(Complex.I ^ 2) * z by dsimp [t]; ring, Complex.I_sq]
    ring
  have he : W z (2 * n) = 0 := by
    simpa [V] using (map_W (evalRingHom z) X (2 * n)).symm.trans hz
  rw [← hz', ← show 2 * n - 1 + 1 = 2 * n by omega, W_mul_I] at he
  have hu : (U ℂ (↑(2 * n - 1) : ℤ)).eval t = 0 :=
    (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
  simpa [t, Complex.mul_im] using U_roots_real _ hu

theorem W_even_eval_re_zero (k : ℕ) (z : ℂ) (hz : z.re = 0) :
    (W z (2 * k)).re = 0 ∧ (W z (2 * k + 1)).im = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have hstep : (W z (2 * k + 2)).re = 0 := by
      rw [W_step]
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im, hz, he, ho]
    constructor
    · simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using hstep
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, W_step,
        show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      simp [Complex.add_im, Complex.mul_re, Complex.mul_im, hz, hstep, ho]

theorem derivative_V_root_re_zero {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : (V (X : ℂ[X]) n).derivative.eval z = 0) : z.re = 0 := by
  let p := V (X : ℂ[X]) n
  have hdeg : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_V hn]
    omega
  have hnder : p.derivative ≠ 0 := derivative_ne_zero.mpr
    (ne_of_gt (natDegree_pos_iff_degree_pos.mpr hdeg))
  have hroot : z ∈ p.derivative.rootSet ℂ := by
    simpa [mem_rootSet, coe_aeval_eq_eval, hnder] using hz
  have haxis : Convex ℝ {w : ℂ | w.re = 0} := by
    intro a ha b hb u v _ _ _
    change (u • a + v • b).re = 0
    change a.re = 0 at ha
    change b.re = 0 at hb
    simp [Complex.add_re, ha, hb]
  have hsub : p.rootSet ℂ ⊆ {w : ℂ | w.re = 0} := by
    intro w hw
    rw [mem_rootSet, coe_aeval_eq_eval] at hw
    exact V_root_re_zero hn hw.2
  exact convexHull_min hsub haxis (rootSet_derivative_subset_convexHull_rootSet hdeg hroot)

theorem shifted_separable_complex {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) :
    (shifted n (s : ℂ)).Separable := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ
    (shifted n (s : ℂ)) (shifted n (s : ℂ)).derivative]
  intro z
  simp only [coe_aeval_eq_eval]
  by_cases hd : (shifted n (s : ℂ)).derivative.eval z = 0
  · left
    have hz : z.re = 0 := derivative_V_root_re_zero hn (by simpa [shifted] using hd)
    rw [eval_shifted]
    intro h
    have hreal := congrArg Complex.re h
    have himaginary := (W_even_eval_re_zero n z hz).1
    simp [V, Complex.sub_re, himaginary, hs] at hreal
  · exact Or.inr hd

theorem shifted_separable {n : ℕ} (hn : 0 < n) {s : ℚ} (hs : s ≠ 0) :
    (shifted n s).Separable := by
  apply (separable_map (algebraMap ℚ ℂ)).mp
  have hmap : (shifted n s).map (algebraMap ℚ ℂ) = shifted n (s : ℂ) := by
    simp only [shifted, Polynomial.map_sub, Polynomial.map_C]
    exact congrArg (· - Polynomial.C (s : ℂ)) (by
      simpa [V] using map_W (Polynomial.mapRingHom (algebraMap ℚ ℂ))
        (X : ℚ[X]) (2 * n))
  rw [hmap]
  have hnz : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  convert shifted_separable_complex hn hnz using 2

end HaiWalsh
