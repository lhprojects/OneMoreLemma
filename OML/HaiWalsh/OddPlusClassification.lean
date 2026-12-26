import OML.HaiWalsh.OddPlusHeightPreliminary
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The odd-prime Pell classification above a square from the appendix inputs. -/

namespace HaiWalsh

local instance primeTwoOddPlus : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance primeThreeOddPlus : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The extra appendix results used in the odd-prime case above a square.
The finite sieve is required only in the explicit height and prime range. -/
structure OddPlusClassificationInputs : Prop where
  index_bound : ∀ {x y Z s : ℤ} {m p : ℕ}, 1 < x → 0 < y → 2 ≤ Z →
    (s = -1 ∨ s = 1) → 0 < m → 3 ≤ p →
    x^2-1 = (y^2+1)*(Z^p+s)^2 → Z^p+s = V y m → m ≤ 16
  degree_gap : ∀ {y Z s : ℤ} {m p : ℕ}, 0 < y → 2 ≤ Z → (s = -1 ∨ s = 1) →
    2 ≤ m → m ≤ 16 → p.Prime → Z^p+s = V y m → ¬ p ∣ 2*m-1
  height_bound : ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p →
    a ≠ 0 → Even a → (shiftedPellCurve m).eval a = w^p →
      (p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)| < 120
  finite_sieve : ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p → p < 3500 →
    ¬ p ∣ 2*m-1 → a ≠ 0 → Even a → Real.log |(a : ℝ)| < 120 →
      (shiftedPellCurve m).eval a ≠ w^p
  cube_three : ∀ {t w : ℚ}, (∃ a : ℤ_[2], (t : ℚ_[2]) = 2*(a : ℚ_[2])) →
    (shiftedPellCurve 3).eval₂ (Int.castRingHom ℚ) t = w^3 → t = 0 ∧ w = 1
  cube_other : ∀ {t w : ℚ} {m : ℕ}, 4 ≤ m → m ≤ 16 → ¬ 3 ∣ 2*m-1 →
    (∃ a : ℤ_[3], (t : ℚ_[3]) = (a : ℚ_[3])) →
      (shiftedPellCurve m).eval₂ (Int.castRingHom ℚ) t = w^3 → t = 0

/-- The height bound and an ordinate of absolute value at least three
give the finite prime cutoff used in the sieve. -/
theorem odd_plus_prime_cutoff_of_height {m p : ℕ} {w : ℤ}
    (hm : 2 ≤ m) (hm' : m ≤ 16) (hw : 3 ≤ |w|)
    (h : (p : ℝ)/(2*(m : ℝ)-1)*Real.log |(w : ℝ)| < 120) : p < 3500 := by
  have hmlo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmhi : (m : ℝ) ≤ 16 := by exact_mod_cast hm'
  have hD : 0 < 2*(m : ℝ)-1 := by linarith
  have hw' : (3 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast hw
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hw'
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD] at h
  have hb : (0 : ℝ) ≤ p := by positivity
  have H := mul_le_mul_of_nonneg_left hlog hb
  by_contra! hlarge
  have Hlarge : (3500 : ℝ) ≤ p := by exact_mod_cast hlarge
  have hlog' : (1.09 : ℝ) ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
  have H' := mul_le_mul_of_nonneg_left hlog' hb
  linarith only [h, hmhi, H, H', Hlarge]

/-- The classification above a square for odd prime exponents, with the
analytical and finite inputs separated according to the proof in the paper. -/
theorem odd_prime_plus_classification (H : OddPlusClassificationInputs)
    {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {x y Z s : ℤ}
    (hx : 1 < x) (hy : 0 < y) (hZ : 2 ≤ Z) (hs : s = -1 ∨ s = 1)
    (he : x^2-1 = (y^2+1)*(Z^p+s)^2) :
    Z^p+s = 2*y ∧ x = 2*y^2+1 := by
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have hpodd := hp.odd_of_ne_two hp₂
  have hnonneg : 0 ≤ Z^p+s := by
    have := pow_pos (show 0 < Z by omega) p
    omega
  obtain ⟨m, hm, hX, hV⟩ := plus_discriminant_pell_parameterization hx hy hnonneg he
  by_cases hm₁ : m = 1
  · subst m
    exact ⟨hV.trans (V_one y), hX.trans (T_one y)⟩
  have hm₂ : 2 ≤ m := by omega
  have hm₁₆ := H.index_bound hx hy hZ hs hm hp₃ he hV
  have hgap := H.degree_gap hy hZ hs hm₂ hm₁₆ hp hV
  let a := -2*s*y
  let w := -s*Z
  have heq : (shiftedPellCurve m).eval a = w^p :=
    shiftedPellCurve_of_odd_power_shift hm hpodd hs hV
  have habs : |a| = 2*y := by
    rcases hs with rfl | rfl <;> simp [a, abs_mul, abs_of_nonneg hy.le]
  have hwabs : |w| = Z := by
    rcases hs with rfl | rfl <;> simp [w, abs_of_nonneg (show 0 ≤ Z by omega)]
  have ha : a ≠ 0 := by intro h; rw [h, abs_zero] at habs; omega
  have hEven : Even a := ⟨-s*y, by dsimp [a]; ring⟩
  have hwOdd := odd_ordinate_of_shiftedPellCurve hp.pos hEven heq
  have hw₃ : 3 ≤ |w| := by
    have hwmod := Int.odd_iff.mp hwOdd
    rcases le_or_gt 0 w with h | h
    · rw [abs_of_nonneg h] at hwabs ⊢
      omega
    · rw [abs_of_neg h] at hwabs ⊢
      omega
  by_cases h₃ : p = 3
  · subst p
    have hQ : (shiftedPellCurve m).eval₂ (Int.castRingHom ℚ) (a : ℚ) = (w : ℚ)^3 := by
      have hh := congrArg (Int.castRingHom ℚ) heq
      change (Int.castRingHom ℚ) ((shiftedPellCurve m).eval₂ (RingHom.id ℤ) a) =
        (Int.castRingHom ℚ) (w^3) at hh
      rw [Polynomial.hom_eval₂, RingHom.comp_id, map_pow] at hh
      exact hh
    by_cases hm₃ : m = 3
    · subst m
      obtain ⟨c, hc⟩ := hEven
      have hp₀ : ∃ t : ℤ_[2], ((a : ℚ) : ℚ_[2]) = 2*(t : ℚ_[2]) := by
        refine ⟨(c : ℤ_[2]), ?_⟩
        rw [hc]
        push_cast
        rw [two_mul]
      exact False.elim (ha (by exact_mod_cast (H.cube_three hp₀ hQ).1))
    · have h₄ : 4 ≤ m := by omega
      have hp₀ : ∃ t : ℤ_[3], ((a : ℚ) : ℚ_[3]) = (t : ℚ_[3]) := by
        exact ⟨(a : ℤ_[3]), by push_cast; rfl⟩
      exact False.elim (ha (by exact_mod_cast H.cube_other h₄ hm₁₆ hgap hp₀ hQ))
  · have hp₅ : 5 ≤ p := by have := Nat.odd_iff.mp hpodd; omega
    have h₁ := odd_plus_log_height_lower hm₂ ha hEven heq
    have h₂ := H.height_bound hm₂ hm₁₆ hp hp₅ ha hEven heq
    have hpB := odd_plus_prime_cutoff_of_height hm₂ hm₁₆ hw₃ h₂
    exact False.elim (H.finite_sieve hm₂ hm₁₆ hp hp₅ hpB hgap ha hEven (h₁.trans h₂) heq)

end HaiWalsh
