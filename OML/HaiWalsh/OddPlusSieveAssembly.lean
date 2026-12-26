import OML.HaiWalsh.OddPlusClassification
import OML.HaiWalsh.OddPlusHeightSpectral
import OML.HaiWalsh.OddPlusResidueSieve

/-! Reduction of the odd-prime exclusion to the bounded residue rows. -/

namespace HaiWalsh

open Polynomial

/-- All the local conditions at the primes and monic factors used by a row. -/
def PassesOddPlusResidueTests (m p i : ℕ) (a : ℤ) : Prop :=
  ∀ (q h : ℕ) [Fact q.Prime], 2 ≤ h → Even h →
    h ≤ (if m = 2 then 2000 else 5000) → q = h*p+1 →
    ∀ G : (ZMod q)[X], G.Monic → G ∣ (shiftedPellCurve m).map (Int.castRingHom (ZMod q)) →
      (G.eval (a : ZMod q))^h = 0 ∨ (G.eval (a : ZMod q))^h = (G.eval 0)^(i*h)

/-- An integral polynomial representing the global power form specializes
to the local form at each retained monic factor. -/
theorem passesOddPlusResidueTests_of_global_form {m p i : ℕ} {a : ℤ} {B : ℤ[X]}
    (he : shiftedPellCurve m ∣ C a-X-(-X)^i*B^p) :
    PassesOddPlusResidueTests m p i a := by
  intro q h _ hh _ _ hq G hG hD
  have H := hD.trans (Polynomial.map_dvd (Int.castRingHom (ZMod q)) he)
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_mul] at H
  exact odd_plus_factor_residue_test (by omega) hq hG H

/-- The arithmetic input for the global power forms, including the two
starting residues at the cubic index with exponent five. -/
def OddPlusSieveGlobalForms : Prop :=
  ∀ {a w : ℤ} {m p : ℕ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p → p < 3500 →
    (m = 2 → p < 110) → ¬ p ∣ 2*m-1 → a ≠ 0 → Even a →
    (shiftedPellCurve m).eval a = w^p →
    ∃ (i : ℕ) (B : ℤ[X]), i < p ∧
      (3 ≤ m → i = 1 ∧ 2*(p : ℤ)^2 ∣ a) ∧
      (m = 2 → p = 5 → (i = 0 ∧ a%50 = 22) ∨ (i = 1 ∧ a%50 = 0)) ∧
      shiftedPellCurve m ∣ C a-X-(-X)^i*B^p

/-- The exact bounded finite exclusions used by the residue sieve. -/
def OddPlusSieveFiniteExclusion : Prop :=
  ∀ {m p i : ℕ} {a : ℤ}, 2 ≤ m → m ≤ 16 → p.Prime → 5 ≤ p → p < 3500 →
    ¬ p ∣ 2*m-1 → Even a → i < p →
    (3 ≤ m → i = 1 ∧ 2*(p : ℤ)^2 ∣ a ∧ |a| < 2^174) →
    (m = 2 → p = 5 → |a| < 2^87 ∧ ((i = 0 ∧ a%50 = 22) ∨ (i = 1 ∧ a%50 = 0))) →
    (m = 2 → 7 ≤ p → p < 110 ∧ |a| < 2^58) →
    PassesOddPlusResidueTests m p i a → a = 0

private theorem abs_lt_two_pow_of_log_bound {a : ℤ} {T : ℝ} {n : ℕ}
    (ha : a ≠ 0) (hlog : Real.log |(a : ℝ)| < T)
    (hT : T < (n : ℝ)*Real.log 2) : |a| < (2 : ℤ)^n := by
  have hpos : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have H := hlog.trans hT
  rw [← Real.log_pow] at H
  have H' := Real.exp_lt_exp.mpr H
  rw [Real.exp_log hpos, Real.exp_log (by positivity)] at H'
  exact_mod_cast H'

private theorem abs_ordinate_ge_three {m p : ℕ} (hm : 2 ≤ m) (hp : 0 < p)
    {a w : ℤ} (ha : a ≠ 0) (he : Even a) (h : (shiftedPellCurve m).eval a = w^p) :
    3 ≤ |w| := by
  have hOdd := Int.odd_iff.mp (odd_ordinate_of_shiftedPellCurve hp he h)
  have hv := shiftedPellCurve_abs_gt_power hm ha he
  rw [h, abs_pow] at hv
  have ha₁ : 1 ≤ |a| := by have := abs_pos.mpr ha; omega
  have hw₁ : 1 < |w| := by
    by_contra! h
    have H := pow_le_pow_left₀ (abs_nonneg w) h p
    have H' : 1 ≤ |a|^(2*m-1) := one_le_pow₀ ha₁
    simp at H
    omega
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw] at hw₁ ⊢
    omega
  · rw [abs_of_neg hw] at hw₁ ⊢
    omega

/-- The sieve conclusion in Appendix K from the unit form and finite
exclusion inputs and the two-root spectral height data. -/
theorem odd_plus_sieve_of_bounded_rows (hheight : OddPlusHeightSpectralData)
    (hforms : OddPlusSieveGlobalForms) (hfinite : OddPlusSieveFiniteExclusion)
    {a w : ℤ} {m p : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 16) (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hgap : ¬ p ∣ 2*m-1) (ha : a ≠ 0) (he : Even a) :
    (shiftedPellCurve m).eval a ≠ w^p := by
  intro h
  obtain ⟨hl, hh, hfive, hseven⟩ := odd_plus_height_of_spectral_data hheight hm hm' hp hp₅ ha he h
  have hw := abs_ordinate_ge_three hm hp.pos ha he h
  have hpB := odd_plus_prime_cutoff_of_height hm hm' hw hh
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpC : m = 2 → p < 110 := by
    intro hm₂
    by_cases h5 : p = 5
    · omega
    · have hL := hseven hm₂ (by omega)
      have hW : (3 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast hw
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hW
      have hpR : (0 : ℝ) ≤ p := by positivity
      have hlog' := mul_le_mul_of_nonneg_left hlog hpR
      have hlog'' := mul_le_mul_of_nonneg_left (le_of_lt Real.log_three_gt_d9) hpR
      rw [hm₂, div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)] at hL
      by_contra! hlarge
      have hlarge' : (110 : ℝ) ≤ p := by exact_mod_cast hlarge
      norm_num at hL
      rw [Real.log_abs] at hlog'
      linarith
  obtain ⟨i, B, hi, hlarge, hsmall, hpoly⟩ :=
    hforms hm hm' hp hp₅ hpB hpC hgap ha he h
  have hbit : |a| < (2 : ℤ)^174 :=
    abs_lt_two_pow_of_log_bound ha (hl.trans hh) (by norm_num; linarith only [Real.log_two_gt_d9])
  refine ha (hfinite hm hm' hp hp₅ hpB hgap he hi ?_ ?_ ?_
    (passesOddPlusResidueTests_of_global_form hpoly))
  · intro hm₃
    exact ⟨(hlarge hm₃).1, (hlarge hm₃).2, hbit⟩
  · intro hm₂ hpEq
    exact ⟨abs_lt_two_pow_of_log_bound ha (hl.trans (hfive hm₂ hpEq))
      (by norm_num; linarith only [Real.log_two_gt_d9]),
      hsmall hm₂ hpEq⟩
  · intro hm₂ hpGe
    exact ⟨hpC hm₂, abs_lt_two_pow_of_log_bound ha (hl.trans (hseven hm₂ hpGe))
      (by norm_num; linarith only [Real.log_two_gt_d9])⟩

end HaiWalsh
