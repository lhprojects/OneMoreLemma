import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

/-! Additive valuation consequences of the spectral contact product. -/

namespace HaiWalsh

variable {K : Type*} [Ring K] (val : AddValuation K (WithTop ℝ))

/-- The factorization of the contact product gives the sum of the two finite
valuations at odd primes with unit Pell value. -/
theorem spectral_contact_valuation_sum {u b b' r z : K} {A B R Z : ℝ}
    (hprod : (u-b)*(u-b') = 2*r*u*z^2) (h₂ : val 2 = 0) (hu : val u = 0)
    (hr : val r = R) (hz : val z = Z)
    (hA : val (u-b) = A) (hB : val (u-b') = B) :
    A+B = R+2*Z := by
  have hh := congrArg val hprod
  rw [pow_two, val.map_mul, hA, hB, val.map_mul, val.map_mul, val.map_mul,
    val.map_mul, h₂, hu, hr, hz, zero_add, add_zero] at hh
  have h : A+B = R+(Z+Z) := by exact_mod_cast hh
  linarith

private theorem contact_min_le {a b : K} {A B C : ℝ}
    (ha : val a = A) (hb : val b = B) (hdiff : val (a-b) = C) :
    min A B ≤ C := by
  have hh := val.map_sub a b
  rw [ha, hb, hdiff] at hh
  rcases le_total A B with h | h
  · rw [min_eq_left h]
    rw [min_eq_left (show (A : WithTop ℝ) ≤ B by exact_mod_cast h)] at hh
    exact_mod_cast hh
  · rw [min_eq_right h]
    rw [min_eq_right (show (B : WithTop ℝ) ≤ A by exact_mod_cast h)] at hh
    exact_mod_cast hh

/-- If the difference of the two contacts is a unit, one of the nonnegative
contact valuations is zero and the other equals their sum. -/
theorem spectral_contact_of_unit_difference {a b : K} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : val a = A) (hb : val b = B)
    (hdiff : val (a-b) = 0) :
    A = 0 ∨ B = 0 := by
  have hh := contact_min_le val ha hb (show val (a-b) = (↑(0 : ℝ) : WithTop ℝ) by exact hdiff)
  rcases le_total A B with h | h
  · rw [min_eq_left h] at hh
    exact Or.inl (le_antisymm hh hA)
  · rw [min_eq_right h] at hh
    exact Or.inr (le_antisymm hh hB)

private theorem contact_eq_of_lt {a b : K} {A B C : ℝ}
    (ha : val a = A) (hb : val b = B) (hdiff : val (a-b) = C) (h : A < B) :
    C = A := by
  have hh := val.map_sub_eq_of_lt_left (show val a < val b by
    rw [ha, hb]
    exact_mod_cast h)
  rw [ha, hdiff] at hh
  exact_mod_cast hh

/-- A difference valuation strictly beyond half the sum forces equal contact valuations. -/
theorem spectral_contact_equal_of_large_difference {a b : K} {A B C k : ℝ}
    (ha : val a = A) (hb : val b = B) (hdiff : val (a-b) = C)
    (hs : A+B = 2*k) (hk : k < C) :
    A = k ∧ B = k := by
  rcases lt_trichotomy A B with h | h | h
  · have hh := contact_eq_of_lt val ha hb hdiff h
    linarith
  · constructor <;> linarith
  · have hh := contact_eq_of_lt val hb ha ((val.map_sub_swap b a).trans hdiff) h
    linarith

/-- At three, when the difference has normalized valuation one, the contact
after the first loss either vanishes or is at least two. -/
theorem spectral_contact_three_after_loss {a b : K} {A B : ℝ} {k : ℕ}
    (ha : val a = A) (hb : val b = B) (hdiff : val (a-b) = 1)
    (hs : A+B = 2*(k : ℝ)) :
    max 0 (A-1) = 0 ∨ 2 ≤ max 0 (A-1) := by
  have hdiff' : val (a-b) = (↑(1 : ℝ) : WithTop ℝ) := hdiff
  rcases lt_trichotomy A B with h | h | h
  · have hh := contact_eq_of_lt val ha hb hdiff' h
    norm_num [← hh]
  · have hh := contact_min_le val ha hb hdiff'
    rw [min_eq_left h.le] at hh
    exact Or.inl (max_eq_left (sub_nonpos.mpr hh))
  · have hB := contact_eq_of_lt val hb ha ((val.map_sub_swap b a).trans hdiff') h
    have hk' : (1 : ℝ) < k := by linarith
    have hk'' : 1 < k := by exact_mod_cast hk'
    have htwo : (2 : ℝ) ≤ k := by exact_mod_cast hk''
    exact Or.inr ((show (2 : ℝ) ≤ A-1 by linarith).trans (le_max_right _ _))

/-- At three the same gap holds with the manuscript's logarithmic
normalization, in which the valuation of three is log three. -/
theorem spectral_contact_three_after_scaled_loss {a b : K} {A B L : ℝ} {k : ℕ}
    (hL : 0 < L) (ha : val a = A) (hb : val b = B) (hdiff : val (a-b) = L)
    (hs : A+B = 2*(k : ℝ)*L) :
    max 0 (A-L) = 0 ∨ 2*L ≤ max 0 (A-L) := by
  rcases lt_trichotomy A B with h | h | h
  · have hh := contact_eq_of_lt val ha hb hdiff h
    simp [← hh]
  · have hh := contact_min_le val ha hb hdiff
    rw [min_eq_left h.le] at hh
    exact Or.inl (max_eq_left (sub_nonpos.mpr hh))
  · have hB := contact_eq_of_lt val hb ha ((val.map_sub_swap b a).trans hdiff) h
    have H : 1*L < (k : ℝ)*L := by linarith only [hs,hB,h]
    have hk : (1 : ℝ) < k := lt_of_mul_lt_mul_right H hL.le
    have hk' : 1 < k := by exact_mod_cast hk
    have htwo : (2 : ℝ) ≤ k := by exact_mod_cast hk'
    have hKL := mul_le_mul_of_nonneg_right htwo hL.le
    exact Or.inr ((show 2*L ≤ A-L by linarith only [hB,hs,hKL]).trans (le_max_right _ _))

/-- The nonzero factor above five has the full square-root contribution
and at least half a unit from the discriminant. -/
theorem spectral_contact_five_after_scaled_loss {a b : K} {A B L : ℝ} {k d : ℕ}
    (hL : 0 ≤ L) (hk : 1 ≤ k) (hd : 1 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : val a = A) (hb : val b = B) (hdiff : val (a-b) = 0)
    (hs : A+B = (2*(k : ℝ)+(d : ℝ)/2)*L) :
    max 0 (A-L) = 0 ∨ 3*L/2 ≤ max 0 (A-L) := by
  rcases spectral_contact_of_unit_difference val hA hB ha hb hdiff with h | h
  · exact Or.inl (max_eq_left (by linarith))
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have H := mul_le_mul_of_nonneg_right
      (show (5/2 : ℝ) ≤ 2*(k : ℝ)+(d : ℝ)/2 by linarith only [hk', hd']) hL
    exact Or.inr ((show 3*L/2 ≤ A-L by linarith only [hs,h,H]).trans (le_max_right _ _))

end HaiWalsh
