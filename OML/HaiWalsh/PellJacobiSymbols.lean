import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! Quadratic reciprocity for the square-sum modulus in the Pell sign proof. -/

namespace HaiWalsh

open scoped NumberTheorySymbols

private theorem toNat_mod_cast {a : ℤ} {n : ℕ} (ha : 0 ≤ a) :
    (↑(a.toNat % n) : ℤ) = a % n := by
  rw [Int.natCast_emod, Int.toNat_of_nonneg ha]

private theorem jacobi_recip_one_mod_four {c g : ℤ} (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hcodd : Odd c) (hg₄ : g % 4 = 1) : J(c | g.toNat) = J(g | c.toNat) := by
  have hc' : Odd c.toNat := by
    rw [Nat.odd_iff]
    exact_mod_cast (toNat_mod_cast (n := 2) hc).trans (Int.odd_iff.mp hcodd)
  have hg' : g.toNat % 4 = 1 := by exact_mod_cast (toNat_mod_cast hg).trans hg₄
  simpa only [Int.toNat_of_nonneg hc, Int.toNat_of_nonneg hg] using
    jacobiSym.quadratic_reciprocity_one_mod_four' hc' hg'

private theorem jacobi_square_one {a c : ℤ} (hc : 0 ≤ c) (hab : IsCoprime a c) :
    J(a ^ 2 | c.toNat) = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.toNat_of_nonneg hc]
  exact Int.isCoprime_iff_gcd_eq_one.mp hab

/-- Reciprocity transfers both neighboring numerators for a sum-of-squares
modulus to the supplementary law at two. -/
theorem jacobi_sum_sq_add_sub {a b : ℤ} (hb : 0 < b) (hba : b < a)
    (hab : IsCoprime a b) (hodd : Odd (a + b)) (hg₄ : (a ^ 2 + b ^ 2) % 4 = 1) :
    J(a+b | (a^2+b^2).toNat) = J(2 | (a+b).toNat) ∧
      J(a-b | (a^2+b^2).toNat) = J(2 | (a-b).toNat) := by
  have step {c : ℤ} (hc : 0 ≤ c) (hcodd : Odd c) (hbc : IsCoprime b c)
      (hcongr : a^2+b^2 ≡ 2*b^2 [ZMOD c]) :
      J(c | (a^2+b^2).toNat) = J(2 | c.toNat) := by
    rw [jacobi_recip_one_mod_four hc (by positivity) hcodd hg₄]
    have he := jacobiSym.mod_left' (b := c.toNat) (by rwa [Int.toNat_of_nonneg hc] :
      (a^2+b^2) % (c.toNat : ℤ) = (2*b^2) % (c.toNat : ℤ))
    rw [he, jacobiSym.mul_left, jacobi_square_one hc hbc, mul_one]
  constructor
  · refine step (by omega) hodd ?_ ?_
    · simpa only [mul_one] using hab.symm.add_mul_left_right 1
    · exact Int.modEq_iff_dvd.mpr ⟨b-a, by ring⟩
  · refine step (by omega) (Int.odd_iff.mpr (by have := Int.odd_iff.mp hodd; omega)) ?_ ?_
    · simpa only [mul_neg_one, sub_eq_add_neg] using hab.symm.add_mul_left_right (-1)
    · exact Int.modEq_iff_dvd.mpr ⟨-(a+b), by ring⟩

/-- The factor of the numerator coprime to two contributes one to the Jacobi
symbol against the sum-of-squares modulus. -/
theorem jacobi_sum_sq_second {a b c : ℤ} {e : ℕ} (hc : 0 ≤ c) (hodd : Odd c)
    (hab : IsCoprime a b) (hfactor : b = 2^e*c) (hg₄ : (a ^ 2 + b ^ 2) % 4 = 1) :
    J(b | (a^2+b^2).toNat) = J(2 | (a^2+b^2).toNat)^e := by
  let G := (a^2+b^2).toNat
  have hcb : c ∣ b := hfactor ▸ dvd_mul_left c _
  have hac := hab.of_isCoprime_of_dvd_right hcb
  have hcG : J(c | G) = 1 := by
    change J(c | (a^2+b^2).toNat) = 1
    rw [jacobi_recip_one_mod_four hc (by positivity) hodd hg₄]
    have hm : a^2+b^2 ≡ a^2 [ZMOD c] := by
      obtain ⟨q, hq⟩ := hcb
      exact Int.modEq_iff_dvd.mpr ⟨-q*b, by rw [hq]; ring⟩
    rw [jacobiSym.mod_left' (b := c.toNat) (by rwa [Int.toNat_of_nonneg hc] :
      (a^2+b^2) % (c.toNat : ℤ) = a^2 % (c.toNat : ℤ))]
    exact jacobi_square_one hc hac
  change J(b | G) = J(2 | G)^e
  rw [hfactor, jacobiSym.mul_left, jacobiSym.pow_left, hcG, mul_one]

end HaiWalsh
