import OML.HaiWalsh.NeighborPellCongruence
import Mathlib.Data.ZMod.Basic

/-! The normalized constant coefficient at an odd Pell exponent. -/

namespace HaiWalsh

open QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- At exponent (2j+1), the constant coefficient is the parameter times
this quotient. The recurrence also defines it when the parameter is zero. -/
def oddPellConstantQuotient (y : R) : ℕ → R
  | 0 => 1
  | j+1 => (2*y^2+1) * oddPellConstantQuotient y j + 2*(y^2+1)*W y (2*j+1)

theorem map_oddPellConstantQuotient {S : Type*} [CommRing S] (f : R →+* S) (y : R) (j : ℕ) :
    f (oddPellConstantQuotient y j) = oddPellConstantQuotient (f y) j := by
  induction j with
  | zero => simp [oddPellConstantQuotient]
  | succ j ih => simp [oddPellConstantQuotient, ih, map_W, map_ofNat]

theorem pellUnit_sq (y : R) :
    pellUnit y ^ 2 = ⟨2*y^2+1, 2*y⟩ := by
  rw [pow_two]
  ext
  · change y*y+(y^2+1)*1*1 = 2*y^2+1
    ring
  · change y*1+1*y+0*1*1 = 2*y
    ring

/-- The normalized quotient multiplies back to the odd constant coefficient. -/
theorem pell_odd_constant_eq (y : R) (j : ℕ) :
    (pellUnit y ^ (2*j+1)).re = y * oddPellConstantQuotient y j := by
  induction j with
  | zero => simp [pellUnit, oddPellConstantQuotient]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add, re_mul, ih,
      (pell_pow_coords y (2*j+1)).2, pellUnit_sq]
    change y * oddPellConstantQuotient y j * (2*y^2+1) +
        (y^2+1) * W y (2*j+1) * (2*y) =
      y * ((2*y^2+1) * oddPellConstantQuotient y j + 2*(y^2+1)*W y (2*j+1))
    ring

theorem oddPellConstantQuotient_pos {y : ℤ} (hy : 0 < y) (j : ℕ) :
    0 < oddPellConstantQuotient y j := by
  induction j with
  | zero => simp [oddPellConstantQuotient]
  | succ j ih =>
    rw [oddPellConstantQuotient]
    have := W_nonneg hy.le (2*j+1)
    positivity

private theorem W_odd_succ (y : R) (j : ℕ) :
    W y (2*(j+1)+1) =
      2*y^2*oddPellConstantQuotient y j + (2*y^2+1)*W y (2*j+1) := by
  rw [← (pell_pow_coords y _).2, show 2*(j+1)+1 = (2*j+1)+2 by omega,
    pow_add, im_mul, pell_odd_constant_eq, (pell_pow_coords y (2*j+1)).2, pellUnit_sq]
  change y * oddPellConstantQuotient y j * (2*y) + W y (2*j+1) * (2*y^2+1) +
      0 * W y (2*j+1) * (2*y) = _
  ring

private theorem pell_mod_four (y : ZMod 4) (hy : y^2 = 1) (j : ℕ) :
    oddPellConstantQuotient y j = 2*(j : ZMod 4)+1 ∧
      W y (2*j+1) = 1 ∧ T y j = (-1)^j := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  induction j with
  | zero => simp [oddPellConstantQuotient]
  | succ j ih =>
    obtain ⟨hq, hw, ht⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [oddPellConstantQuotient, hq, hw, hy, Nat.cast_succ]
      linear_combination (j : ZMod 4) * h4 + h4
    · rw [W_odd_succ, hq, hw, hy]
      linear_combination (j : ZMod 4) * h4 + h4
    · rw [T_succ, ht, hy, pow_succ (-1 : ZMod 4) j]
      linear_combination (((-1 : ZMod 4)^j) + y*V y j) * h4

/-- The three modulo-four identities used by the constant coefficient test. -/
theorem odd_pell_constant_mod_four {y : ℤ} (hy : Odd y) (j : ℕ) :
    (oddPellConstantQuotient y j ≡ 2*(j : ℤ)+1 [ZMOD 4]) ∧
      (W y (2*j+1) ≡ 1 [ZMOD 4]) ∧ (T y j ≡ (-1)^j [ZMOD 4]) := by
  have hy₀ := Int.odd_iff.mp hy
  have hy₄ : y % 4 = 1 ∨ y % 4 = 3 := by omega
  have hs : (y : ZMod 4)^2 = 1 := by
    rcases hy₄ with h | h
    · rw [(ZMod.intCast_eq_intCast_iff' y 1 4).mpr (by simpa using h)]
      decide
    · rw [(ZMod.intCast_eq_intCast_iff' y 3 4).mpr (by simpa using h)]
      decide
  obtain ⟨hq, hw, ht⟩ := pell_mod_four _ hs j
  have hmap (n : ℕ) : (↑(W y n) : ZMod 4) = W (y : ZMod 4) n :=
    map_W (Int.castRingHom (ZMod 4)) y n
  refine ⟨?_, ?_, ?_⟩
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 4).mp
    have hq' := map_oddPellConstantQuotient (Int.castRingHom (ZMod 4)) y j
    push_cast
    exact hq'.trans hq
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 4).mp
    exact (hmap _).trans hw
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 4).mp
    unfold T V at ht ⊢
    push_cast
    simpa only [hmap] using ht

end HaiWalsh
