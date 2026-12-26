import OML.HaiWalsh.Pell
import Mathlib.Data.ZMod.Basic

/-! The first two indices and the congruence restrictions at all indices. -/

namespace HaiWalsh

theorem V_second_order {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    V y (n + 2) = (4 * y ^ 2 + 2) * V y (n + 1) - V y n := by
  change V y (n + 1 + 1) = _
  rw [V_succ y (n + 1), V_succ y n, T_succ y n]
  ring

theorem V_mod_eight (y : ZMod 8) (n : ℕ) :
    V y n = 2 * (n : ZMod 8) * y := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [V_one]
  | more n ih ih' =>
    rw [V_second_order, ih, ih']
    push_cast
    linear_combination
      ((n : ZMod 8) * y ^ 3 + y ^ 3) * (by decide : (8 : ZMod 8) = 0)

theorem sign_congruence {n : ℕ} {y z s : ℤ} (hv : z ^ 2 + s = V y n) :
    (s = -1 → 2 * (n : ZMod 8) * (y : ZMod 8) = 0) ∧
      (s = 1 → 2 * (n : ZMod 8) * (y : ZMod 8) = 2) := by
  have hcast : (z : ZMod 8) ^ 2 + (s : ZMod 8) = 2 * (n : ZMod 8) * (y : ZMod 8) := by
    have h := congrArg (Int.castRingHom (ZMod 8)) hv
    rw [show (Int.castRingHom (ZMod 8)) (V y n) = V (y : ZMod 8) n from
      map_W (Int.castRingHom (ZMod 8)) y (2 * n), V_mod_eight] at h
    simpa using h
  have hm : ∀ a b : ZMod 8, a ^ 2 - 1 = 2 * b → 2 * b = 0 := by decide
  have hp : ∀ a b : ZMod 8, a ^ 2 + 1 = 2 * b → 2 * b = 2 := by decide
  constructor
  · intro hs'
    rw [mul_assoc]
    apply hm (z : ZMod 8)
    simpa [hs', sub_eq_add_neg, mul_assoc] using hcast
  · intro hs'
    rw [mul_assoc]
    apply hp (z : ZMod 8)
    simpa [hs', mul_assoc] using hcast

theorem index_one {x y z s : ℤ} (h : IsSolution x y z s) :
    z ^ 2 + s = V y 1 ↔ z ^ 2 + s = 2 * y ∧ x = 2 * y ^ 2 + 1 := by
  rw [V_one]
  refine ⟨fun hv => ⟨hv, ?_⟩, And.left⟩
  have he := h.2.2.2.2
  rw [hv] at he
  have hm : (x - (2 * y ^ 2 + 1)) * (x + (2 * y ^ 2 + 1)) = 0 := by
    nlinarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by have := h.1; positivity))

def IndexTwoMinusPointList : Prop :=
  ∀ u z : ℤ, z ^ 2 = u ^ 3 + 2 * u + 1 →
    (u = 0 ∧ (z = 1 ∨ z = -1)) ∨
    (u = 1 ∧ (z = 2 ∨ z = -2)) ∨
    (u = 8 ∧ (z = 23 ∨ z = -23))

theorem index_two_plus_impossible {y z : ℤ} : z ^ 2 + 1 ≠ V y 2 := by
  intro h
  have h8 := (sign_congruence h).2 rfl
  have hne : ∀ a : ZMod 8, 2 * 2 * a ≠ 2 := by decide
  exact hne _ h8

theorem index_two (hintegral : IndexTwoMinusPointList) {x y z s : ℤ}
    (h : IsSolution x y z s) (hV : z ^ 2 + s = V y 2) :
    x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1 := by
  obtain ⟨hx, hy, hz, hs, he⟩ := h
  rcases hs with rfl | rfl
  · rw [V_two] at hV
    have hc : z ^ 2 = (2 * y) ^ 3 + 2 * (2 * y) + 1 := by nlinarith only [hV]
    obtain h | h | h := hintegral (2 * y) z hc
    · omega
    · omega
    · have hyy : y = 4 := by omega
      have hzz : z = 23 := by omega
      subst y; subst z
      norm_num at he
      have hf : (x - 2177) * (x + 2177) = 0 := by nlinarith only [he]
      rcases mul_eq_zero.mp hf <;> omega
  · exact (index_two_plus_impossible hV).elim

theorem V_three {R : Type*} [CommRing R] (y : R) :
    V y 3 = (2 * y) ^ 5 + 4 * (2 * y) ^ 3 + 3 * (2 * y) := by
  change V y (1 + 2) = _
  rw [V_second_order, V_two, V_one]
  ring

theorem index_three_plus (hpoints : ∀ u z : ℤ, z ^ 2 ≠ u ^ 5 + 4 * u ^ 3 + 3 * u - 1)
    {y z : ℤ} : z ^ 2 + 1 ≠ V y 3 := by
  intro h
  rw [V_three] at h
  exact hpoints (2 * y) z (by linarith only [h])

theorem index_three_minus
    (hpoints : ∀ u z : ℤ, z ^ 2 = u ^ 5 + 4 * u ^ 3 + 3 * u + 1 →
      u = 0 ∨ u = 1 ∨ u = 3)
    {y z : ℤ} (hy : 0 < y) : z ^ 2 - 1 ≠ V y 3 := by
  intro h
  rw [V_three] at h
  rcases hpoints (2 * y) z (by linarith only [h]) with h0 | h1 | h3 <;> omega

end HaiWalsh
