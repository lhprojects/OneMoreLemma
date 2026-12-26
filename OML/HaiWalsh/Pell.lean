import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

/-! The Pell parametrization, the coefficient recurrence, and its growth. -/

namespace HaiWalsh

def IsSolution (x y z s : ℤ) : Prop :=
  1 < x ∧ 0 < y ∧ 0 < z ∧ (s = -1 ∨ s = 1) ∧
    x ^ 2 - 1 = (y ^ 2 + 1) * (z ^ 2 + s) ^ 2

/-- The coefficient of the square root in the k-th power of the negative-norm unit. -/
def W {R : Type*} [Ring R] (y : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * y * W y (k + 1) + W y k

@[simp] theorem W_zero {R : Type*} [Ring R] (y : R) : W y 0 = 0 := rfl

@[simp] theorem W_one {R : Type*} [Ring R] (y : R) : W y 1 = 1 := rfl

theorem W_step {R : Type*} [Ring R] (y : R) (k : ℕ) :
    W y (k + 2) = 2 * y * W y (k + 1) + W y k := rfl

theorem map_W {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (y : R) (k : ℕ) :
    f (W y k) = W (f y) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih ih' =>
    have htwo : f (2 : R) = (2 : S) := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    simp [W_step, ih, ih', htwo]

def V {R : Type*} [Ring R] (y : R) (n : ℕ) : R := W y (2 * n)

def T {R : Type*} [Ring R] (y : R) (n : ℕ) : R := W y (2 * n + 1) - y * V y n

@[simp] theorem V_zero {R : Type*} [Ring R] (y : R) : V y 0 = 0 := rfl

@[simp] theorem T_zero {R : Type*} [Ring R] (y : R) : T y 0 = 1 := by simp [T]

theorem V_succ {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    V y (n + 1) = 2 * y * T y n + (2 * y ^ 2 + 1) * V y n := by
  unfold T V
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, W_step]
  ring

theorem T_succ {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    T y (n + 1) = (2 * y ^ 2 + 1) * T y n + (y ^ 2 + 1) * (2 * y) * V y n := by
  unfold T V
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
    show 2 * (n + 1) = 2 * n + 2 by omega]
  rw [W_step y (2 * n + 1), show 2 * n + 1 + 1 = 2 * n + 2 by omega, W_step y (2 * n)]
  ring

theorem V_one {R : Type*} [CommRing R] (y : R) : V y 1 = 2 * y := by
  simpa using V_succ y 0

theorem T_one {R : Type*} [CommRing R] (y : R) : T y 1 = 2 * y ^ 2 + 1 := by
  simpa using T_succ y 0

theorem V_two {R : Type*} [CommRing R] (y : R) : V y 2 = 8 * y ^ 3 + 4 * y := by
  change V y (1 + 1) = _
  rw [V_succ, T_one, V_one]
  ring

def fundamental (y : ℤ) : Pell.Solution₁ (y ^ 2 + 1) :=
  Pell.Solution₁.mk (2 * y ^ 2 + 1) (2 * y) (by ring)

theorem fundamental_isFundamental {y : ℤ} (hy : 0 < y) : Pell.IsFundamental (fundamental y) := by
  change 1 < 2 * y ^ 2 + 1 ∧ 0 < 2 * y ∧ _
  have hy_sq : 0 < y ^ 2 := by positivity
  refine ⟨by linarith, by positivity, ?_⟩
  intro a ha
  let u := |a.y|
  have hu₀ : 0 ≤ u := abs_nonneg _
  have hu_sq : u ^ 2 = a.y ^ 2 := sq_abs _
  have hp : a.x ^ 2 = (y * u) ^ 2 + u ^ 2 + 1 := by
    rw [a.prop_x, ← hu_sq]
    ring
  have hu : 0 < u := by
    by_contra! h
    have hzero : u = 0 := le_antisymm h hu₀
    simp [hzero] at hp
    omega
  have hlarge : 2 * y ≤ u := by
    by_contra! h
    have hfirst : y * u < a.x := by
      by_contra! hh
      have := pow_le_pow_left₀ (by omega : 0 ≤ a.x) hh 2
      nlinarith
    have hnext : y * u + 1 ≤ a.x := by omega
    have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ y * u + 1) hnext 2
    have hstrict := mul_lt_mul_of_pos_right h hu
    nlinarith
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * y) hlarge 2
  have hnonneg : 0 ≤ (y ^ 2 + 1) * (u ^ 2 - (2 * y) ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hsquare)
  change 2 * y ^ 2 + 1 ≤ a.x
  by_contra! h
  have hbad := pow_lt_pow_left₀ h (by omega : 0 ≤ a.x) (by decide : (2 : ℕ) ≠ 0)
  nlinarith

theorem fundamental_pow (y : ℤ) (n : ℕ) :
    ((fundamental y ^ n).x = T y n) ∧ ((fundamental y ^ n).y = V y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hx, hv⟩
    constructor
    · rw [pow_succ (fundamental y) n, Pell.Solution₁.x_mul, hx, hv, T_succ]
      simp [fundamental]; ring
    · rw [pow_succ (fundamental y) n, Pell.Solution₁.y_mul, hx, hv, V_succ]
      simp [fundamental]; ring

theorem parameterization {x y z s : ℤ} (h : IsSolution x y z s) :
    ∃ n : ℕ, 0 < n ∧ x = T y n ∧ z ^ 2 + s = V y n := by
  obtain ⟨hx, hy, hz, hs, he⟩ := h
  have hv : 0 ≤ z ^ 2 + s := by rcases hs with rfl | rfl <;> nlinarith
  let a := Pell.Solution₁.mk (d := y ^ 2 + 1) x (z ^ 2 + s) (by linarith only [he])
  obtain ⟨n, hn⟩ := (fundamental_isFundamental hy).eq_pow_of_nonneg
    (a := a) (by simpa [a] using (show 0 < x by omega)) (by simpa [a] using hv)
  have hxeq : x = (fundamental y ^ n).x := congrArg Pell.Solution₁.x hn
  have hveq : z ^ 2 + s = (fundamental y ^ n).y := congrArg Pell.Solution₁.y hn
  have hnpos : 0 < n := by
    by_contra! hn'
    have : n = 0 := by omega
    simp [this] at hxeq
    omega
  exact ⟨n, hnpos, hxeq.trans (fundamental_pow y n).1, hveq.trans (fundamental_pow y n).2⟩

theorem W_nonneg {y : ℤ} (hy : 0 ≤ y) (k : ℕ) : 0 ≤ W y k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih ih' => rw [W_step]; positivity

theorem W_growth {y : ℤ} (hy : 0 ≤ y) (k : ℕ) : (2 * y) ^ k ≤ W y (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, W_step]
    have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2 * y by positivity)
    linarith [W_nonneg hy k]

theorem V_growth {y : ℤ} (hy : 0 ≤ y) {n : ℕ} (hn : 0 < n) :
    (2 * y) ^ (2 * n - 1) ≤ V y n := by
  simpa only [V, show 2 * n - 1 + 1 = 2 * n by omega] using W_growth hy (2 * n - 1)

theorem exceptional_example : IsSolution 2177 4 23 (-1) := by
  norm_num [IsSolution]

end HaiWalsh
