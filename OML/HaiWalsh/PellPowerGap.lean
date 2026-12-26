import OML.HaiWalsh.Pell
import Mathlib.RingTheory.Polynomial.Chebyshev

/-! Elementary separation of Pell coefficients from consecutive powers. -/

open Polynomial Polynomial.Chebyshev

namespace HaiWalsh

private theorem recurrence_step_bounds {a ε : ℤ} {p : ℕ → ℤ}
    (ha : 2 ≤ a) (hε : ε = -1 ∨ ε = 1) (hzero : p 0 = 1) (hone : p 1 = a)
    (hrec : ∀ n, p (n + 2) = a * p (n + 1) + ε * p n) (n : ℕ) :
    0 < p n ∧ (a - 1) * p n ≤ p (n + 1) ∧ p (n + 1) ≤ (a + 1) * p n := by
  induction n with
  | zero => simp [hzero, hone]
  | succ n ih =>
    obtain ⟨hp, hlo, hhi⟩ := ih
    have hmono : p n ≤ p (n + 1) := by
      nlinarith only [hlo, mul_nonneg (show 0 ≤ a - 2 by omega) hp.le]
    refine ⟨hp.trans_le hmono, ?_⟩
    change (a - 1) * p (n + 1) ≤ p (n + 2) ∧ p (n + 2) ≤ (a + 1) * p (n + 1)
    rw [hrec]
    rcases hε with rfl | rfl <;> constructor <;> linarith only [hmono, hp]

private theorem recurrence_endpoint_bounds {a : ℤ} {p : ℕ → ℤ} (ha : 2 ≤ a)
    (hone : p 1 = a)
    (hstep : ∀ n, (a - 1) * p n ≤ p (n + 1) ∧ p (n + 1) ≤ (a + 1) * p n)
    (n : ℕ) : a * (a - 1) ^ n ≤ p (n + 1) ∧ p (n + 1) ≤ a * (a + 1) ^ n := by
  induction n with
  | zero => simp [hone]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · calc
        a * (a - 1) ^ (n + 1) = (a - 1) * (a * (a - 1) ^ n) := by rw [pow_succ]; ring
        _ ≤ (a - 1) * p (n + 1) := mul_le_mul_of_nonneg_left ih.1 (by omega)
        _ ≤ p (n + 2) := (hstep (n + 1)).1
    · calc
        p (n + 2) ≤ (a + 1) * p (n + 1) := (hstep (n + 1)).2
        _ ≤ (a + 1) * (a * (a + 1) ^ n) := mul_le_mul_of_nonneg_left ih.2 (by omega)
        _ = a * (a + 1) ^ (n + 1) := by rw [pow_succ]; ring

private theorem recurrence_central_gap {a ε : ℤ} {p : ℕ → ℤ} (ha : 2 ≤ a)
    (hε : ε = -1 ∨ ε = 1) (hzero : p 0 = 1) (hone : p 1 = a)
    (hrec : ∀ n, p (n + 2) = a * p (n + 1) + ε * p n)
    (n : ℕ) : 2 * a ^ (n + 1) ≤ ε * (p (n + 3) - a ^ (n + 3)) := by
  let e (j : ℕ) := ε * (p j - a ^ j)
  have hsquare : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hstep (j : ℕ) : e (j + 2) = a * e (j + 1) + p j := by
    dsimp [e]
    rw [hrec, show j + 2 = j + 1 + 1 by omega, pow_succ a (j + 1)]
    linear_combination p j * hsquare
  change 2 * a ^ (n + 1) ≤ e (n + 3)
  induction n with
  | zero =>
    change 2 * a ^ 1 ≤ e 3
    rw [show 3 = 1 + 2 by decide, hstep, hstep 0, hzero, hone]
    simp [e, hone, two_mul]
  | succ n ih =>
    change 2 * a ^ (n + 2) ≤ e (n + 4)
    rw [show n + 4 = (n + 2) + 2 by omega, hstep, pow_succ a (n + 1)]
    have hp := (recurrence_step_bounds ha hε hzero hone hrec (n + 2)).1
    have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ a by omega)
    linarith only [hmul, hp]

private theorem shift_abs_of_adjacent_power_gap {lo w s value gap : ℤ} {d : ℕ}
    (hlo : 0 ≤ lo) (hw : 0 ≤ w) (hvalue : value = w ^ d + s)
    (hlower : lo ^ d + gap ≤ value) (hupper : value + gap ≤ (lo + 1) ^ d) : gap ≤ |s| := by
  by_cases h : w ≤ lo
  · have hpow := pow_le_pow_left₀ hw h d
    have hs := le_abs_self s
    linarith only [hpow, hs, hvalue, hlower]
  · have hpow := pow_le_pow_left₀ (show 0 ≤ lo + 1 by omega) (show lo + 1 ≤ w by omega) d
    have hs := neg_le_abs s
    linarith only [hpow, hs, hvalue, hupper]

theorem pell_coefficient_power_gap {a ε w s : ℤ} {p : ℕ → ℤ} {d : ℕ}
    (ha : 2 ≤ a) (hε : ε = -1 ∨ ε = 1) (hminus : ε = -1 → 4 ≤ a)
    (hzero : p 0 = 1) (hone : p 1 = a)
    (hrec : ∀ n, p (n + 2) = a * p (n + 1) + ε * p n)
    (hd : 3 ≤ d) (hw : 0 ≤ w) (hvalue : p d = w ^ d + s) :
    2 * (if ε = -1 then a - 1 else a) ^ (d - 2) ≤ |s| := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 3 := ⟨d - 3, by omega⟩
  rw [show n + 3 - 2 = n + 1 by omega]
  have hstep j := (recurrence_step_bounds ha hε hzero hone hrec j).2
  obtain ⟨hlower, hupper⟩ := recurrence_endpoint_bounds ha hone hstep (n + 2)
  have hcentral := recurrence_central_gap ha hε hzero hone hrec n
  rcases hε with hm | hp
  · have ha4 := hminus hm
    simp only [hm, ite_true] at hcentral ⊢
    refine shift_abs_of_adjacent_power_gap (lo := a - 1) (by omega) hw hvalue ?_ ?_
    · have haux : 2 * (a - 1) ^ (n + 1) ≤ (a - 1) ^ (n + 2) := by
        calc
          _ ≤ (a - 1) * (a - 1) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ a - 1 by omega) (pow_nonneg (by omega) _)
          _ = _ := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (a - 1) (n + 1)]; ring
      calc
        (a - 1) ^ (n + 3) + 2 * (a - 1) ^ (n + 1) ≤ (a - 1) ^ (n + 3) + (a - 1) ^ (n + 2) :=
          add_le_add (le_refl _) haux
        _ = a * (a - 1) ^ (n + 2) := by rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; ring
        _ ≤ p (n + 3) := hlower
    · have haux := pow_le_pow_left₀ (show 0 ≤ a - 1 by omega) (show a - 1 ≤ a by omega) (n + 1)
      rw [sub_add_cancel]
      linarith only [hcentral, haux]
  · simp only [hp, show (1 : ℤ) ≠ -1 by decide, ite_false, one_mul] at hcentral ⊢
    refine shift_abs_of_adjacent_power_gap (lo := a) (by omega) hw hvalue ?_ ?_
    · linarith only [hcentral]
    · have haux : 2 * a ^ (n + 1) ≤ (a + 1) ^ (n + 2) := by
        calc
          _ ≤ (a + 1) * (a + 1) ^ (n + 1) := mul_le_mul (show (2 : ℤ) ≤ a + 1 by omega)
            (pow_le_pow_left₀ (show 0 ≤ a by omega) (show a ≤ a + 1 by omega) (n + 1))
            (pow_nonneg (by omega) _) (by omega)
          _ = _ := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (a + 1) (n + 1)]; ring
      calc
        p (n + 3) + 2 * a ^ (n + 1) ≤ a * (a + 1) ^ (n + 2) + (a + 1) ^ (n + 2) :=
          add_le_add hupper haux
        _ = (a + 1) ^ (n + 3) := by rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; ring

theorem minus_degree_dvd_exponent_gap {y z s : ℤ} {d k : ℕ} (hy : 2 ≤ y) (hz : 0 ≤ z)
    (hd : 3 ≤ d) (hdiv : d ∣ k) (hvalue : (U ℤ (d : ℤ)).eval y = z ^ k + s) :
    2 * (2 * y - 1) ^ (d - 2) ≤ |s| := by
  obtain ⟨m, rfl⟩ := hdiv
  rw [Nat.mul_comm d m, pow_mul] at hvalue
  simpa using pell_coefficient_power_gap (a := 2 * y) (ε := -1)
    (p := fun j => (U ℤ (j : ℤ)).eval y) (by omega) (Or.inl rfl) (by omega)
    (by simp) (by simp) (fun n => by
      push_cast
      rw [U_add_two]
      simp [sub_eq_add_neg, mul_assoc]) hd (pow_nonneg hz _) hvalue

theorem plus_degree_dvd_exponent_gap {y z s : ℤ} {d k : ℕ} (hy : 1 ≤ y) (hz : 0 ≤ z)
    (hd : 3 ≤ d) (hdiv : d ∣ k) (hvalue : W y (d + 1) = z ^ k + s) :
    2 * (2 * y) ^ (d - 2) ≤ |s| := by
  obtain ⟨m, rfl⟩ := hdiv
  rw [Nat.mul_comm d m, pow_mul] at hvalue
  simpa using pell_coefficient_power_gap (a := 2 * y) (ε := 1)
    (p := fun j => W y (j + 1)) (by omega) (Or.inr rfl) (by omega)
    (by simp [W]) (by simp [W]) (fun n => by simpa using W_step y (n + 1))
    hd (pow_nonneg hz _) hvalue

end HaiWalsh
