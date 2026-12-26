import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The binary first-order expansion used in the quartic unit comparison. -/

namespace HaiWalsh

section UnitPower

variable {R : Type*} [CommRing R]

private theorem two_dvd_pow_sub_one {a : R} (ha : (2 : R) ∣ a-1) (n : ℕ) :
    (2 : R) ∣ a^n-1 := ha.trans (by simpa using sub_dvd_pow_sub_pow a 1 n)

private theorem binary_linear_power {a H δ : R} (ha : (2 : R) ∣ a-1)
    (hδ : (2 : R) ∣ δ) (n : ℕ) :
    ∃ B : R, (a+δ*H)^n = a^n+δ*B ∧ (2 : R) ∣ B-(n : R)*H := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B, he, hc⟩ := ih
    refine ⟨a*B + a^n*H + δ*B*H, ?_, ?_⟩
    · rw [pow_succ (a+δ*H), he, pow_succ a]
      ring
    · have h₁ := dvd_mul_of_dvd_left ha B
      have h₂ := dvd_mul_of_dvd_left (two_dvd_pow_sub_one ha n) H
      have h₃ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hδ B) H
      convert (((h₁.add hc).add h₂).add h₃) using 1
      push_cast
      ring

private theorem two_dvd_two_pow {n : ℕ} (hn : 0 < n) :
    (2 : R) ∣ (2 : R)^n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  exact dvd_mul_left _ _

private theorem two_power_linearized {a H : R} {j : ℕ} (ha : (2 : R) ∣ a-1)
    (hj : 0 < j) (hH : 2 ≤ j ∨ (2 : R) ∣ H^2) (k : ℕ) :
    ∃ B : R, (a+(2 : R)^j*H)^(2^k : ℕ) = a^(2^k : ℕ)+(2 : R)^(j+k)*B ∧
      (2 : R) ∣ B-H := by
  induction k with
  | zero => exact ⟨H, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨B, he, hc⟩ := ih
    let l := j+k
    have hl : 0 < l := by dsimp [l]; omega
    refine ⟨a^(2^k : ℕ)*B+(2 : R)^(l-1)*B^2, ?_, ?_⟩
    · have hp : (2 : R)^l = 2*(2 : R)^(l-1) := by
        nth_rewrite 1 [show l = (l-1)+1 by omega]
        rw [pow_succ, mul_comm]
      rw [pow_succ (2 : ℕ) k, pow_mul (a+(2 : R)^j*H) (2^k : ℕ) 2,
        pow_mul a (2^k : ℕ) 2, he, show j+(k+1) = l+1 by rfl, pow_succ (2 : R) l]
      change (a^(2^k : ℕ)+(2 : R)^l*B)^2 =
        (a^(2^k : ℕ))^2+((2 : R)^l*2)*(a^(2^k : ℕ)*B+(2 : R)^(l-1)*B^2)
      linear_combination ((2 : R)^l*B^2)*hp
    · have h₂ : (2 : R) ∣ (2 : R)^(l-1)*B^2 := by
        by_cases hl' : 1 < l
        · exact dvd_mul_of_dvd_left (two_dvd_two_pow (by omega)) _
        · have hs : (2 : R) ∣ H^2 := hH.resolve_left (by dsimp [l] at hl'; omega)
          have hb : (2 : R) ∣ B^2-H^2 := hc.trans (sub_dvd_pow_sub_pow B H 2)
          exact dvd_mul_of_dvd_right (by simpa only [sub_add_cancel] using hb.add hs) _
      have h₁ := dvd_mul_of_dvd_left (two_dvd_pow_sub_one ha (2^k : ℕ)) B
      convert ((h₁.add hc).add h₂) using 1
      ring

/-- After taking a power with odd part m, the first coefficient is unchanged
modulo two. The result includes the first squaring at precision one when
the square of that coefficient is even. -/
theorem indexTwo_binary_unit_power {a H : R} {j : ℕ} (ha : (2 : R) ∣ a-1)
    (hj : 0 < j) (hH : 2 ≤ j ∨ (2 : R) ∣ H^2) {m : ℕ} (hm : Odd m) (k : ℕ) :
    ∃ B : R, (a+(2 : R)^j*H)^(2^k*m : ℕ) = a^(2^k*m : ℕ)+(2 : R)^(j+k)*B ∧
      (2 : R) ∣ B-H := by
  obtain ⟨B, he, hc⟩ := two_power_linearized ha hj hH k
  obtain ⟨D, hd, hd'⟩ := binary_linear_power (two_dvd_pow_sub_one ha (2^k : ℕ))
    (two_dvd_two_pow (R := R) (n := j+k) (by omega)) m
  refine ⟨D, ?_, ?_⟩
  · rw [pow_mul, pow_mul, he, hd]
  · have hm' : (2 : R) ∣ (m : R)-1 := by
      obtain ⟨n, hn⟩ := hm
      refine ⟨(n : R), ?_⟩
      rw [hn]
      push_cast
      ring
    have h₃ := dvd_mul_of_dvd_left hm' B
    convert ((hd'.add h₃).add hc) using 1
    ring

end UnitPower

end HaiWalsh
