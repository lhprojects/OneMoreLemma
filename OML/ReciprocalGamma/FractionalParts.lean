import FourRows.Table
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

/-! Identities on integer representatives of units modulo a common denominator. -/

namespace ReciprocalGamma
open FourRows

def reciprocal (n : ℕ) : ℚ := 1 / n

def reciprocalPoint (n : ℕ) (hn : 3 ≤ n) : Point :=
  ⟨n, 1, by decide, by omega, Nat.coprime_one_left _⟩

theorem reciprocal_den_dvd (n : ℕ) (hn : 3 ≤ n) : (reciprocal n).den ∣ n :=
  (reciprocalPoint n hn).den_dvd

theorem reciprocal_not_integral (n : ℕ) (hn : 3 ≤ n) : Int.fract (reciprocal n) ≠ 0 :=
  (reciprocalPoint n hn).fract_ne

def halfNumerator (d : ℕ) : ℕ := d / 2

theorem halfNumerator_spec {d : ℕ} (h : Odd d) : 2 * halfNumerator d + 1 = d := by
  obtain ⟨j, hj⟩ := h
  unfold halfNumerator
  omega

def halfPoint (d : ℕ) (hd : 3 ≤ d) (ho : Odd d) : Point := by
  have he := halfNumerator_spec ho
  refine ⟨d, halfNumerator d, by omega, by omega, ?_⟩
  have hl := Nat.gcd_dvd_left (halfNumerator d) d
  have hr := Nat.gcd_dvd_right (halfNumerator d) d
  have hm := Nat.dvd_mul_left_of_dvd hl 2
  have hsum : (halfNumerator d).gcd d ∣ 2 * halfNumerator d + 1 := he.symm ▸ hr
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hm).mpr hsum)

def row (n u : ℕ) : ℚ := Int.fract ((u : ℚ) / n) - 1 / 2

private theorem row_mod {n N : ℕ} (h : n ∣ N) (u : ℕ) : row n (u % N) = row n u := by
  simp only [row, Int.fract_div_natCast_eq_div_natCast_mod, Nat.mod_mod_of_dvd _ h]

theorem doubled_row {d u : ℕ} (hd : 3 ≤ d) (ho : Odd d) (hu : Nat.Coprime u (2 * d)) :
    row (2 * d) u = row d u + (Int.fract ((u : ℚ) * (halfPoint d hd ho).x) - 1 / 2) := by
  have hodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨j, hj⟩
    have h : 2 ∣ u := ⟨j, by omega⟩
    have hdiv := Nat.dvd_gcd h (dvd_mul_right 2 d)
    rw [hu.gcd_eq_one] at hdiv
    omega
  obtain ⟨k, hk⟩ := hodd
  let x : ℚ := (u : ℚ) / (2 * d : ℕ)
  let t := Int.fract x
  have hdQ : (d : ℚ) ≠ 0 := by positivity
  have ha : (halfPoint d hd ho).x = (1 : ℚ) / 2 - 1 / (2 * d : ℕ) := by
    change (halfNumerator d : ℚ) / d = 1 / 2 - 1 / (2 * d : ℕ)
    have h : (2 : ℚ) * halfNumerator d + 1 = d := by exact_mod_cast halfNumerator_spec ho
    push_cast
    field_simp
    linarith
  have hx₂ : (u : ℚ) / d = 2 * x := by dsimp [x]; push_cast; ring
  have hshift : (u : ℚ) * (halfPoint d hd ho).x = (k : ℚ) + (1 / 2 - x) := by
    rw [ha]
    have h : (u : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hk
    dsimp [x]
    linear_combination h / 2
  have ht₀ : 0 ≤ t := Int.fract_nonneg _
  have ht₁ : t < 1 := Int.fract_lt_one _
  have htne : t ≠ 1 / 2 := by
    intro ht
    have hrem : u % (2 * d) = d := by
      change Int.fract ((u : ℚ) / (2 * d : ℕ)) = 1 / 2 at ht
      rw [Int.fract_div_natCast_eq_div_natCast_mod] at ht
      push_cast at ht
      have h : (u % (2 * d) : ℚ) = d := by field_simp at ht; linarith
      exact_mod_cast h
    have hmod : u % d = 0 := by
      rw [← Nat.mod_mod_of_dvd u (dvd_mul_left d 2), hrem, Nat.mod_self]
    have hdiv : d ∣ u := Nat.dvd_of_mod_eq_zero hmod
    have hc : u.Coprime d := hu.of_dvd_right (dvd_mul_left d 2)
    have hg : d ∣ u.gcd d := Nat.dvd_gcd hdiv dvd_rfl
    rw [hc.gcd_eq_one] at hg
    have := Nat.dvd_one.mp hg
    omega
  have hfract : Int.fract (2 * x) = Int.fract (2 * t) := by
    rw [two_mul, two_mul, Int.fract_fract_add_fract]
  change t - 1 / 2 =
    (Int.fract ((u : ℚ) / d) - 1 / 2) + (Int.fract ((u : ℚ) * (halfPoint d hd ho).x) - 1 / 2)
  rw [hx₂, hfract, hshift, Int.fract_natCast_add, ← Int.fract_sub_fract]
  rcases lt_or_gt_of_ne htne with ht | ht
  · rw [Int.fract_eq_self.mpr (by constructor <;> linarith : 2 * t ∈ Set.Ico 0 1),
      Int.fract_eq_self.mpr (by constructor <;> linarith : 1 / 2 - t ∈ Set.Ico 0 1)]
    ring
  · have hleft : Int.fract (2 * t) = 2 * t - 1 := by
      rw [← Int.fract_sub_one (2 * t)]
      exact Int.fract_eq_self.mpr (by constructor <;> linarith)
    have hright : Int.fract (1 / 2 - t) = 1 / 2 - t + 1 := by
      rw [← Int.fract_add_one (1 / 2 - t)]
      exact Int.fract_eq_self.mpr (by constructor <;> linarith)
    rw [hleft, hright]
    ring

private theorem small_rows_finite :
    ∀ u : Fin 60, u.val.Coprime 60 →
      row 6 u = 2 * row 3 u ∧ row 12 u = row 3 u + row 4 u ∧
        row 30 u = row 3 u + row 5 u := by
  intro u
  fin_cases u <;> norm_num [row, Int.fract_div_natCast_eq_div_natCast_mod, Nat.Coprime]

theorem small_rows (u : ℕ) (hu : u.Coprime 60) :
    row 6 u = 2 * row 3 u ∧ row 12 u = row 3 u + row 4 u ∧
      row 30 u = row 3 u + row 5 u := by
  have hm : (u % 60).Coprime 60 := by
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact hu.symm
  simpa only [row_mod (by decide : 6 ∣ 60), row_mod (by decide : 3 ∣ 60),
    row_mod (by decide : 12 ∣ 60), row_mod (by decide : 4 ∣ 60), row_mod (by decide : 30 ∣ 60),
    row_mod (by decide : 5 ∣ 60)] using
    small_rows_finite ⟨u % 60, Nat.mod_lt _ (by decide)⟩ hm

end ReciprocalGamma
