import OML.HaiWalsh.Indices
import Mathlib.Algebra.Polynomial.Eval.Degree
import OML.HaiWalsh.ShiftSignClassification
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! The revised classification from the two parts of the disk theorem. -/

namespace HaiWalsh

open Polynomial

local instance primeTwoUnifiedDisk : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The companion Pell polynomials in the argument (U=2y). -/
noncomputable def rungePellPolynomial : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | j + 2 => X * rungePellPolynomial (j + 1) + rungePellPolynomial j

theorem eval_rungePellPolynomial (y : ℤ) (j : ℕ) :
    (rungePellPolynomial j).eval (2 * y) = W y j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [rungePellPolynomial]
  | one => simp [rungePellPolynomial]
  | more j hj hj' =>
    simp only [rungePellPolynomial, W_step, eval_add, eval_mul, eval_X, hj, hj']

/-- The shifted Pell curve polynomial in the manuscript's abscissa. -/
noncomputable def shiftedPellCurve (m : ℕ) : ℤ[X] :=
  1 + rungePellPolynomial (2*m)

theorem eval_shiftedPellCurve (m : ℕ) (y : ℤ) :
    (shiftedPellCurve m).eval (2*y) = 1+V y m := by
  simp only [shiftedPellCurve, eval_add, eval_one, eval_rungePellPolynomial, V]

/-- The rational disk conclusion of the descent at the nineteen
nonexceptional indices. -/
def RegularShiftedPellDiskExclusion : Prop :=
  ∀ (m : ℕ), 3 ≤ m → m ≤ 23 → m ≠ 3 → m ≠ 6 →
    ∀ t z : ℚ, (∃ w : ℤ_[2], (t : ℚ_[2]) = 8 * (w : ℚ_[2])) →
      z^2 = (shiftedPellCurve m).eval₂ (Int.castRingHom ℚ) t → t = 0

/-- The integral disk conclusion of the height argument at indices three and six. -/
def ExceptionalShiftedPellDiskExclusion : Prop :=
  ∀ (m : ℕ), m = 3 ∨ m = 6 →
    ∀ t z : ℤ, (8 : ℤ) ∣ t → z^2 = (shiftedPellCurve m).eval t →
      t = 0 ∧ (z = 1 ∨ z = -1)

/-- The integer part of the uniform disk lemma follows by applying the
rational result to integers at the nonexceptional indices. -/
theorem shifted_pell_disk_integer
    (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion)
    {m : ℕ} (hm₃ : 3 ≤ m) (hm₂₃ : m ≤ 23) {t z : ℤ} (ht : (8 : ℤ) ∣ t)
    (hz : z^2 = (shiftedPellCurve m).eval t) : t = 0 := by
  by_cases hm : m = 3 ∨ m = 6
  · exact (hexceptional m hm t z ht hz).1
  have ht₂ : ∃ w : ℤ_[2], ((t : ℚ) : ℚ_[2]) = 8 * (w : ℚ_[2]) := by
    obtain ⟨k, rfl⟩ := ht
    refine ⟨(k : ℤ_[2]), ?_⟩
    push_cast
    rfl
  have hzQ : (z : ℚ)^2 = (shiftedPellCurve m).eval₂ (Int.castRingHom ℚ) (t : ℚ) := by
    have H := congrArg (Int.castRingHom ℚ) hz
    change (Int.castRingHom ℚ) (z^2) =
      (Int.castRingHom ℚ) ((shiftedPellCurve m).eval₂ (RingHom.id ℤ) t) at H
    rw [map_pow, Polynomial.hom_eval₂, RingHom.comp_id] at H
    exact H
  exact_mod_cast hregular m hm₃ hm₂₃ (fun h => hm (Or.inl h)) (fun h => hm (Or.inr h))
    t z ht₂ hzQ

/-- The complete negative-shift list from the revised disk argument, the
index-two list, and the bound of twenty-three. -/
theorem negative_shift_classification_of_disk
    (hbound : ∀ {x y z : ℤ} {m : ℕ}, IsSolution x y z (-1) →
      0 < m → z^2+(-1) = V y m → m ≤ 23)
    (h₂ : IndexTwoMinusPointList)
    (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion)
    {x y z : ℤ} :
    IsSolution x y z (-1) ↔
      (∃ t : ℤ, 1 ≤ t ∧ z = 2*t+1 ∧ y = 2*t*(t+1) ∧ x = 2*y^2+1) ∨
      (x = 2177 ∧ y = 4 ∧ z = 23) := by
  constructor
  · intro h
    obtain ⟨m, hm, _, hv⟩ := parameterization h
    have hm₂₃ := hbound h hm hv
    by_cases hm₁ : m = 1
    · exact Or.inl (negative_shift_index_one_family.mp ⟨h, hm₁ ▸ hv⟩)
    by_cases hm₂ : m = 2
    · obtain ⟨hx, hy, hz, _⟩ := index_two h₂ h (hm₂ ▸ hv)
      exact Or.inr ⟨hx, hy, hz⟩
    have h4 := negative_shift_four_dvd_of_neighbors h.2.1 hm hm₂₃ hv
    have h8 : (8 : ℤ) ∣ 2*y := by
      obtain ⟨k, rfl⟩ := h4
      exact ⟨k, by ring⟩
    have hz : z^2 = (shiftedPellCurve m).eval (2*y) := by
      rw [eval_shiftedPellCurve, ← hv]
      ring
    have hy := shifted_pell_disk_integer hregular hexceptional (by omega) hm₂₃ h8 hz
    have := h.2.1
    omega
  · rintro (hf | ⟨rfl, rfl, rfl⟩)
    · exact (negative_shift_index_one_family.mpr hf).1
    · exact exceptional_example

end HaiWalsh
