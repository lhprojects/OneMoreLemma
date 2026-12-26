import OML.HaiWalsh.Indices

/-! The reduction of the fourth and fifth Pell indices to the rational point
lists used in the earlier low-index proof. The classification in Section 8
uses the disk exclusions in UnifiedDiskClassification instead. -/

namespace HaiWalsh

/-- The nonconstant part of the fourth-index curve equation, in the coordinate `u = 2y`. -/
def fourthIndexPolynomial {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 7 + 6 * u ^ 5 + 10 * u ^ 3 + 4 * u

/-- The nonconstant part of both fifth-index curve equations, in the coordinate `u = 2y`. -/
def fifthIndexPolynomial {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 9 + 8 * u ^ 7 + 21 * u ^ 5 + 20 * u ^ 3 + 5 * u

theorem V_four {R : Type*} [CommRing R] (y : R) :
    V y 4 = fourthIndexPolynomial (2 * y) := by
  change V y (2 + 2) = _
  rw [V_second_order, V_three, V_two]
  unfold fourthIndexPolynomial
  ring

theorem V_five {R : Type*} [CommRing R] (y : R) :
    V y 5 = fifthIndexPolynomial (2 * y) := by
  change V y (3 + 2) = _
  rw [V_second_order, V_four, V_three]
  unfold fourthIndexPolynomial fifthIndexPolynomial
  ring

/-- The affine part of the fourth-index rational point classification. -/
def IndexFourMinusRationalPointList : Prop :=
  ∀ u z : ℚ, z ^ 2 = fourthIndexPolynomial u + 1 → u = 0 ∧ (z = 1 ∨ z = -1)

/-- The positive-shift fifth-index curve has no affine rational point. -/
def IndexFivePlusRationalPointList : Prop :=
  ∀ u z : ℚ, z ^ 2 ≠ fifthIndexPolynomial u - 1

/-- The affine part of the negative-shift fifth-index rational point classification. -/
def IndexFiveMinusRationalPointList : Prop :=
  ∀ u z : ℚ, z ^ 2 = fifthIndexPolynomial u + 1 → u = 0 ∧ (z = 1 ∨ z = -1)

theorem index_four_plus_impossible {y z : ℤ} : z ^ 2 + 1 ≠ V y 4 := by
  intro h
  have h8 := (sign_congruence h).2 rfl
  have hne : ∀ a : ZMod 8, 2 * 4 * a ≠ 2 := by decide
  exact hne _ h8

theorem index_four_minus (hpoints : IndexFourMinusRationalPointList)
    {y z : ℤ} (hy : 0 < y) : z ^ 2 - 1 ≠ V y 4 := by
  intro h
  rw [V_four, fourthIndexPolynomial] at h
  have he : z ^ 2 = (2 * y) ^ 7 + 6 * (2 * y) ^ 5 + 10 * (2 * y) ^ 3 + 4 * (2 * y) + 1 :=
    sub_eq_iff_eq_add.mp h
  have hz := (hpoints (2 * y) z (by
    unfold fourthIndexPolynomial
    exact_mod_cast he)).1
  have hyQ : (0 : ℚ) < y := by exact_mod_cast hy
  linarith

theorem index_five_plus (hpoints : IndexFivePlusRationalPointList)
    {y z : ℤ} : z ^ 2 + 1 ≠ V y 5 := by
  intro h
  rw [V_five, fifthIndexPolynomial] at h
  have he : z ^ 2 =
      (2 * y) ^ 9 + 8 * (2 * y) ^ 7 + 21 * (2 * y) ^ 5 + 20 * (2 * y) ^ 3 + 5 * (2 * y) - 1 :=
    eq_sub_of_add_eq h
  exact hpoints (2 * y) z (by unfold fifthIndexPolynomial; exact_mod_cast he)

theorem index_five_minus (hpoints : IndexFiveMinusRationalPointList)
    {y z : ℤ} (hy : 0 < y) : z ^ 2 - 1 ≠ V y 5 := by
  intro h
  rw [V_five, fifthIndexPolynomial] at h
  have he : z ^ 2 =
      (2 * y) ^ 9 + 8 * (2 * y) ^ 7 + 21 * (2 * y) ^ 5 + 20 * (2 * y) ^ 3 + 5 * (2 * y) + 1 :=
    sub_eq_iff_eq_add.mp h
  have hu := (hpoints (2 * y) z (by unfold fifthIndexPolynomial; exact_mod_cast he)).1
  have hyQ : (0 : ℚ) < y := by exact_mod_cast hy
  linarith

theorem haiWalsh_exception_at_index_two :
    IsSolution 2177 4 23 (-1) ∧ (23 : ℤ) ^ 2 - 1 = V 4 2 := by
  norm_num [IsSolution, V_two]

/-- The original Hai–Walsh classification through index five, given the listed
integral and rational point results for the associated curves. -/
theorem haiWalsh_through_index_five
    (h2 : IndexTwoMinusPointList)
    (h3plus : ∀ u z : ℤ, z ^ 2 ≠ u ^ 5 + 4 * u ^ 3 + 3 * u - 1)
    (h3minus : ∀ u z : ℤ, z ^ 2 = u ^ 5 + 4 * u ^ 3 + 3 * u + 1 →
      u = 0 ∨ u = 1 ∨ u = 3)
    (h4minus : IndexFourMinusRationalPointList)
    (h5plus : IndexFivePlusRationalPointList) (h5minus : IndexFiveMinusRationalPointList)
    {x y z s : ℤ} {m : ℕ} (h : IsSolution x y z s) (hm : 0 < m) (hm₅ : m ≤ 5)
    (hV : z ^ 2 + s = V y m) :
    (m = 1 ∧ z ^ 2 + s = 2 * y ∧ x = 2 * y ^ 2 + 1) ∨
      (m = 2 ∧ x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1) := by
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (index_one h).mp hV⟩
  · exact Or.inr ⟨rfl, index_two h2 h hV⟩
  · rcases h.2.2.2.1 with rfl | rfl
    · exact (index_three_minus h3minus h.2.1 (by simpa [sub_eq_add_neg] using hV)).elim
    · exact (index_three_plus h3plus hV).elim
  · rcases h.2.2.2.1 with rfl | rfl
    · exact (index_four_minus h4minus h.2.1 (by simpa [sub_eq_add_neg] using hV)).elim
    · exact (index_four_plus_impossible hV).elim
  · rcases h.2.2.2.1 with rfl | rfl
    · exact (index_five_minus h5minus h.2.1 (by simpa [sub_eq_add_neg] using hV)).elim
    · exact (index_five_plus h5plus hV).elim

end HaiWalsh
