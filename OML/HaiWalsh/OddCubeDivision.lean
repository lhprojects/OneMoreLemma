import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-! Eigenspace calculations in the repeated cubic division. -/

namespace HaiWalsh

/-- The relations between the cubic endomorphism and conjugation used in
the two successive divisions. -/
structure CubicDivisionRelations {G : Type*} [AddCommGroup G]
    (lambda c : G →+ G) : Prop where
  involution (x : G) : c (c x) = x
  anticommutes (x : G) : lambda (c x) = -c (lambda x)
  square (x : G) : lambda (lambda x) = -((3 : ℕ) • x)

namespace CubicDivisionRelations

variable {G : Type*} [AddCommGroup G] {lambda c : G →+ G}
    (H : CubicDivisionRelations lambda c)

include H

private theorem three_nsmul_eq_zero_of_kernel {g : G} (hg : lambda g = 0) : (3 : ℕ) • g = 0 := by
  have h := H.square g
  rw [hg, map_zero, eq_comm, neg_eq_zero] at h
  exact h

/-- A lift of a fixed class can be replaced by an anti-invariant lift of
the same class. -/
theorem exists_antiInvariant_lift {D y : G} (hD : c D = D) (hy : lambda y = D) :
    ∃ Y : G, lambda Y = D ∧ c Y = -Y := by
  have hkernel : lambda (y+c y) = 0 := by rw [map_add, H.anticommutes, hy, hD, add_neg_cancel]
  have hsum := H.three_nsmul_eq_zero_of_kernel hkernel
  refine ⟨2 • y+c y, ?_, ?_⟩
  · rw [map_add, map_nsmul, H.anticommutes, hy, hD]
    abel
  · apply eq_neg_iff_add_eq_zero.mpr
    rw [map_add, map_nsmul, H.involution]
    have h : 2 • c y+y+(2 • y+c y) = 3 • (y+c y) := by abel
    exact h.trans hsum

/-- A lift of an anti-invariant class can be replaced by a fixed lift. -/
theorem exists_invariant_lift {Y z : G} (hY : c Y = -Y) (hz : lambda z = Y) :
    ∃ Z : G, lambda Z = Y ∧ c Z = Z := by
  have hconj : lambda (c z) = Y := by rw [H.anticommutes, hz, hY, neg_neg]
  have hkernel : lambda (z-c z) = 0 := by rw [map_sub, hz, hconj, sub_self]
  have hdiff := H.three_nsmul_eq_zero_of_kernel hkernel
  refine ⟨2 • z-c z, ?_, ?_⟩
  · rw [map_sub, map_nsmul, hz, hconj]
    abel
  · apply sub_eq_zero.mp
    rw [map_sub, map_nsmul, H.involution]
    have h : (2 • c z-z)-(2 • z-c z) = -(3 • (z-c z)) := by abel
    rw [h, hdiff, neg_zero]

/-- The two compatible lifts produce a conjugation-fixed third of the
class. The second lift is supplied for the anti-invariant first lift. -/
theorem exists_invariant_third {D : G} (hD : c D = D)
    (hfirst : ∃ y, lambda y = D)
    (hsecond : ∀ Y, lambda Y = D → c Y = -Y → ∃ z, lambda z = Y) :
    ∃ W : G, c W = W ∧ 3 • W = D := by
  obtain ⟨y, hy⟩ := hfirst
  obtain ⟨Y, hY, hYa⟩ := H.exists_antiInvariant_lift hD hy
  obtain ⟨z, hz⟩ := hsecond Y hY hYa
  obtain ⟨Z, hZ, hZc⟩ := H.exists_invariant_lift hYa hz
  have h := H.square Z
  rw [hZ, hY] at h
  refine ⟨-Z, by rw [map_neg, hZc], ?_⟩
  calc
    _ = -(3 • Z) := by abel
    _ = D := h.symm

omit H in
/-- Absence of anti-invariant kernel elements makes the local lift unique
in that eigenspace. -/
theorem antiInvariant_lift_unique {Y₁ Y₂ : G}
    (hkernel : ∀ T, lambda T = 0 → c T = -T → T = 0)
    (h₁ : c Y₁ = -Y₁) (h₂ : c Y₂ = -Y₂) (he : lambda Y₁ = lambda Y₂) : Y₁ = Y₂ := by
  apply sub_eq_zero.mp
  apply hkernel
  · rw [map_sub, he, sub_self]
  · rw [map_sub, h₁, h₂]
    abel

end CubicDivisionRelations

end HaiWalsh
