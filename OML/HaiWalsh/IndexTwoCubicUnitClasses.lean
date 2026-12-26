import OML.HaiWalsh.IndexTwoCubicNorm
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.ZMod.Basic

/-! The two representatives for norm-one units in the cubic order. -/

namespace HaiWalsh.IndexTwoCubic

open Polynomial

/-- Minus theta is a cubic unit with inverse eta. -/
noncomputable def negThetaUnit : Orderˣ :=
  Units.mkOfMulEqOne (-theta) eta (by rw [neg_mul, theta_mul_eta, neg_neg])

@[simp] theorem coe_negThetaUnit : (negThetaUnit : Order) = -theta := rfl

theorem norm_negThetaUnit : Algebra.norm ℤ (negThetaUnit : Order) = 1 := by
  simpa [coe_negThetaUnit] using norm_shifted_theta 0

private noncomputable def reduceThetaModFour : Order →+* ZMod 4 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 4)) 1 (by
    simp only [definingPolynomial, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
      eval₂_ofNat, eval₂_one, one_pow, mul_one]
    decide)

private theorem negTheta_not_square (x : Order) : -theta ≠ x^2 := by
  intro H
  have HC := congrArg reduceThetaModFour H
  have hθ : reduceThetaModFour theta = 1 := AdjoinRoot.lift_root _
  rw [map_neg, hθ, map_pow] at HC
  exact (by decide : ∀ a : ZMod 4, -(1 : ZMod 4) ≠ a^2) _ HC

/-- The norm-one units are cyclic, as supplied by the cubic unit rank. -/
def CyclicNormOneUnits : Prop :=
  ∃ g : Orderˣ, ∀ u : Orderˣ, Algebra.norm ℤ (u : Order) = 1 → ∃ j : ℤ, u = g^j

private theorem abs_zpow_eq_square (g : Orderˣ) {n : ℤ} (h : Even n) :
    ∃ x : Orderˣ, g^n = x^2 := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨g^j,by rw [zpow_add, pow_two]⟩

/-- A generator of the norm-one group gives the two square classes represented
by one and minus theta. -/
theorem normOne_square_classes (H : CyclicNormOneUnits) {u : Orderˣ}
    (hu : Algebra.norm ℤ (u : Order) = 1) :
    ∃ x : Order, (u : Order) = x^2 ∨ (u : Order) = (-theta)*x^2 := by
  obtain ⟨g,gen⟩ := H
  obtain ⟨k,hk⟩ := gen negThetaUnit norm_negThetaUnit
  have hkOdd : Odd k := by
    rcases Int.even_or_odd k with hc | hc
    · obtain ⟨x,hx⟩ := abs_zpow_eq_square g hc
      have HC := congrArg (fun y : Orderˣ => (y : Order)) (hk.trans hx)
      exact (negTheta_not_square (x : Order) HC).elim
    · exact hc
  obtain ⟨n,hn⟩ := gen u hu
  rcases Int.even_or_odd n with Hn | Hn
  · obtain ⟨x,hx⟩ := abs_zpow_eq_square g Hn
    exact ⟨x,Or.inl (congrArg (fun y : Orderˣ => (y : Order)) (hn.trans hx))⟩
  · have Hnk : Even (n-k) := by
      obtain ⟨a,ha⟩ := Hn
      obtain ⟨b,hb⟩ := hkOdd
      exact ⟨a-b,by omega⟩
    obtain ⟨x,hx⟩ := abs_zpow_eq_square g Hnk
    have H' : u = negThetaUnit * x^2 := by
      rw [hn,hk,← hx,← zpow_add]
      congr 1
      omega
    exact ⟨x,Or.inr (congrArg (fun y : Orderˣ => (y : Order)) H')⟩

end HaiWalsh.IndexTwoCubic
