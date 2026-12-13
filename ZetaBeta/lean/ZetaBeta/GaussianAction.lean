module

public import ZetaBeta.PeriodAction
public import ZetaBeta.PrimeLogs
import ZetaBeta.Projections
import OAI.NumberTheory.Transcendence.Shared.CDer
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # The period action separates the weights -/

public noncomputable section

open Complex
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

/-- Lemma 3.2. The derivation in weight k is nonzero on its own coordinate. -/
theorem separating_derivation_at_i (h : PolylogVelocityTheorem) (k : ℕ) (hk : 2 ≤ k) :
    ∃ D : CDer, F1 ≤ D.constField ∧
      (∀ n : ℕ, 2 ≤ n →
        D (polylog n I) = if n = k then 2 * (n : ℂ) * projection n else 0) ∧
      D (polylog k I) ≠ 0 := by
  obtain ⟨D, hD, hval⟩ := derivation_at_i h k hk
  refine ⟨D, hD, hval, ?_⟩
  rw [hval k hk, ite_eq_left rfl]
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hn) (projection_ne_zero hk)

/-- In weight two the derivative of Li₂(i) is 8i times Catalan's constant. -/
theorem derivation_at_two (h : PolylogVelocityTheorem) :
    ∃ D : CDer, F1 ≤ D.constField ∧ D (polylog 2 I) = 8 * I * (beta 2 : ℂ) ∧
      ∀ n : ℕ, 2 ≤ n → n ≠ 2 → D (polylog n I) = 0 := by
  obtain ⟨D, hD, hval⟩ := derivation_at_i h 2 le_rfl
  refine ⟨D, hD, ?_, ?_⟩
  · have hp : projection 2 = 2 * I * (beta 2 : ℂ) := projection_eq (.inr 0)
    rw [hval 2 le_rfl, ite_eq_left rfl, hp, Nat.cast_ofNat]
    ring
  · intro n hn hne
    rw [hval n hn, ite_eq_right hne]

/-- The separating derivations give algebraic independence over the one-motive field. -/
theorem polylogs_over_F1 (h : PolylogVelocityTheorem) :
    AlgebraicIndependent F1 (fun j : ℕ => polylog (j + 2) I) := by
  apply CDer.algebraicIndependent_of_triangular (fun j : ℕ => j + 2)
  intro i
  obtain ⟨D, hD, hval, hne⟩ := separating_derivation_at_i h (i + 2) (by omega)
  refine ⟨D, hD, hne, ?_⟩
  intro j hji _
  rw [hval _ (by omega), ite_eq_right (by omega)]

theorem independent_of_period_action [OneKummerTheory] (h : PolylogVelocityTheorem)
    (hlog : Exponential.PiAndPrimeLogs) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) polylogFamily := by
  refine (periods_independent hlog).sumElim_of_tower (S := F1) ?_ (polylogs_over_F1 h)
  rintro x ⟨b, rfl⟩
  exact ⟨⟨periods b, periods_mem b⟩, rfl⟩

end ZetaBeta
