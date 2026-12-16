module

public import OML.ZetaBeta.GaussianSeries
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity
import Mathlib.Analysis.Complex.IsIntegral

/-! # Specializing the period theorem to the two primitive fourth roots -/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

/-- Identify the iterated integral in the period theorem with its convergent series. -/
theorem pathLi_eq {ξ : ℂˣ} (hz : ‖(ξ : ℂ)‖ = 1) {n : ℕ} (hn : 2 ≤ n) :
    pathLi (n - 1) ξ = polylog n ξ := by
  have hp := hasSum_pathLi hz.le (n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp
  exact hp.unique (polylog_hasSum hn hz)

/-- Only the identity field automorphism is needed at level four. -/
private theorem action_formula {k : ℕ} {V : GalC → CDer} (h : PolylogVelocity k V)
    {z : ℂ} (hz : ‖z‖ = 1) (hq : z ∈ qbar) (hs : z^2 = -1) (n : ℕ) (hn : 2 ≤ n) :
    V (RingEquiv.refl ℂ) (polylog n z) = if n = k then
      2 * (n : ℂ) * (polylog n z - (-1 : ℂ)^n * polylog n (conj z)) else 0 := by
  have hne : z ≠ 0 := by intro e; simp [e] at hz
  let ξ := Units.mk0 z hne
  have ho : IsOfFinOrder ξ := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, Units.ext ?_⟩
    change z^4 = 1
    rw [show 4 = 2 * 2 from rfl, pow_mul, hs]
    norm_num
  have e := h.formula (RingEquiv.refl ℂ) (n - 1) (ξ := ξ) (η := ξ) rfl hq ho
  rw [pathLi_eq (ξ := ξ) hz hn, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
    polylog_conj hn (show ‖(ξ : ℂ)‖ = 1 from hz)] at e
  exact e

/-- The identity automorphism gives a derivation supported in exactly one weight. -/
theorem derivation_at_i (h : PolylogVelocityTheorem) (k : ℕ) (hk : 2 ≤ k) :
    ∃ D : CDer, F1 ≤ D.constField ∧ ∀ n : ℕ, 2 ≤ n →
      D (polylog n I) = if n = k then 2 * (n : ℂ) * projection n else 0 := by
  obtain ⟨V, hV⟩ := h k hk
  have hq : I ∈ qbar := Complex.isIntegral_I ℚ
  refine ⟨V (RingEquiv.refl ℂ), hV.one _, ?_⟩
  intro n hn
  simpa only [projection, Complex.conj_I] using action_formula hV norm_I hq I_sq n hn

end ZetaBeta
