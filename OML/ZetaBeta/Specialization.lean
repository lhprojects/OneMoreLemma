module

public import OML.ZetaBeta.Values
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.TrivialIndex

/-!
# The characters of conductors one and four

The two copies of ℕ start at zero. They index ζ(2j + 3) and β(2j + 2).
The last two coordinates are π and the real logarithm of 2.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

namespace ZetaBeta

/-- Real series and analytic continuation agree in the range we use. -/
theorem zeta_series {n : ℕ} (hn : 2 ≤ n) :
    riemannZeta n = (zetaReal n : ℂ) := by
  have hre : 1 < (n : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < n from hn)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, zetaReal, Complex.ofReal_tsum]
  simp only [Complex.cpow_natCast]
  push_cast
  rfl

/-- The primitive odd character of conductor four at an even argument. -/
def betaIndex (j : ℕ) : DLIndex where
  n := 2*j + 2
  N := 4
  χ := DLIndex.four
  two_le := by omega
  positive := by decide
  prim := DLIndex.four_isPrimitive
  parity := by
    rw [DLIndex.four_neg_one, show 2*j + 2 - 1 = 2*j + 1 by omega, pow_succ, pow_mul]
    simp

/-- Restrict the L-series to odd integers. This extends the conductor-four
calculation in DLIndex.catalan_hasSum to every positive even argument. -/
theorem beta_hasSum (j : ℕ) :
    HasSum (fun k : ℕ => (-1 : ℂ)^k / (2*k + 1)^(2*j + 2)) (betaIndex j).val := by
  let oddEmbedding : ℕ → ℕ := fun k => 2*k + 1
  have inj : Function.Injective oddEmbedding := by
    intro a b h
    dsimp [oddEmbedding] at h
    omega
  let term : ℕ → ℂ := fun n => ((ZMod.χ₄ n : ℤ) : ℂ) / (n : ℂ)^(2*j + 2)
  have support : ∀ n ∉ Set.range oddEmbedding, term n = 0 := by
    intro n hn
    have even : n % 2 = 0 := by
      by_contra he
      exact hn ⟨n / 2, by dsimp [oddEmbedding]; omega⟩
    simp only [term, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left even, Int.cast_zero, zero_div]
  have h : HasSum term (betaIndex j).val := (betaIndex j).hasSum
  have eq : term ∘ oddEmbedding = fun k : ℕ => (-1 : ℂ)^k / (2*k + 1)^(2*j + 2) := by
    funext k
    dsimp [term, oddEmbedding]
    rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (2*k + 1) / 2 = k by omega]
    push_cast
    rfl
  rw [← eq]
  exact (inj.hasSum_iff support).mpr h

theorem beta_val (j : ℕ) : (betaIndex j).val = (beta (2*j + 2) : ℂ) := by
  rw [← (beta_hasSum j).tsum_eq, beta, Complex.ofReal_tsum]
  push_cast
  rfl

def specialIndex : ℕ ⊕ ℕ → DLIndex := Sum.elim DLIndex.zeta betaIndex

theorem specialValues_ne_zero (i : ℕ ⊕ ℕ) : specialValues i ≠ 0 := by
  have he : (specialIndex i).val = specialValues i := by
    cases i with
    | inl j =>
      have hz := zeta_series (show 2 ≤ 2*j + 3 by omega)
      push_cast at hz
      exact (DLIndex.zeta_val j).trans hz
    | inr j => exact beta_val j
  rw [← he]
  exact (specialIndex i).val_ne_zero

end ZetaBeta
