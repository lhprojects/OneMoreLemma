module

public import OML.ZetaBeta.Values

/-! # Finite polynomial evaluations in the defining real series -/

@[expose] public noncomputable section

namespace ZetaBeta

/-- X and Y stand for π and log 2. Z and B number the first M values of each series. -/
inductive Variable (M : ℕ)
  | X
  | Y
  | Z (j : Fin M)
  | B (j : Fin M)

def point {M : ℕ} : Variable M → ℂ
  | .X => Real.pi
  | .Y => Real.log 2
  | .Z j => ((∑' k : ℕ, 1 / (k + 1 : ℝ)^(2*j.val + 3) : ℝ) : ℂ)
  | .B j => ((∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^(2*j.val + 2) : ℝ) : ℂ)

private def includeVar {M : ℕ} : Variable M → (ℕ ⊕ ℕ) ⊕ Bool
  | .X => .inr false
  | .Y => .inr true
  | .Z j => .inl (.inl j.val)
  | .B j => .inl (.inr j.val)

private theorem includeVar_injective (M : ℕ) :
    Function.Injective (includeVar (M := M)) := by
  intro a b
  cases a <;> cases b <;> simp [includeVar, Fin.ext_iff]

theorem finite_of_independent (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) family)
    (M : ℕ) : AlgebraicIndependent (algebraicClosure ℚ ℂ) (point (M := M)) := by
  have he : point (M := M) = family ∘ includeVar := by
    funext v
    cases v <;> rfl
  rw [he]
  exact h.comp includeVar (includeVar_injective M)

end ZetaBeta
