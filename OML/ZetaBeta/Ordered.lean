module

public import OML.ZetaBeta.Finite

/-! # Finite polynomial evaluations in the order of the problem statement -/

@[expose] public noncomputable section

namespace ZetaBeta

/-- The first two positions are X and Y, followed by the Z block and the B block. -/
def variablePosition {M : ℕ} : Variable M → Fin (2*M + 2)
  | .X => 0
  | .Y => 1
  | .Z j => ⟨2 + j.val, by omega⟩
  | .B j => ⟨2 + M + j.val, by omega⟩

def variableEquiv (M : ℕ) : Variable M ≃ Fin (2*M + 2) := by
  apply Equiv.ofBijective variablePosition
  constructor
  · intro a b hab
    have he := congrArg Fin.val hab
    cases a <;> cases b <;> simp [variablePosition, Fin.ext_iff] at he ⊢ <;> omega
  · rintro ⟨i, hi⟩
    by_cases hx : i = 0
    · exact ⟨.X, by apply Fin.ext; simp [variablePosition, hx]⟩
    by_cases hy : i = 1
    · exact ⟨.Y, by apply Fin.ext; simp [variablePosition, hy]⟩
    by_cases hz : i < 2 + M
    · refine ⟨.Z ⟨i - 2, by omega⟩, Fin.ext ?_⟩
      change 2 + (i - 2) = i
      omega
    · refine ⟨.B ⟨i - (2 + M), by omega⟩, Fin.ext ?_⟩
      change 2 + M + (i - (2 + M)) = i
      omega

def orderedPoint {M : ℕ} : Fin (2*M + 2) → ℂ := point ∘ (variableEquiv M).symm

theorem orderedPoint_position {M : ℕ} (v : Variable M) :
    orderedPoint (variableEquiv M v) = point v :=
  congrArg point ((variableEquiv M).symm_apply_apply v)

@[simp] theorem orderedPoint_X (M : ℕ) :
    orderedPoint (M := M) 0 = (Real.pi : ℂ) :=
  orderedPoint_position (M := M) .X

@[simp] theorem orderedPoint_Y (M : ℕ) :
    orderedPoint (M := M) 1 = (Real.log 2 : ℂ) :=
  orderedPoint_position (M := M) .Y

@[simp] theorem orderedPoint_Z {M : ℕ} (j : Fin M) :
    orderedPoint (M := M) ⟨2 + j.val, by omega⟩ =
      ((∑' k : ℕ, 1 / (k + 1 : ℝ)^(2 * j.val + 3) : ℝ) : ℂ) :=
  orderedPoint_position (.Z j)

@[simp] theorem orderedPoint_B {M : ℕ} (j : Fin M) :
    orderedPoint (M := M) ⟨2 + M + j.val, by omega⟩ =
      ((∑' k : ℕ, (-1 : ℝ)^k / (2*k + 1)^(2 * j.val + 2) : ℝ) : ℂ) :=
  orderedPoint_position (.B j)

theorem ordered_of_independent (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) family)
    (M : ℕ) : AlgebraicIndependent (algebraicClosure ℚ ℂ) (orderedPoint (M := M)) :=
  (finite_of_independent h M).comp (variableEquiv M).symm (variableEquiv M).symm.injective

theorem ordered_polynomial_ne_zero_of_independent
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) family) {M : ℕ}
    (P : MvPolynomial (Fin (2*M + 2)) (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval (orderedPoint (M := M)) P ≠ 0 :=
  fun hp => hP ((ordered_of_independent h M).eq_zero_of_aeval_eq_zero P hp)

end ZetaBeta
