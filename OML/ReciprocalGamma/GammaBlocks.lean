import OML.ReciprocalGamma.Conditional
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! The three blocks of exceptional Gamma values, up to algebraic factors. -/

noncomputable section
namespace ReciprocalGamma
open OAI.NumberTheory.Transcendence
open Set IntermediateField

def exceptionalDenominators : Finset ℕ := {2, 3, 4, 5, 6, 12, 30}

/-- A denominator's block generator. Outside the exceptional set each denominator is its own anchor. -/
def blockAnchor (n : ℕ) : ℕ :=
  if n = 3 ∨ n = 6 then 2 else if n = 12 then 4 else if n = 30 then 5 else n

def blockExponent (n : ℕ) : ℕ :=
  if n = 6 then 2 else if n = 3 ∨ n = 12 ∨ n = 30 then 1 else 0

def gammaRatio : ℂ := gammaReciprocal 3 / gammaReciprocal 2

theorem gammaRatio_ne_zero : gammaRatio ≠ 0 :=
  div_ne_zero (gammaReciprocal_ne_zero (by decide)) (gammaReciprocal_ne_zero (by decide))

theorem gamma_two_sq : gammaReciprocal 2 ^ 2 = (Real.pi : ℂ) := by
  have h : gammaReciprocal 2 = (Real.Gamma (1 / 2) : ℂ) := by
    unfold gammaReciprocal reciprocal
    rw [← Complex.Gamma_ofReal]
    congr 1
    norm_num
  rw [h, ← Complex.ofReal_pow, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]

private theorem ratio_eq (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) {m : ℕ} (hm : 0 < m)
    (a : qbar) (h : x ^ m = (a : ℂ) * y ^ m) :
    ∃ c : qbar, c ≠ 0 ∧ x = (c : ℂ) * y := by
  have hpow : (x / y) ^ m = (a : ℂ) := by
    rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
  have halg : IsAlgebraic ℚ (x / y) :=
    IsAlgebraic.of_pow hm (hpow ▸ mem_algebraicClosure_iff.mp a.property)
  let c : qbar := ⟨x / y, mem_algebraicClosure_iff.mpr halg⟩
  exact ⟨c, fun he ↦ div_ne_zero hx hy (congrArg Subtype.val he),
    (div_mul_cancel₀ _ hy).symm⟩

theorem gamma_block_monomials (gauss : GaussMultiplication) :
    ∃ c : ℕ → qbar, (∀ n, c n ≠ 0) ∧ ∀ n,
      gammaReciprocal n = (c n : ℂ) *
        (gammaReciprocal (blockAnchor n) * gammaRatio ^ blockExponent n) := by
  obtain ⟨a, b, d, _, _, _, ha, hb, hd⟩ := gamma_monomial_relations_of_gauss gauss
  let g := gammaReciprocal
  have hg (n : ℕ) (hn : 0 < n) : g n ≠ 0 := gammaReciprocal_ne_zero hn
  have h₂ := hg 2 (by decide)
  have hp := gamma_two_sq
  change g 2 ^ 2 = (Real.pi : ℂ) at hp
  have h₃ : g 3 = g 2 * gammaRatio := by
    unfold gammaRatio
    change g 3 = g 2 * (g 3 / g 2)
    field_simp
  have h₆ : g 6 ^ 2 = (a : ℂ) * (g 2 * gammaRatio ^ 2) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    calc
      g 2 ^ 2 * g 6 ^ 2 = (a : ℂ) * g 3 ^ 4 := hp ▸ ha
      _ = g 2 ^ 2 * ((a : ℂ) * (g 2 * gammaRatio ^ 2) ^ 2) := by rw [h₃]; ring
  have hrec (z n : ℕ) (v : qbar)
      (h : (Real.pi : ℂ) * g z ^ 4 = (v : ℂ) * (g 6 ^ 2 * g n ^ 4)) :
      g z ^ 4 = ((a * v : qbar) : ℂ) * (g n * gammaRatio) ^ 4 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    calc
      g 2 ^ 2 * g z ^ 4 = (v : ℂ) * (g 6 ^ 2 * g n ^ 4) := hp ▸ h
      _ = _ := by rw [h₆]; push_cast; ring
  have hy (n : ℕ) (hn : 0 < n) (m : ℕ) : g n * gammaRatio ^ m ≠ 0 :=
    mul_ne_zero (hg n hn) (pow_ne_zero _ gammaRatio_ne_zero)
  obtain ⟨c₆, hc₆, e₆⟩ := ratio_eq _ _ (hg 6 (by decide)) (hy 2 (by decide) 2)
    (by decide : 0 < 2) a h₆
  obtain ⟨c₁₂, hc₁₂, e₁₂⟩ := ratio_eq _ _ (hg 12 (by decide))
    (mul_ne_zero (hg 4 (by decide)) gammaRatio_ne_zero) (by decide : 0 < 4) (a * b)
    (hrec 12 4 b hb)
  obtain ⟨c₃₀, hc₃₀, e₃₀⟩ := ratio_eq _ _ (hg 30 (by decide))
    (mul_ne_zero (hg 5 (by decide)) gammaRatio_ne_zero) (by decide : 0 < 4) (a * d)
    (hrec 30 5 d hd)
  let c (n : ℕ) := if n = 6 then c₆ else if n = 12 then c₁₂ else if n = 30 then c₃₀ else 1
  refine ⟨c, fun n ↦ by unfold c; split_ifs <;> first | assumption | exact one_ne_zero, fun n ↦ ?_⟩
  rcases eq_or_ne n 6 with rfl | h₆'
  · simpa [c, blockAnchor, blockExponent] using e₆
  rcases eq_or_ne n 12 with rfl | h₁₂
  · simpa [c, blockAnchor, blockExponent] using e₁₂
  rcases eq_or_ne n 30 with rfl | h₃₀
  · simpa [c, blockAnchor, blockExponent] using e₃₀
  rcases eq_or_ne n 3 with rfl | h₃'
  · simpa [c, blockAnchor, blockExponent] using h₃
  · simp [c, blockAnchor, blockExponent, h₆', h₁₂, h₃₀, h₃']

end ReciprocalGamma
