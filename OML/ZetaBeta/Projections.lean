module

public import OML.ZetaBeta.GaussianSeries
public import OAI.NumberTheory.Transcendence.Basic
import OML.ZetaBeta.Specialization
import Mathlib.Analysis.Complex.IsIntegral

/-! # The nonvanishing conjugation components in each weight -/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence

namespace ZetaBeta

def weight : ℕ ⊕ ℕ → ℕ := Sum.elim (fun j => 2*j + 3) (fun j => 2*j + 2)

theorem weight_ge (i : ℕ ⊕ ℕ) : 2 ≤ weight i := by
  cases i <;> simp [weight]

theorem weight_injective : Function.Injective weight := by
  rintro (a | a) (b | b) h <;> simp [weight] at h ⊢ <;> omega

theorem weight_surjective {n : ℕ} (hn : 2 ≤ n) : ∃ i, weight i = n := by
  by_cases he : n % 2 = 0
  · exact ⟨.inr ((n - 2) / 2), by simp [weight]; omega⟩
  · exact ⟨.inl ((n - 3) / 2), by simp [weight]; omega⟩

def factor : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun j => zetaFactor (2*j + 3)) (fun _ => 2 * I)

theorem factor_mem (i : ℕ ⊕ ℕ) : factor i ∈ qbar := by
  cases i with
  | inl j =>
    have h : (2 : ℂ) / 2^(2*j + 3) ∈ qbar :=
      qbar.div_mem (by simp) (pow_mem (show (2 : ℂ) ∈ qbar by simp) _)
    exact qbar.mul_mem h (qbar.sub_mem h qbar.one_mem)
  | inr j => exact qbar.mul_mem (by simp) (show I ∈ qbar from Complex.isIntegral_I ℚ)

theorem factor_ne_zero (i : ℕ ⊕ ℕ) : factor i ≠ 0 := by
  cases i with
  | inl j => exact zetaFactor_ne_zero (show 2 ≤ 2*j + 3 by omega)
  | inr j => exact mul_ne_zero (by norm_num) I_ne_zero

theorem projection_eq (i : ℕ ⊕ ℕ) :
    projection (weight i) = factor i * specialValues i := by
  cases i with
  | inl j =>
    have e : (-1 : ℂ)^(2*j + 3) = -1 := by rw [pow_add, pow_mul]; norm_num
    have h := polylog_add (show 2 ≤ 2*j + 3 by omega)
    simpa [projection, weight, e, factor, specialValues] using h
  | inr j =>
    have e : (-1 : ℂ)^(2*j + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
    simpa [projection, weight, e, factor, specialValues] using
      polylog_sub (show 2 ≤ 2*j + 2 by omega)

theorem projection_ne_zero {n : ℕ} (hn : 2 ≤ n) : projection n ≠ 0 := by
  obtain ⟨i, rfl⟩ := weight_surjective hn
  rw [projection_eq]
  exact mul_ne_zero (factor_ne_zero i) (specialValues_ne_zero i)

/-- Lemma 2.1, equation (2.3), for the conjugate of the same complex value. -/
theorem projection_formula {n : ℕ} (hn : 2 ≤ n) :
    let p := polylog n I - (-1 : ℂ)^n * conj (polylog n I)
    p = (if n % 2 = 0 then 2 * I * beta n
         else -2 * (zetaCoefficient n : ℂ) * zetaReal n) ∧ p ≠ 0 := by
  rw [polylog_conj hn norm_I, conj_I]
  refine ⟨?_, projection_ne_zero hn⟩
  change projection n = _
  obtain ⟨i, rfl⟩ := weight_surjective hn
  rw [projection_eq]
  cases i with
  | inl j =>
    rw [ite_eq_right (show weight (.inl j) % 2 ≠ 0 by change (2*j+3) % 2 ≠ 0; omega)]
    simp only [weight, factor, specialValues, Sum.elim_inl, zetaFactor_eq]
  | inr j =>
    rw [ite_eq_left (show weight (.inr j) % 2 = 0 by change (2*j+2) % 2 = 0; omega)]
    rfl

end ZetaBeta
