import OML.HaiWalsh.ZeroShiftTheorem
import OAI.NumberTheory.ABC.Main

/-! Discharge the ordinary abc hypothesis using the pinned OpenAI proof. -/

open UniqueFactorizationMonoid

namespace HaiWalsh

theorem ordinaryABC_from_openai (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ OrdinaryABC δ K := by
  obtain ⟨K, hK0, hK⟩ := OAI.NumberTheory.ABC.Rational.reduction
    OAI.NumberTheory.ABC.finite_obstruction δ hδ
  refine ⟨K, hK0, ?_⟩
  intro a b c ha hb hab hc
  have hc0 : 0 < c := by omega
  have habN : a.natAbs + b.natAbs = c.natAbs := by
    exact_mod_cast (show (a.natAbs : ℤ) + (b.natAbs : ℤ) = c.natAbs by
      simpa only [Int.natAbs_of_nonneg ha.le, Int.natAbs_of_nonneg hb.le,
        Int.natAbs_of_nonneg hc0.le] using hab)
  have he := hK a.natAbs b.natAbs c.natAbs (Int.natAbs_pos.mpr ha.ne')
    (Int.natAbs_pos.mpr hb.ne') (Int.natAbs_pos.mpr hc0.ne') habN (Int.isCoprime_iff_nat_coprime.mp hc)
  have hcast : (c.natAbs : ℝ) = c := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hc0.le]
  rw [hcast] at he
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have hrad (n : ℕ) : OAI.NumberTheory.ABC.radical n = (radical n : ℕ) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  rwa [hrad] at he

theorem zero_shift_weighted_pell_height_from_fixed_forms (hFixed : FixedFormConsequence) :
    ∃ A : ℝ, WeightedPellHeightStatement A (· = 0) :=
  zero_shift_weighted_pell_height ordinaryABC_from_openai hFixed

end HaiWalsh
