import Mathlib.Algebra.BigOperators.Intervals

namespace Zlobin2

open scoped BigOperators

/-- In the harmonic coderivation calculation the two expansions agree on
the terms above each shift. The terms below the shifts cancel by diagonals.
This is the reindexing in Racinet, §4.3.9. -/
theorem sum_shifted_coproduct {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    (m n : ℕ) (z : ℕ → ℕ → V) (pair : ℕ → V →+ W)
    (hcancel : ∀ j, (∑ i ∈ Finset.range m, if j < i then z i (i - 1 - j) else 0) = 0) :
    (∑ i ∈ Finset.range m,
      ∑ k ∈ Finset.range (n + i + 1), pair (n + i - k) (z i k)) =
      ∑ i ∈ Finset.range m,
        ∑ k ∈ Finset.range (n + 1), pair (n - k) (z i (i + k)) := by
  have hlo : (∑ i ∈ Finset.range m,
      ∑ k ∈ Finset.range i, pair (n + i - k) (z i k)) = 0 := by
    calc
      _ = ∑ i ∈ Finset.range m,
          ∑ j ∈ Finset.range m, pair (n + j + 1) (if j < i then z i (i - 1 - j) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_range_reflect]
        calc
          _ = ∑ j ∈ Finset.range i,
              pair (n + j + 1) (if j < i then z i (i - 1 - j) else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj' := Finset.mem_range.mp hj
            rw [ite_eq_left hj', show n + i - (i - 1 - j) = n + j + 1 by omega]
          _ = _ := by
            apply Finset.sum_subset (Finset.range_mono (Nat.le_of_lt (Finset.mem_range.mp hi)))
            intro j _ hj
            simp [show ¬j < i by simpa only [Finset.mem_range] using hj]
      _ = ∑ j ∈ Finset.range m,
          pair (n + j + 1) (∑ i ∈ Finset.range m, if j < i then z i (i - 1 - j) else 0) := by
        rw [Finset.sum_comm]
        simp only [map_sum]
      _ = 0 := by simp [hcancel]
  calc
    _ = (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range i, pair (n + i - k) (z i k)) +
        ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (n + 1), pair (n - k) (z i (i + k)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [show n + i + 1 = i + (n + 1) by omega, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show n + i - (i + k) = n - k by omega]
    _ = _ := by rw [hlo, zero_add]

end Zlobin2
