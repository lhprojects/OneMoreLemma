import OML.HaiWalsh.Height
import OML.HaiWalsh.Separable

/-! Assemble the finite union of integral points on the fixed-index curves. -/

namespace HaiWalsh

open Polynomial
open scoped Polynomial

def HyperellipticFiniteness : Prop :=
  ∀ f : ℚ[X], f.Separable → 3 ≤ f.natDegree →
    {y : ℤ | ∃ z : ℤ, (z : ℚ) ^ 2 = f.eval (y : ℚ)}.Finite

abbrev Point := ℤ × ℤ × ℤ × ℤ

def exceptional : Set Point :=
  {p | IsSolution p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.2.1 ^ 2 + p.2.2.2 ≠ 2 * p.2.1}

def atIndex (n : ℕ) (s : ℤ) : Set Point :=
  {p | IsSolution p.1 p.2.1 p.2.2.1 s ∧ p.2.2.2 = s ∧ p.2.2.1 ^ 2 + s = V p.2.1 n}

theorem atIndex_finite (hsiegel : HyperellipticFiniteness) {n : ℕ} (hn : 2 ≤ n)
    {s : ℤ} (hs : s = -1 ∨ s = 1) : (atIndex n s).Finite := by
  have hs0 : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hn0 : 0 < n := by omega
  have hd : 3 ≤ (shifted n (s : ℚ)).natDegree := by rw [natDegree_shifted hn0]; omega
  have hf := hsiegel (shifted n (s : ℚ)) (shifted_separable hn0 hs0) hd
  refine Set.Finite.of_injOn (f := fun p : Point => p.2.1) ?_ ?_ hf
  · intro p hp
    refine ⟨p.2.2.1, ?_⟩
    rw [eval_shifted]
    have he := hp.2.2
    have heq : (p.2.2.1 : ℚ) ^ 2 + s = V (p.2.1 : ℚ) n := by
      have hm := congrArg (Int.castRingHom ℚ) he
      rw [show (Int.castRingHom ℚ) (p.2.2.1 ^ 2 + s) = (p.2.2.1 : ℚ) ^ 2 + s by simp,
        show (Int.castRingHom ℚ) (V p.2.1 n) = V (p.2.1 : ℚ) n from
          map_W (Int.castRingHom ℚ) p.2.1 (2 * n)] at hm
      exact hm
    linarith only [heq]
  · rintro ⟨x, y, z, t⟩ hp ⟨x', y', z', t'⟩ hp' hy
    change y = y' at hy
    subst y'
    obtain ⟨⟨hx, _, hz, _, he⟩, ht, hv⟩ := hp
    obtain ⟨⟨hx', _, hz', _, he'⟩, ht', hv'⟩ := hp'
    change 1 < x at hx
    change 1 < x' at hx'
    change 0 < z at hz
    change 0 < z' at hz'
    have heqz : z ^ 2 = z' ^ 2 := by linarith only [hv, hv']
    have hzz : z = z' := by
      have hprod : (z - z') * (z + z') = 0 := by nlinarith only [heqz]
      rcases mul_eq_zero.mp hprod <;> omega
    subst z'
    have heqx : x ^ 2 = x' ^ 2 := by linarith only [he, he']
    have hxx : x = x' := by
      have hprod : (x - x') * (x + x') = 0 := by nlinarith only [heqx]
      rcases mul_eq_zero.mp hprod <;> omega
    simp [hxx, show t = s from ht, show t' = s from ht']

theorem exceptional_finite (hmove : ∃ C : ℝ, 0 ≤ C ∧ MovingFormEstimate C)
    (hsiegel : HyperellipticFiniteness) : exceptional.Finite := by
  obtain ⟨C, hC, hmove⟩ := hmove
  obtain ⟨N, hN⟩ := exists_nat_gt (7 + 4 * C * (2 + 1 / Real.log 2))
  let indices : Finset ℕ := (Finset.range N).filter (2 ≤ ·)
  let signs : Finset ℤ := {-1, 1}
  have hf : (⋃ n ∈ (indices : Set ℕ), ⋃ s ∈ (signs : Set ℤ), atIndex n s).Finite :=
    indices.finite_toSet.biUnion fun n hn =>
      signs.finite_toSet.biUnion fun s hs =>
        atIndex_finite hsiegel ((Finset.mem_filter.mp hn).2) (by simpa [signs] using hs)
  refine hf.subset ?_
  rintro ⟨x, y, z, s⟩ ⟨h, hne⟩
  obtain ⟨n, hn, _, hv⟩ := parameterization h
  have hlarge : 2 ≤ n := by
    by_contra! hsmall
    have h1 : n = 1 := by omega
    exact hne (by simpa [h1, V_one] using hv)
  have hbound := index_bound hC hmove h hn hv
  have hnN' : (n : ℝ) < N := by linarith
  have hnN : n < N := by exact_mod_cast hnN'
  exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hlarge⟩,
    Set.mem_iUnion₂.mpr ⟨s, by simpa [signs] using h.2.2.2.1, ⟨h, rfl, hv⟩⟩⟩

end HaiWalsh
