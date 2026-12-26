import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Abel

/-! Compatibility and iteration of rational thirds on the cubic disk. -/

namespace HaiWalsh

/-- Two local thirds differ by three-torsion. If their descent images lie in
the unit subgroup, the hypotheses about torsion force them to coincide. -/
theorem odd_cube_local_thirds_eq {J K : Type*} [AddCommGroup J] [AddCommGroup K]
    (δ : J →+ K) (U T : AddSubgroup K) (hdisj : Disjoint U T)
    (htorsion : ∀ P : J, 3 • P = 0 → δ P ∈ T)
    (hinjective : ∀ P : J, 3 • P = 0 → δ P = 0 → P = 0)
    {X Y : J} (hX : δ X ∈ U) (hY : δ Y ∈ U) (he : 3 • X = 3 • Y) : X = Y := by
  apply sub_eq_zero.mp
  have ht : 3 • (X-Y) = 0 := by
    calc
      _ = 3 • X-3 • Y := by abel
      _ = 0 := sub_eq_zero.mpr he
  apply hinjective _ ht
  have hU : δ (X-Y) ∈ U := by rw [map_sub]; exact U.sub_mem hX hY
  have hT := htorsion (X-Y) ht
  have H := hdisj.le_bot (show δ (X-Y) ∈ U ⊓ T from ⟨hU, hT⟩)
  exact AddSubgroup.mem_bot.mp H

/-- Each compatible rational division removes one power of three from
the local parameter. The last class retains one factor of three. -/
theorem odd_cube_iterate_rational_thirds {G J V : Type*}
    [AddCommGroup G] [AddCommGroup J] [AddCommGroup V]
    (loc : G →+ J) (E : V →+ J)
    (hthird : ∀ g : G, ∀ v : V, loc g = E (9 • v) →
      ∃ g' : G, 3 • g' = g ∧ loc g' = E (3 • v))
    (n : ℕ) {g : G} {v : V} (he : loc g = E ((3^(n+1) : ℕ) • v)) :
    ∃ g' : G, ((3^n : ℕ) • g' = g) ∧ loc g' = E (3 • v) := by
  induction n generalizing g with
  | zero =>
    exact ⟨g, by rw [pow_zero]; abel, by simpa using he⟩
  | succ n ih =>
    have hpow : (3^(n+1+1) : ℕ) = 9*3^n := by rw [show n+1+1 = 2+n by omega, pow_add]; rfl
    have H : loc g = E (9 • ((3^n : ℕ) • v)) := by
      rw [he, hpow, mul_comm 9 (3^n), mul_nsmul v (3^n) 9]
    obtain ⟨y, hy, hyLoc⟩ := hthird g _ H
    rw [← mul_nsmul, ← pow_succ] at hyLoc
    obtain ⟨g', hg', hg'Loc⟩ := ih hyLoc
    refine ⟨g', ?_, hg'Loc⟩
    rw [pow_succ, mul_nsmul g' (3^n) 3, hg', hy]

end HaiWalsh
