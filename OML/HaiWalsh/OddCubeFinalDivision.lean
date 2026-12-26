import OML.HaiWalsh.OddCubeDivision
import OML.HaiWalsh.OddCubeIteration
import OML.HaiWalsh.OddPlusPolynomial

/-! The last-division contradiction in the remaining cubic disks. -/

namespace HaiWalsh

/-- A fixed element killed by three is zero if it is also anti-invariant.
This removes the anti-invariant kernel ambiguity when comparing lifts. -/
theorem cubic_fixed_three_torsion_eq_zero_of_antiInvariant {G : Type*} [AddCommGroup G]
    (c : G →+ G) {x : G} (h₃ : 3 • x = 0) (hfix : c x = x) (hanti : c x = -x) :
    x = 0 := by
  have he : x = -x := hfix.symm.trans hanti
  have h₂ : 2 • x = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp he
  calc
    x = 3 • x-2 • x := by abel
    _ = 0 := by rw [h₃, h₂, sub_zero]

/-- The normalized terminal residue is forced after repeated compatible
divisions. A negative leading residue is handled by negating the class. -/
theorem odd_cube_forced_last_residue {G J V W : Type*}
    [AddCommGroup G] [AddCommGroup J] [AddCommGroup V] [AddCommGroup W]
    (loc : G →+ J) (E : V →+ J) (reduction : V →+ W)
    (hthird : ∀ g : G, ∀ v : V, loc g = E (9 • v) →
      ∃ g' : G, 3 • g' = g ∧ loc g' = E (3 • v))
    (n : ℕ) {g : G} {v : V} {e : W} (he : loc g = E ((3^(n+1) : ℕ) • v))
    (hv : reduction v = e ∨ reduction v = -e) :
    ∃ (g' : G) (v' : V), loc g' = E (3 • v') ∧ reduction v' = e := by
  obtain ⟨g', _, hg'⟩ := odd_cube_iterate_rational_thirds loc E hthird n he
  rcases hv with hv | hv
  · exact ⟨g', v, hg', hv⟩
  · refine ⟨-g', -v, ?_, ?_⟩
    · have h : (3 : ℕ) • (-v) = -((3 : ℕ) • v) := by abel
      rwa [map_neg, h, map_neg, neg_inj]
    · rw [map_neg, hv, neg_neg]

/-- Geometric inputs for the last-division argument on a given shifted
curve. The first field includes the initial disk restriction and the
normalized leading term of the local Abel–Jacobi integral. -/
structure OddCubeOtherLastDivisionData (m : ℕ) where
  G : Type
  J : Type
  V : Type
  W : Type
  [rationalGroup : AddCommGroup G]
  [localGroup : AddCommGroup J]
  [parameters : AddCommGroup V]
  [residues : AddCommGroup W]
  loc : G →+ J
  exponential : V →+ J
  reduction : V →+ W
  leadingResidue : W
  initial : ∀ {t w : ℚ}, t ≠ 0 → (∃ a : ℤ_[3], (t : ℚ_[3]) = (a : ℚ_[3])) →
    (shiftedPellCurve m).eval₂ (Int.castRingHom ℚ) t = w^3 →
    ∃ (n : ℕ) (g : G) (v : V), loc g = exponential ((3^(n+1) : ℕ) • v) ∧
      (reduction v = leadingResidue ∨ reduction v = -leadingResidue)
  third : ∀ g : G, ∀ v : V, loc g = exponential (9 • v) →
    ∃ g' : G, 3 • g' = g ∧ loc g' = exponential (3 • v)
  last : ∀ g : G, ∀ v : V, reduction v = leadingResidue → loc g ≠ exponential (3 • v)

/-- The rational point conclusion from the specified local reduction,
compatible divisions, and last-test exclusion. -/
theorem odd_cube_other_disk_of_last_division_data {m : ℕ}
    (H : OddCubeOtherLastDivisionData m) {t w : ℚ}
    (ht : ∃ a : ℤ_[3], (t : ℚ_[3]) = (a : ℚ_[3]))
    (he : (shiftedPellCurve m).eval₂ (Int.castRingHom ℚ) t = w^3) : t = 0 := by
  let := H.rationalGroup
  let := H.localGroup
  let := H.parameters
  let := H.residues
  by_contra ht₀
  obtain ⟨n, g, v, hg, hv⟩ := H.initial ht₀ ht he
  obtain ⟨g', v', hloc, hred⟩ :=
    odd_cube_forced_last_residue H.loc H.exponential H.reduction H.third n hg hv
  exact H.last g' v' hred hloc

end HaiWalsh
