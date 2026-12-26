import OML.HaiWalsh.Applications

/-! The boundary ordinate and the odd-exponent finiteness consequence. -/

namespace HaiWalsh

/-- At ordinate one the equation is independent of the exponent. The
positive discriminant sign reuses the already checked square case. -/
theorem unit_offset_at_ordinate_one {x y s ε : ℤ} {k : ℕ}
    (hx : 1 < x) (hy : 0 < y)
    (hs : s = -1 ∨ s = 1) (hε : ε = -1 ∨ ε = 1)
    (hp : x^2-1 = (y^2+ε)*((1 : ℤ)^k+s)^2) :
    x = 3 ∧ y = 1 ∧ s = 1 ∧ ε = 1 := by
  rcases hε with rfl | rfl
  · rcases hs with rfl | rfl
    · simp at hp
      nlinarith only [hp, sq_nonneg (x-1), show 2 ≤ x by omega]
    · have hprod : (x-2*y)*(x+2*y) = -3 := by
        norm_num at hp
        nlinarith only [hp]
      have hpos : 0 < x+2*y := by omega
      have hneg : x-2*y < 0 := by
        by_contra! h
        have := mul_nonneg h hpos.le
        omega
      have hle : x+2*y ≤ (2*y-x)*(x+2*y) :=
        le_mul_of_one_le_left hpos.le (by omega)
      have hprod' : (2*y-x)*(x+2*y) = 3 := by linear_combination -hprod
      omega
  · have H := haiWalsh_at_one (x := x) (y := y) (s := s)
      ⟨hx, hy, by decide, hs, by simpa only [one_pow] using hp⟩
    exact ⟨H.1, H.2.1, H.2.2, rfl⟩

/-- The non-elementary odd-exponent solutions are jointly finite for
all four choices of signs, including the boundary ordinate. -/
theorem odd_exponent_unit_offset_finite {A : ℝ} (hheight : WeightedPellHeightStatement A) :
    {p : ℤ × ℤ × ℕ × ℕ × ℤ × ℤ |
      let (x, y, z, k, s, ε) := p
      let v := (z : ℤ)^k+s
      1 < x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 3 ≤ k ∧ Odd k ∧
        (s = -1 ∨ s = 1) ∧ (ε = -1 ∨ ε = 1) ∧ 0 < y^2+ε ∧
        x^2 - (y^2+ε)*v^2 = 1 ∧ ¬ UnitOffsetFamily x y v s ε z k}.Finite := by
  apply (unit_offset_weighted_finite hheight).subset
  rintro ⟨x, y, z, k, s, ε⟩ ⟨hx, hy, hz, hk, _, hs, hε, hD, hp, hn⟩
  have hz' : 2 ≤ z := by
    by_contra! h
    have hz₁ : z = 1 := by omega
    subst z
    have hp' : x^2-1 = (y^2+ε)*((1 : ℤ)^k+s)^2 := by
      push_cast at hp
      linarith only [hp]
    obtain ⟨rfl, rfl, rfl, rfl⟩ := unit_offset_at_ordinate_one hx (by omega) hs hε hp'
    apply hn
    left
    norm_num
  exact ⟨hx, hy, hz', by omega, hs, hε, hD, hp, hn⟩

end HaiWalsh
