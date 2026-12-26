import OML.HaiWalsh.UnifiedDiskClassification

/-! Fixed-parameter uniqueness by comparing the two classified families. -/

namespace HaiWalsh

/-- The revised fixed-parameter corollary from the complete sign lists. -/
theorem haiWalsh_fixed_parameter_uniqueness_of_disk
    (hbound : ∀ {x y z s : ℤ} {m : ℕ}, IsSolution x y z s →
      0 < m → z^2+s = V y m → m ≤ 23)
    (h₂ : IndexTwoMinusPointList)
    (hregular : RegularShiftedPellDiskExclusion)
    (hexceptional : ExceptionalShiftedPellDiskExclusion) :
    (∀ {x y z s x' z' s' : ℤ}, y ≠ 4 → IsSolution x y z s → IsSolution x' y z' s' →
      (x, z, s) = (x', z', s')) ∧
    (∀ x z s : ℤ, IsSolution x 4 z s ↔
      (x, z, s) = (33, 3, -1) ∨ (x, z, s) = (2177, 23, -1)) := by
  have positive {x y z : ℤ} (h : IsSolution x y z 1) :
      z^2+1 = V y 1 ∧ Odd y := by
    obtain ⟨m, hm, _, hv⟩ := parameterization h
    obtain ⟨h1, hodd⟩ := positive_shift_index_one_of_neighbors h hm
      ((hbound h hm hv).trans (by decide)) hv
    exact ⟨h1 ▸ hv, hodd⟩
  have negative_dvd {x y z : ℤ} (h : IsSolution x y z (-1)) : (4 : ℤ) ∣ y := by
    obtain ⟨m, hm, _, hv⟩ := parameterization h
    exact negative_shift_four_dvd_of_neighbors h.2.1 hm (hbound h hm hv) hv
  have no_mixed {x y z x' z' : ℤ} (h : IsSolution x y z 1)
      (h' : IsSolution x' y z' (-1)) : False := by
    obtain ⟨a, ha⟩ := (positive h).2
    obtain ⟨b, hb⟩ := negative_dvd h'
    omega
  have normal_or_exception {x y z s : ℤ} (h : IsSolution x y z s) :
      z^2+s = V y 1 ∨ (x = 2177 ∧ y = 4 ∧ z = 23 ∧ s = -1) := by
    rcases h.2.2.2.1 with rfl | rfl
    · rcases (negative_shift_classification_of_disk hbound h₂ hregular hexceptional).mp h
        with hf | ⟨hx, hy, hz⟩
      · exact Or.inl (negative_shift_index_one_family.mpr hf).2
      · exact Or.inr ⟨hx, hy, hz, rfl⟩
    · exact Or.inl (positive h).1
  constructor
  · intro x y z s x' z' s' hy4 h h'
    have hsign : s = s' := by
      rcases h.2.2.2.1 with hs | hs <;> rcases h'.2.2.2.1 with ht | ht
      · exact hs.trans ht.symm
      · exact (no_mixed (ht ▸ h') (hs ▸ h)).elim
      · exact (no_mixed (hs ▸ h) (ht ▸ h')).elim
      · exact hs.trans ht.symm
    subst s'
    have hv := (normal_or_exception h).resolve_right (fun he => hy4 he.2.1)
    have hv' := (normal_or_exception h').resolve_right (fun he => hy4 he.2.1)
    obtain ⟨_, hx⟩ := (index_one h).mp hv
    obtain ⟨_, hx'⟩ := (index_one h').mp hv'
    have hfactor : (z-z')*(z+z') = 0 := by nlinarith only [hv, hv']
    have hzeq : z = z' := by
      have := h.2.2.1
      have := h'.2.2.1
      rcases mul_eq_zero.mp hfactor <;> omega
    rw [hx, hx', hzeq]
  · intro x z s
    constructor
    · intro h
      have hs : s = -1 := by
        rcases h.2.2.2.1 with he | he
        · exact he
        · obtain ⟨a, ha⟩ := (positive (he ▸ h)).2
          omega
      rcases normal_or_exception h with hv | ⟨hx, _, hz, hs'⟩
      · obtain ⟨hz, hx⟩ := (index_one h).mp hv
        have hzp := h.2.2.1
        rw [hs] at hz
        have hfactor : (z-3)*(z+3)=0 := by nlinarith only [hz]
        have hzeq : z=3 := by rcases mul_eq_zero.mp hfactor <;> omega
        left
        rw [hx, hzeq, hs]
        norm_num
      · exact Or.inr (by rw [hx, hz, hs'])
    · rintro (heq | heq)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        norm_num [IsSolution]
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        exact exceptional_example

end HaiWalsh
